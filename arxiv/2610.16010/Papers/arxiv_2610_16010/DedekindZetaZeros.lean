module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian Zuniga
   Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HadamardProduct
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HadamardDeriv
import PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound
import Mathlib.Analysis.Complex.JensenFormula
import TauCeti.Analysis.SpecialFunctions.Gamma.Growth
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv

/-!
# Nontrivial Zeros, Zero-Counting Bound, and Euler Product Identities for $\zeta_K$

This module formalizes §1 and §2.0–§2.1 of Trudgian and Zuniga-Alterman (`arXiv:2610.16010v2`):
nontrivial zeros and multiplicities of $\zeta_K$, finiteness in bounded vertical strips,
zero-counting functions $N_K(T) = O(T(\log T + 2))$, the first zero heights $h(K)$ and $\tau(K)$,
and the Euler product and prime-sum logarithmic derivative expansions (Lemma 2.1), including
`neg_logDeriv_dedekindZeta_real_eq_tsum_primes`, `neg_logDeriv_dedekindZeta_real_im`,
`deriv_logDeriv_dedekindZeta_real_eq_tsum_primes`, and `deriv_logDeriv_dedekindZeta_real_im`,
under standard Lean axioms.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v2.tex`).

* §1 (`\label{horse}`): `nontrivialZeros`, `zeroMult`, `firstZeroHeight` ($h(K)$),
  `firstCriticalLineZeroHeight` ($\tau(K)$), `isLeast_firstZeroHeight`,
  `isLeast_firstCriticalLineZeroHeight_of_GRH`.
* §2 (`\label{Euler}`, Lemma 2.1 `\label{ideals}`, `\label{N_K}`): `zeroCount` ($N_K(T)$),
  `nonnegZeroCount`, `zeroCount_isBigO`, `dedekindZeta_eq_tprod_euler`,
  `log_dedekindZeta_div_eq_tsum`, `neg_logDeriv_dedekindZeta_real_pos`,
  `deriv_logDeriv_dedekindZeta_real_pos`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField NumberField.Hecke
  NumberField.InfinitePlace Set TauCeti TauCeti.LFunctions Topology
open scoped ComplexConjugate NumberField

namespace Papers.arxiv_2610_16010

/-! ### 1. Zeros of $\zeta_K$, $h(K)$, $\tau(K)$, and $N_K(T)$ -/

section Zeros


/-- Nontrivial zeros of $\zeta_K$ in the critical strip $\{0 < \mathrm{Re}\,\rho < 1\}$. -/
def nontrivialZeros (K : Type*) [Field K] [NumberField K]
    : Set ℂ := {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC K ρ = 0}

/-- Definitional unfolding of `nontrivialZeros`. -/
theorem nontrivialZeros_def (K : Type*) [Field K] [NumberField K] :
    nontrivialZeros K = {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC K ρ = 0} := by rfl

/-- Membership characterization for `nontrivialZeros`. -/
@[simp, grind =]
theorem mem_nontrivialZeros_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    ρ ∈ nontrivialZeros K ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ dedekindZetaC K ρ = 0 := by rfl

/-- Nontrivial zeros of $\zeta_K$ coincide with the complex zeros of `NumberField.dedekindXi K`. -/
theorem mem_nontrivialZeros_iff_dedekindXi_eq_zero {K : Type*} [Field K] [NumberField K]
    {ρ : ℂ} : ρ ∈ nontrivialZeros K ↔ dedekindXi K ρ = 0 := by
  refine ⟨fun ⟨h0, h1, hz⟩ ↦
    (dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero h0 (fun h ↦ by simp [h] at h1)).mpr hz,
    fun hξ ↦ ?_⟩
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_dedekindXi_eq_zero hξ
  exact ⟨h0, h1, (dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero h0
    (fun h ↦ by simp [h] at h1)).mp hξ⟩

/-- Complex conjugation preserves `nontrivialZeros K`. -/
theorem mem_nontrivialZeros_conj_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    starRingEnd ℂ ρ ∈ nontrivialZeros K ↔ ρ ∈ nontrivialZeros K := by
  simp only [mem_nontrivialZeros_iff_dedekindXi_eq_zero, dedekindXi_conj, map_eq_zero]

/-- Reflection $\rho \mapsto 1 - \rho$ preserves `nontrivialZeros K`. -/
theorem mem_nontrivialZeros_one_sub_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    1 - ρ ∈ nontrivialZeros K ↔ ρ ∈ nontrivialZeros K := by
  simp only [mem_nontrivialZeros_iff_dedekindXi_eq_zero, dedekindXi_one_sub]

/-- Multiplicity of $\rho \in \mathbb{C}$ as a zero of $\xi_K$ (and of $\zeta_K$ in the strip). -/
def zeroMult (K : Type*) [Field K] [NumberField K]
    (ρ : ℂ) : ℕ := analyticOrderNatAt (dedekindXi K) ρ

/-- Definitional unfolding of `zeroMult`. -/
theorem zeroMult_def (K : Type*) [Field K] [NumberField K]
    (ρ : ℂ) : zeroMult K ρ = analyticOrderNatAt (dedekindXi K) ρ := by rfl

private lemma analyticOrderAt_dedekindXi_ne_top {K : Type*} [Field K] [NumberField K] (ρ : ℂ) :
    analyticOrderAt (dedekindXi K) ρ ≠ ⊤ := by
  have hm := (analyticOnNhd_dedekindXi (K := K)).meromorphicOrderAt_ne_top_of_exists_ne_zero
    isConnected_univ ⟨0, mem_univ 0, dedekindXi_zero_ne_zero⟩ (mem_univ ρ)
  rw [(differentiable_dedekindXi.analyticAt ρ).meromorphicOrderAt_eq] at hm
  exact fun h ↦ hm (by simp [h])

/-- A complex number has nonzero `zeroMult K` iff it lies in `nontrivialZeros K`. -/
theorem zeroMult_ne_zero_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    zeroMult K ρ ≠ 0 ↔ ρ ∈ nontrivialZeros K := by
  rw [zeroMult_def, mem_nontrivialZeros_iff_dedekindXi_eq_zero]
  have h0 : analyticOrderNatAt (dedekindXi K) ρ = 0 ↔ analyticOrderAt (dedekindXi K) ρ = 0 := by
    unfold analyticOrderNatAt
    lift analyticOrderAt (dedekindXi K) ρ to ℕ using analyticOrderAt_dedekindXi_ne_top ρ with n
    simp
  rw [ne_eq, h0, (differentiable_dedekindXi.analyticAt ρ).analyticOrderAt_eq_zero, not_not]

/-- Outside `nontrivialZeros K`, `zeroMult K` vanishes. -/
theorem zeroMult_eq_zero_of_notMem {K : Type*} [Field K] [NumberField K] {ρ : ℂ}
    (hρ : ρ ∉ nontrivialZeros K) : zeroMult K ρ = 0 :=
  not_ne_iff.mp (mt zeroMult_ne_zero_iff.mp hρ)

private lemma exists_dedekindXi_local_factor {K : Type*} [Field K] [NumberField K] (ρ : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝 ρ, dedekindXi K z = (z - ρ) ^ zeroMult K ρ • g z :=
  ((differentiable_dedekindXi.analyticAt ρ).analyticOrderAt_eq_natCast).mp <| by
    rw [zeroMult_def, analyticOrderNatAt, ENat.natCast_toNat (analyticOrderAt_dedekindXi_ne_top ρ)]

/-- Reflection symmetry of zero multiplicities: $m(1 - \rho) = m(\rho)$. -/
theorem zeroMult_one_sub {K : Type*} [Field K] [NumberField K] (ρ : ℂ) :
    zeroMult K (1 - ρ) = zeroMult K ρ := by
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := exists_dedekindXi_local_factor (K := K) ρ
  let g₁ : ℂ → ℂ := fun z ↦ (-1 : ℂ) ^ zeroMult K ρ * g (1 - z)
  have hg₁_an : AnalyticAt ℂ g₁ (1 - ρ) :=
    analyticAt_const.mul ((by simpa using hg_an : AnalyticAt ℂ g (1 - (1 - ρ))).comp
      (analyticAt_const.sub analyticAt_id))
  have htend : Tendsto (fun z : ℂ ↦ (1 : ℂ) - z) (𝓝 (1 - ρ)) (𝓝 ρ) := by
    simpa using (continuous_const (y := (1 : ℂ)).fun_sub continuous_id).tendsto (1 - ρ)
  have hev : ∀ᶠ z in 𝓝 (1 - ρ), dedekindXi K z = (z - (1 - ρ)) ^ zeroMult K ρ • g₁ z := by
    filter_upwards [htend.eventually hfg] with z hz
    rw [← dedekindXi_one_sub, hz, smul_eq_mul, smul_eq_mul]
    dsimp [g₁]; rw [show 1 - z - ρ = (-1 : ℂ) * (z - (1 - ρ)) by ring, mul_pow]; ring
  have hord' := ((differentiable_dedekindXi.analyticAt (1 - ρ)).analyticOrderAt_eq_natCast).mpr
    ⟨g₁, hg₁_an, by dsimp [g₁]; rw [sub_sub_cancel]; exact mul_ne_zero (by simp) hg_ne, hev⟩
  rw [zeroMult_def, analyticOrderNatAt, hord', ENat.toNat_natCast]

/-- Conjugate symmetry of zero multiplicities: $m(\bar{\rho}) = m(\rho)$. -/
theorem zeroMult_conj {K : Type*} [Field K] [NumberField K] (ρ : ℂ) :
    zeroMult K (starRingEnd ℂ ρ) = zeroMult K ρ := by
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := exists_dedekindXi_local_factor (K := K) ρ
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hfg.and hg_an.eventually_analyticAt)
  let g₁ : ℂ → ℂ := fun z ↦ starRingEnd ℂ (g (starRingEnd ℂ z))
  have hcz {z : ℂ} (hz : z ∈ ball (starRingEnd ℂ ρ) δ) : starRingEnd ℂ z ∈ ball ρ δ := by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rwa [show starRingEnd ℂ z - ρ = starRingEnd ℂ (z - starRingEnd ℂ ρ) by simp, Complex.norm_conj]
  have hg₁_an : AnalyticAt ℂ g₁ (starRingEnd ℂ ρ) :=
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ (differentiableAt_conj_conj_iff.mpr
      (hball (hcz hz)).2.differentiableAt).differentiableWithinAt) isOpen_ball) _ (mem_ball_self hδ)
  have hev : ∀ᶠ z in 𝓝 (starRingEnd ℂ ρ),
      dedekindXi K z = (z - starRingEnd ℂ ρ) ^ zeroMult K ρ • g₁ z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
    have h2 := congrArg (starRingEnd ℂ) (hball (hcz hz)).1
    rw [← dedekindXi_conj, Complex.conj_conj, smul_eq_mul, map_mul, map_pow, map_sub,
      Complex.conj_conj] at h2
    simpa [g₁, smul_eq_mul] using h2
  have hord' := ((differentiable_dedekindXi.analyticAt (starRingEnd ℂ ρ)).analyticOrderAt_eq_natCast
    ).mpr ⟨g₁, hg₁_an, by simpa [g₁] using hg_ne, hev⟩
  rw [zeroMult_def, analyticOrderNatAt, hord', ENat.toNat_natCast]

/-- Real nontrivial zeros of $\zeta_K$ in $(0, 1)$. -/
def realNontrivialZeros (K : Type*) [Field K] [NumberField K]
    : Set ℂ := {ρ ∈ nontrivialZeros K | ρ.im = 0}

/-- Definitional unfolding of `realNontrivialZeros`. -/
theorem realNontrivialZeros_def (K : Type*) [Field K] [NumberField K] :
    realNontrivialZeros K = {ρ ∈ nontrivialZeros K | ρ.im = 0} := by rfl

/-- Membership characterization for `realNontrivialZeros`. -/
@[simp, grind =]
theorem mem_realNontrivialZeros_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    ρ ∈ realNontrivialZeros K ↔ ρ ∈ nontrivialZeros K ∧ ρ.im = 0 := by rfl

/-- Nontrivial zeros of $\zeta_K$ in the open upper half-plane $\mathrm{Im}\,\rho > 0$. -/
def upperNontrivialZeros (K : Type*) [Field K] [NumberField K]
    : Set ℂ := {ρ ∈ nontrivialZeros K | 0 < ρ.im}

/-- Definitional unfolding of `upperNontrivialZeros`. -/
theorem upperNontrivialZeros_def (K : Type*) [Field K] [NumberField K] :
    upperNontrivialZeros K = {ρ ∈ nontrivialZeros K | 0 < ρ.im} := by rfl

/-- Membership characterization for `upperNontrivialZeros`. -/
@[simp, grind =]
theorem mem_upperNontrivialZeros_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    ρ ∈ upperNontrivialZeros K ↔ ρ ∈ nontrivialZeros K ∧ 0 < ρ.im := by rfl

/-- Nontrivial zeros of $\zeta_K$ with $0 < \mathrm{Im}\,\rho \le T$. -/
def upperZerosLE (K : Type*) [Field K] [NumberField K]
    (T : ℝ) : Set ℂ := {ρ ∈ nontrivialZeros K | 0 < ρ.im ∧ ρ.im ≤ T}

/-- Definitional unfolding of `upperZerosLE`. -/
theorem upperZerosLE_def (K : Type*) [Field K] [NumberField K] (T : ℝ) :
    upperZerosLE K T = {ρ ∈ nontrivialZeros K | 0 < ρ.im ∧ ρ.im ≤ T} := by rfl

/-- Membership characterization for `upperZerosLE`. -/
@[simp, grind =]
theorem mem_upperZerosLE_iff {K : Type*} [Field K] [NumberField K] {T : ℝ} {ρ : ℂ} :
    ρ ∈ upperZerosLE K T ↔ ρ ∈ nontrivialZeros K ∧ 0 < ρ.im ∧ ρ.im ≤ T := by rfl

/-- Nontrivial zeros of $\zeta_K$ with $0 \le \mathrm{Im}\,\rho \le T$. -/
def nonnegZerosLE (K : Type*) [Field K] [NumberField K]
    (T : ℝ) : Set ℂ := {ρ ∈ nontrivialZeros K | 0 ≤ ρ.im ∧ ρ.im ≤ T}

/-- Definitional unfolding of `nonnegZerosLE`. -/
theorem nonnegZerosLE_def (K : Type*) [Field K] [NumberField K] (T : ℝ) :
    nonnegZerosLE K T = {ρ ∈ nontrivialZeros K | 0 ≤ ρ.im ∧ ρ.im ≤ T} := by rfl

/-- Membership characterization for `nonnegZerosLE`. -/
@[simp, grind =]
theorem mem_nonnegZerosLE_iff {K : Type*} [Field K] [NumberField K] {T : ℝ} {ρ : ℂ} :
    ρ ∈ nonnegZerosLE K T ↔ ρ ∈ nontrivialZeros K ∧ 0 ≤ ρ.im ∧ ρ.im ≤ T := by rfl

private lemma norm_le_one_add_abs_im {K : Type*} [Field K] [NumberField K] {ρ : ℂ}
    (hρ : ρ ∈ nontrivialZeros K) : ‖ρ‖ ≤ 1 + |ρ.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im ρ; rw [abs_of_pos hρ.1] at h; linarith [hρ.2.1]

/-- Only finitely many nontrivial zeros of $\zeta_K$ lie in any closed disk $|\rho| \le R$. -/
theorem nontrivialZeros_norm_le_finite (K : Type*) [Field K] [NumberField K] (R : ℝ) :
    {ρ : ℂ | ρ ∈ nontrivialZeros K ∧ ‖ρ‖ ≤ R}.Finite := by
  have han : AnalyticOnNhd ℂ (dedekindXi K) univ := analyticOnNhd_dedekindXi
  refine ((MeromorphicOn.divisor_norm_sublevel_finite (dedekindXi K) R).image
    (Subtype.val : (MeromorphicOn.divisor (dedekindXi K) univ).support → ℂ)).subset
    fun ρ ⟨hρ, hnorm⟩ ↦ ⟨⟨ρ, ?_⟩, hnorm, rfl⟩
  rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
    (differentiable_dedekindXi.analyticAt ρ) (mem_univ ρ)]
  exact Nat.cast_ne_zero.mpr (zeroMult_ne_zero_iff.mpr hρ)

/-- There are only finitely many real nontrivial zeros of $\zeta_K$. -/
theorem realNontrivialZeros_finite (K : Type*) [Field K] [NumberField K]
    : (realNontrivialZeros K).Finite :=
  (nontrivialZeros_norm_le_finite K 1).subset fun ρ hρ ↦ by
    have h1 := norm_le_one_add_abs_im hρ.1; rw [hρ.2, abs_zero, add_zero] at h1; exact ⟨hρ.1, h1⟩

/-- For every $T \in \mathbb{R}$, `upperZerosLE K T` is finite. -/
theorem upperZerosLE_finite (K : Type*) [Field K] [NumberField K]
    (T : ℝ) : (upperZerosLE K T).Finite :=
  (nontrivialZeros_norm_le_finite K (1 + max T 0)).subset fun ρ hρ ↦
    ⟨hρ.1, by have := norm_le_one_add_abs_im hρ.1; rw [abs_of_pos hρ.2.1] at this
              linarith [hρ.2.2, le_max_left T 0]⟩

/-- For every $T \in \mathbb{R}$, `nonnegZerosLE K T` is finite. -/
theorem nonnegZerosLE_finite (K : Type*) [Field K] [NumberField K]
    (T : ℝ) : (nonnegZerosLE K T).Finite :=
  (nontrivialZeros_norm_le_finite K (1 + max T 0)).subset fun ρ hρ ↦
    ⟨hρ.1, by have := norm_le_one_add_abs_im hρ.1; rw [abs_of_nonneg hρ.2.1] at this
              linarith [hρ.2.2, le_max_left T 0]⟩

/-- Zero-counting function $N_K(T)$ (`\label{N_K}`), counting multiplicity. -/
def zeroCount (K : Type*) [Field K] [NumberField K]
    (T : ℝ) : ℕ := ∑ᶠ ρ ∈ upperZerosLE K T, zeroMult K ρ

/-- Definitional unfolding of `zeroCount`. -/
theorem zeroCount_def (K : Type*) [Field K] [NumberField K]
    (T : ℝ) : zeroCount K T = ∑ᶠ ρ ∈ upperZerosLE K T, zeroMult K ρ := by rfl

/-- Total multiplicity of real nontrivial zeros of $\zeta_K$. -/
def realZeroCount (K : Type*) [Field K] [NumberField K]
    : ℕ := ∑ᶠ ρ ∈ realNontrivialZeros K, zeroMult K ρ

/-- Definitional unfolding of `realZeroCount`. -/
theorem realZeroCount_def (K : Type*) [Field K] [NumberField K]
    : realZeroCount K = ∑ᶠ ρ ∈ realNontrivialZeros K, zeroMult K ρ := by rfl

/-- Total multiplicity of nontrivial zeros with $0 \le \mathrm{Im}\,\rho \le T$. -/
def nonnegZeroCount (K : Type*) [Field K] [NumberField K]
    (T : ℝ) : ℕ := ∑ᶠ ρ ∈ nonnegZerosLE K T, zeroMult K ρ

/-- Definitional unfolding of `nonnegZeroCount`. -/
theorem nonnegZeroCount_def (K : Type*) [Field K] [NumberField K] (T : ℝ) :
    nonnegZeroCount K T = ∑ᶠ ρ ∈ nonnegZerosLE K T, zeroMult K ρ := by rfl

/-- For $T \ge 0$, `nonnegZeroCount K T = zeroCount K T + realZeroCount K`. -/
theorem nonnegZeroCount_eq {K : Type*} [Field K] [NumberField K] {T : ℝ} (hT : 0 ≤ T) :
    nonnegZeroCount K T = zeroCount K T + realZeroCount K := by
  have hunion : nonnegZerosLE K T = upperZerosLE K T ∪ realNontrivialZeros K := by
    ext ρ; simp only [mem_nonnegZerosLE_iff, mem_union, mem_upperZerosLE_iff,
      mem_realNontrivialZeros_iff]
    exact ⟨fun ⟨hρ, h0, hle⟩ ↦ (eq_or_lt_of_le h0).elim (fun h ↦ Or.inr ⟨hρ, h.symm⟩)
      (fun h ↦ Or.inl ⟨hρ, h, hle⟩), fun h ↦ h.elim (fun ⟨hρ, h0, hle⟩ ↦ ⟨hρ, h0.le, hle⟩)
      fun ⟨hρ, h0⟩ ↦ ⟨hρ, h0.symm.le, h0.symm ▸ hT⟩⟩
  rw [nonnegZeroCount_def, zeroCount_def, realZeroCount_def, hunion,
    finsum_mem_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.1, h2.2])
      (upperZerosLE_finite K T) (realNontrivialZeros_finite K)]

/-- Every Dedekind zeta function has infinitely many nontrivial zeros. -/
theorem nontrivialZeros_infinite (K : Type*) [Field K] [NumberField K]
    : (nontrivialZeros K).Infinite := by
  classical
  intro hfin; set S : Finset ℂ := hfin.toFinset
  have hfac := TauCeti.hadamard_factorization_orderLE_one (f := dedekindXi K)
    differentiable_dedekindXi (orderLE_dedekindXi_one K) dedekindXi_zero_ne_zero
  set C : ℝ := ‖logDeriv (dedekindXi K) 0‖ + ∑ ρ ∈ S, 2 * (zeroMult K ρ : ℝ) / ‖ρ‖
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hupper (z : ℂ) : ‖dedekindXi K z‖ ≤ ‖dedekindXi K 0‖ * Real.exp (C * ‖z‖) := by
    rw [hfac z, TauCeti.canonicalProd_def, tprod_eq_prod fun ρ hρ ↦ by
      have hm := zeroMult_eq_zero_of_notMem (fun h ↦ hρ ((Set.Finite.mem_toFinset hfin).mpr h))
      rw [zeroMult_def] at hm; simp [hm], norm_mul, norm_mul, Complex.norm_exp, norm_prod]
    simp only [← zeroMult_def]
    have hprod_le : ∏ ρ ∈ S, ‖Complex.weierstrassFactor 1 (z / ρ) ^ zeroMult K ρ‖ ≤
        Real.exp ((∑ ρ ∈ S, 2 * (zeroMult K ρ : ℝ) / ‖ρ‖) * ‖z‖) := by
      rw [Finset.sum_mul, Real.exp_sum]; gcongr with ρ _
      rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _)
        (Complex.norm_weierstrassFactor_one_le_exp _) _).trans_eq
        (by rw [← Real.exp_nat_mul, norm_div]; congr 1; ring)
    have hexp_le : Real.exp (logDeriv (dedekindXi K) 0 * z).re ≤
        Real.exp (‖logDeriv (dedekindXi K) 0‖ * ‖z‖) :=
      Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq (norm_mul _ _))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)) hprod_le
      (by positivity) (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [C]; ring)
  set M : ℝ := (2 * Real.pi) ^ 2
  have hM_pos : 0 < M := by have := Real.pi_pos; dsimp [M]; positivity
  set R : ℝ := M * Real.exp (2 * C)
  set K₀ : ℝ := max ‖dedekindXi K 0‖ 1
  have hK₀_ge1 : 1 ≤ K₀ := le_max_right _ _
  have htend : Tendsto (fun n : ℕ ↦ (K₀ * R) * (R ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (Real.summable_pow_div_factorial R).tendsto_atTop_zero.const_mul (K₀ * R)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  have hlt : K₀ * R ^ (n + 1) < (n.factorial : ℝ) := by
    have h1 : K₀ * R ^ (n + 1) / (n.factorial : ℝ) < 1 := by
      rwa [show K₀ * R ^ (n + 1) / (n.factorial : ℝ) = (K₀ * R) * (R ^ n / n.factorial) by
        rw [pow_succ']; ring]
    exact (div_lt_one (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp h1
  set x : ℝ := 2 * ((n : ℝ) + 1)
  have hx : 1 < x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  set a : ℝ := (n.factorial : ℝ) / M ^ (n + 1)
  have ha_ge1 : 1 ≤ a := by
    have hMR : M ≤ R := le_mul_of_one_le_right hM_pos.le (Real.one_le_exp (by positivity))
    have hle : M ^ (n + 1) ≤ (n.factorial : ℝ) :=
      (pow_le_pow_left₀ hM_pos.le hMR _).trans
        ((le_mul_of_one_le_left (by positivity) hK₀_ge1).trans hlt.le)
    exact (one_le_div (pow_pos hM_pos _)).mpr hle
  have hG1 : ‖Complex.Gamma ((x : ℂ) / 2)‖ = n.factorial := by
    rw [show (x : ℂ) / 2 = (((n : ℝ) + 1 : ℝ) : ℂ) by dsimp [x]; push_cast; ring,
      Complex.Gamma_ofReal, Real.Gamma_nat_eq_factorial, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hG2 : ‖Complex.Gamma (x : ℂ)‖ = (2 * n + 1).factorial := by
    rw [show (x : ℂ) = ((((2 * n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) by dsimp [x]; push_cast; ring,
      Complex.Gamma_ofReal, Real.Gamma_nat_eq_factorial, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hGR : a ≤ ‖Gammaℝ (x : ℂ)‖ := by
    rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hG1,
      show (-(x : ℂ) / 2).re = -((n + 1 : ℕ) : ℝ) by
        simp only [div_ofNat_re, neg_re, ofReal_re, x]; push_cast; ring,
      Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos Real.pi_pos _)
      (pow_le_pow_left₀ Real.pi_pos.le (by dsimp [M]; nlinarith [Real.pi_gt_three]) _)
  have hGC : a ≤ ‖Gammaℂ (x : ℂ)‖ := by
    rw [Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two,
      show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hG2,
      show (-(x : ℂ)).re = -((2 * (n + 1) : ℕ) : ℝ) by
        simp only [neg_re, ofReal_re, x]; push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, pow_mul, mul_assoc 2, inv_mul_eq_div]
    have hf : (n.factorial : ℝ) ≤ (2 * n + 1).factorial :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    exact (div_le_div_of_nonneg_right hf (pow_pos hM_pos (n + 1)).le).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)
  have hlower : a ≤ ‖dedekindXi K (x : ℂ)‖ := by
    rw [dedekindXi_eq_mul_dedekindZeta (by simpa using hx)]
    simp only [norm_mul, norm_pow,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K)))]
    have hpoly : 1 ≤ ‖(1 / 2 : ℂ)‖ * ‖(x : ℂ)‖ * ‖(x : ℂ) - 1‖ := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (by linarith)]
      dsimp [x]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hD_ge1 : 1 ≤ ((discr K).natAbs : ℝ) ^ ((x : ℂ) / 2).re :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (discr_ne_zero K)))
        (by simp only [div_ofNat_re, ofReal_re]; positivity)
    have hZ_ge1 : 1 ≤ ‖dedekindZeta K (x : ℂ)‖ :=
      (BrauerSiegel.dedekindZeta_real_ge_one hx).2.trans (Complex.re_le_norm _)
    have hcard : nrRealPlaces K + nrComplexPlaces K ≠ 0 := by
      rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]; exact Fintype.card_ne_zero
    have ha_pow : a ≤ ‖Gammaℝ (x : ℂ)‖ ^ nrRealPlaces K * ‖Gammaℂ (x : ℂ)‖ ^ nrComplexPlaces K :=
      (le_self_pow₀ ha_ge1 hcard).trans <| by
        rw [pow_add]; exact mul_le_mul (pow_le_pow_left₀ (by linarith) hGR _)
          (pow_le_pow_left₀ (by linarith) hGC _) (by positivity) (by positivity)
    calc a = 1 * 1 * a * 1 := by ring
      _ ≤ (‖(1 / 2 : ℂ)‖ * ‖(x : ℂ)‖ * ‖(x : ℂ) - 1‖) * ((discr K).natAbs : ℝ) ^ ((x : ℂ) / 2).re *
          (‖Gammaℝ (x : ℂ)‖ ^ nrRealPlaces K * ‖Gammaℂ (x : ℂ)‖ ^ nrComplexPlaces K) *
          ‖dedekindZeta K (x : ℂ)‖ := by gcongr
      _ = _ := by ring
  have hup := hupper (x : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ x)] at hup
  have h3 : a ≤ K₀ * Real.exp (2 * C) ^ (n + 1) :=
    (hlower.trans (hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      ).trans_eq (by rw [← Real.exp_nat_mul]; congr 2; dsimp [x]; push_cast; ring)
  have h4 : (n.factorial : ℝ) ≤ K₀ * R ^ (n + 1) := by
    have := mul_le_mul_of_nonneg_right h3 (pow_pos hM_pos (n + 1)).le
    rw [div_mul_cancel₀ _ (pow_pos hM_pos _).ne'] at this
    exact this.trans_eq (by dsimp [R]; rw [mul_pow]; ring)
  linarith

/-- Every Dedekind zeta function has at least one nontrivial zero. -/
theorem nontrivialZeros_nonempty (K : Type*) [Field K] [NumberField K]
    : (nontrivialZeros K).Nonempty :=
  (nontrivialZeros_infinite K).nonempty

/-- Height $h(K)$ of the lowest-lying nontrivial zero of $\zeta_K$. -/
def firstZeroHeight (K : Type*) [Field K] [NumberField K]
    : ℝ := sInf ((fun ρ : ℂ ↦ |ρ.im|) '' nontrivialZeros K)

/-- Definitional unfolding of `firstZeroHeight`. -/
theorem firstZeroHeight_def (K : Type*) [Field K] [NumberField K] :
    firstZeroHeight K = sInf ((fun ρ : ℂ ↦ |ρ.im|) '' nontrivialZeros K) := by rfl

/-- The first zero height $h(K)$ is nonnegative. -/
theorem firstZeroHeight_nonneg (K : Type*) [Field K] [NumberField K] : 0 ≤ firstZeroHeight K :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

private lemma isLeast_abs_im_of_subset_nontrivialZeros {K : Type*} [Field K] [NumberField K]
    {A : Set ℂ} (hA : A ⊆ nontrivialZeros K) (hne : A.Nonempty) :
    IsLeast ((fun ρ : ℂ ↦ |ρ.im|) '' A) (sInf ((fun ρ : ℂ ↦ |ρ.im|) '' A)) := by
  classical
  obtain ⟨ρ₀, hρ₀⟩ := hne
  let B : Set ℂ := {ρ ∈ A | |ρ.im| ≤ |ρ₀.im|}
  have hB_fin : B.Finite := (nontrivialZeros_norm_le_finite K (1 + |ρ₀.im|)).subset
    fun ρ ⟨hρA, hle⟩ ↦ ⟨hA hρA, (norm_le_one_add_abs_im (hA hρA)).trans (by linarith)⟩
  obtain ⟨ρm, hρm_mem, hρm_min⟩ := hB_fin.toFinset.exists_min_image (fun ρ : ℂ ↦ |ρ.im|)
    ⟨ρ₀, (Set.Finite.mem_toFinset hB_fin).mpr ⟨hρ₀, le_rfl⟩⟩
  have hρmB : ρm ∈ B := (Set.Finite.mem_toFinset hB_fin).mp hρm_mem
  have hleast : IsLeast ((fun ρ : ℂ ↦ |ρ.im|) '' A) |ρm.im| :=
    ⟨⟨ρm, hρmB.1, rfl⟩, fun _ ⟨ρ, hρA, hy⟩ ↦ hy ▸ if hle : |ρ.im| ≤ |ρ₀.im| then
      hρm_min ρ ((Set.Finite.mem_toFinset hB_fin).mpr ⟨hρA, hle⟩)
    else hρmB.2.trans (le_of_not_ge hle)⟩
  rwa [hleast.csInf_eq]

/-- $h(K)$ is the minimum of $|\mathrm{Im}\,\rho|$ over nontrivial zeros of $\zeta_K$. -/
theorem isLeast_firstZeroHeight (K : Type*) [Field K] [NumberField K] :
    IsLeast ((fun ρ : ℂ ↦ |ρ.im|) '' nontrivialZeros K) (firstZeroHeight K) :=
  isLeast_abs_im_of_subset_nontrivialZeros Subset.rfl (nontrivialZeros_nonempty K)

/-- Critical-line zeros of $\zeta_K$ with positive imaginary part. -/
def criticalLinePosZeros (K : Type*) [Field K] [NumberField K]
    : Set ℂ := {ρ : ℂ | ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ dedekindZetaC K ρ = 0}

/-- Definitional unfolding of `criticalLinePosZeros`. -/
theorem criticalLinePosZeros_def (K : Type*) [Field K] [NumberField K] :
    criticalLinePosZeros K = {ρ : ℂ | ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ dedekindZetaC K ρ = 0} := by rfl

/-- Membership characterization for `criticalLinePosZeros`. -/
@[simp, grind =]
theorem mem_criticalLinePosZeros_iff {K : Type*} [Field K] [NumberField K] {ρ : ℂ} :
    ρ ∈ criticalLinePosZeros K ↔ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ dedekindZetaC K ρ = 0 := by rfl

/-- Height $\tau(K)$ of the lowest critical-line zero of $\zeta_K$ with positive imaginary part. -/
def firstCriticalLineZeroHeight (K : Type*) [Field K] [NumberField K]
    : ℝ := sInf ((fun ρ : ℂ ↦ |ρ.im|) '' criticalLinePosZeros K)

/-- Definitional unfolding of `firstCriticalLineZeroHeight`. -/
theorem firstCriticalLineZeroHeight_def (K : Type*) [Field K] [NumberField K] :
    firstCriticalLineZeroHeight K = sInf ((fun ρ : ℂ ↦ |ρ.im|) '' criticalLinePosZeros K) := by rfl

/-- $\tau(K)$ is nonnegative. -/
theorem firstCriticalLineZeroHeight_nonneg (K : Type*) [Field K] [NumberField K]
    : 0 ≤ firstCriticalLineZeroHeight K :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Under GRH for $K$, $\tau(K)$ is attained as the minimum of $|\mathrm{Im}\,\rho|$ over
critical-line zeros with positive imaginary part. -/
theorem isLeast_firstCriticalLineZeroHeight_of_GRH {K : Type*} [Field K] [NumberField K]
    (hGRH : NumberField.RiemannHypothesis K) :
    IsLeast ((fun ρ : ℂ ↦ |ρ.im|) '' criticalLinePosZeros K) (firstCriticalLineZeroHeight K) := by
  have hne : (criticalLinePosZeros K).Nonempty := by
    obtain ⟨ρ, hρZ, hρNR⟩ := ((nontrivialZeros_infinite K).sdiff
      (realNontrivialZeros_finite K)).nonempty
    have hhalf := hGRH ρ hρZ.1 hρZ.2.1 hρZ.2.2
    rcases lt_or_gt_of_ne (fun h0 ↦ hρNR ⟨hρZ, h0⟩) with hneg | hpos
    · exact ⟨starRingEnd ℂ ρ, by simpa using hhalf, by simp; linarith,
        (mem_nontrivialZeros_conj_iff.mpr hρZ).2.2⟩
    · exact ⟨ρ, hhalf, hpos, hρZ.2.2⟩
  exact isLeast_abs_im_of_subset_nontrivialZeros
    (fun _ hρ ↦ ⟨by linarith [hρ.1], by linarith [hρ.1], hρ.2.2⟩) hne

private lemma exists_norm_dedekindXi_le_exp_mul_log (K : Type*) [Field K] [NumberField K] :
    ∃ C > (0 : ℝ), ∀ s : ℂ, ‖dedekindXi K s‖ ≤ Real.exp (C * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  have hlog2 (z : ℂ) : (1 / 2 : ℝ) ≤ Real.log (2 + ‖z‖) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith [norm_nonneg z] : (2 : ℝ) ≤ 2 + ‖z‖)
    norm_num at h1; linarith
  have hD_pos : (0 : ℝ) < (discr K).natAbs :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have hs2 : LSeriesSummable (fun n ↦ (dedekindZetaCoeff K n : ℂ)) (2 : ℂ) :=
    (LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by norm_num)
  set Z₂ : ℝ := 1 + ∑' n : ℕ, ‖LSeries.term (fun k ↦ (dedekindZetaCoeff K k : ℂ)) (2 : ℂ) n‖
  have hZ₂_ge1 : 1 ≤ Z₂ := by
    have : 0 ≤ ∑' n : ℕ, ‖LSeries.term (fun k ↦ (dedekindZetaCoeff K k : ℂ)) (2 : ℂ) n‖ :=
      tsum_nonneg fun _ ↦ norm_nonneg _
    dsimp [Z₂]; linarith
  have hzeta_le (s : ℂ) (hs : 2 ≤ s.re) : ‖dedekindZeta K s‖ ≤ Z₂ := by
    rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries]
    have hsc := (LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by linarith : 1 < s.re)
    refine ((norm_tsum_le_tsum_norm hsc.norm).trans (hsc.norm.tsum_le_tsum (fun n ↦ ?_)
      hs2.norm)).trans (by dsimp [Z₂]; linarith)
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · have hp : 0 < n := Nat.pos_of_ne_zero hn
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos hp, Complex.norm_natCast_cpow_of_pos hp]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) (by simpa using hs))
  set A₁ : ℝ := 4 + 2 * Real.log (discr K).natAbs + nrRealPlaces K +
    3 * nrComplexPlaces K + 2 * Real.log Z₂ + 1
  have hA₁_pos : 0 < A₁ := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (discr_ne_zero K)))
    have := Real.log_nonneg hZ₂_ge1; dsimp [A₁]; positivity
  have h1s_exp (z : ℂ) : 1 + ‖z‖ ≤ Real.exp (2 * ((1 + ‖z‖) * Real.log (2 + ‖z‖))) :=
    (by nlinarith [hlog2 z, norm_nonneg z] : 1 + ‖z‖ ≤ 2 * ((1 + ‖z‖) * Real.log (2 + ‖z‖))).trans
      (by linarith [Real.add_one_le_exp (2 * ((1 + ‖z‖) * Real.log (2 + ‖z‖)))])
  have hright (s : ℂ) (hs : 4 ≤ s.re) :
      ‖dedekindXi K s‖ ≤ Real.exp (A₁ * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
    set U : ℝ := (1 + ‖s‖) * Real.log (2 + ‖s‖)
    have hU : (1 / 2 : ℝ) ≤ U := by dsimp [U]; nlinarith [hlog2 s, norm_nonneg s]
    have hG (w : ℂ) (hw : 2 ≤ w.re) (hwn : ‖w‖ ≤ ‖s‖) : ‖Complex.Gamma w‖ ≤ Real.exp U :=
      (Complex.norm_Gamma_le_Gamma_re (by linarith)).trans <|
        (Real.Gamma_le_exp_mul_log (by linarith)).trans <| Real.exp_le_exp.mpr <|
          mul_le_mul (by linarith [Complex.re_le_norm w])
            (Real.log_le_log (by linarith) (by linarith [Complex.re_le_norm w]))
            (Real.log_nonneg (by linarith)) (by positivity)
    rw [dedekindXi_eq_mul_dedekindZeta (by linarith : 1 < s.re)]; simp only [norm_mul, norm_pow]
    have hpoly : ‖(1 / 2 : ℂ)‖ * ‖s‖ * ‖s - 1‖ ≤ Real.exp (4 * U) := by
      have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by linarith [norm_sub_le s (1 : ℂ), norm_one (α := ℂ)]
      have hh : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
      calc _ ≤ 1 * (1 + ‖s‖) * (1 + ‖s‖) := by gcongr; linarith
        _ ≤ Real.exp (2 * U) * Real.exp (2 * U) := by rw [one_mul]; gcongr <;> exact h1s_exp s
        _ = Real.exp (4 * U) := by rw [← Real.exp_add]; congr 1; ring
    have hDpow : ‖(((discr K).natAbs : ℝ) : ℂ) ^ (s / 2)‖ ≤
        Real.exp ((2 * Real.log (discr K).natAbs) * U) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hD_pos, Real.rpow_def_of_pos hD_pos]
      have hsre : (s / 2).re ≤ 2 * U := by
        have : (s / 2).re ≤ ‖s‖ := by simp only [div_ofNat_re]; linarith [Complex.re_le_norm s]
        dsimp [U]; nlinarith [hlog2 s, norm_nonneg s]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hsre
        (Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))))).trans_eq
        (by ring))
    have hGR : ‖Gammaℝ s‖ ^ nrRealPlaces K ≤ Real.exp ((nrRealPlaces K : ℝ) * U) := by
      refine (pow_le_pow_left₀ (b := Real.exp U) (norm_nonneg _) ?_ _).trans_eq
        (by rw [← Real.exp_nat_mul])
      rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
          (by simp; linarith)) (hG (s / 2) (by simp; linarith)
          (by rw [norm_div, Complex.norm_two]; linarith [norm_nonneg s]))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hGC : ‖Gammaℂ s‖ ^ nrComplexPlaces K ≤ Real.exp ((3 * (nrComplexPlaces K : ℝ)) * U) := by
      refine (pow_le_pow_left₀ (b := Real.exp (3 * U)) (norm_nonneg _) ?_ _).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
      rw [Gammaℂ_def, norm_mul, norm_mul, Complex.norm_two,
        show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have h2e : (2 : ℝ) ≤ Real.exp (2 * U) := (by norm_num : (2 : ℝ) = 1 + 1).trans_le
        ((Real.add_one_le_exp 1).trans (Real.exp_le_exp.mpr (by linarith)))
      exact (mul_le_mul (mul_le_mul h2e (Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [Real.pi_gt_three]) (by simp; linarith)) (by positivity) (by positivity))
        (hG s (by linarith) le_rfl) (norm_nonneg _) (by positivity)).trans_eq
        (by rw [mul_one, ← Real.exp_add]; congr 1; ring)
    have hZ : ‖dedekindZeta K s‖ ≤ Real.exp ((2 * Real.log Z₂) * U) :=
      (hzeta_le s (by linarith)).trans <| (Real.exp_log (zero_lt_one.trans_le hZ₂_ge1)
        ).symm.trans_le (Real.exp_le_exp.mpr (by have := Real.log_nonneg hZ₂_ge1; nlinarith))
    calc _ ≤ Real.exp (4 * U) * Real.exp ((2 * Real.log (discr K).natAbs) * U) *
            Real.exp ((nrRealPlaces K : ℝ) * U) * Real.exp ((3 * (nrComplexPlaces K : ℝ)) * U) *
            Real.exp ((2 * Real.log Z₂) * U) := by gcongr
      _ ≤ _ := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp [A₁, U]; nlinarith)
  have hΛ4 : 0 ≤ (completedDedekindZeta₀ K 4).re := by
    simpa using (completedDedekindZeta₀_real_nonneg (K := K) 4).2
  set M₀ : ℝ := 2 * (completedDedekindZeta₀ K 4).re + zetaKernelConst K + 1
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith [zetaKernelConst_pos (K := K)]
  set C_all : ℝ := 4 * A₁ + 2 * max (Real.log M₀) 0 + 5
  refine ⟨C_all, by have := le_max_right (Real.log M₀) 0; dsimp [C_all]; linarith, fun s ↦ ?_⟩
  set U : ℝ := (1 + ‖s‖) * Real.log (2 + ‖s‖)
  have hU : (1 / 2 : ℝ) ≤ U := by dsimp [U]; nlinarith [hlog2 s, norm_nonneg s]
  rw [show C_all * (1 + ‖s‖) * Real.log (2 + ‖s‖) = C_all * U by dsimp [U]; ring]
  by_cases hgt : 4 < s.re
  · exact (hright s hgt.le).trans (Real.exp_le_exp.mpr (by
      have := le_max_right (Real.log M₀) 0; dsimp [C_all, U]; nlinarith))
  · by_cases hlt : s.re < -3
    · rw [← dedekindXi_one_sub]
      refine (hright (1 - s) (by simp; linarith)).trans (Real.exp_le_exp.mpr ?_)
      have hnorm : ‖1 - s‖ ≤ 1 + ‖s‖ := (norm_sub_le (1 : ℂ) s).trans (by simp [add_comm])
      have hlg : Real.log (2 + ‖1 - s‖) ≤ 2 * Real.log (2 + ‖s‖) := by
        have h1 := Real.log_le_log (by positivity)
          (by linarith [norm_nonneg s] : 2 + ‖1 - s‖ ≤ 2 * (2 + ‖s‖))
        have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
          (by linarith [norm_nonneg s] : (2 : ℝ) ≤ 2 + ‖s‖)
        rw [Real.log_mul (by norm_num) (by positivity)] at h1; linarith
      have := le_max_right (Real.log M₀) 0
      calc A₁ * (1 + ‖1 - s‖) * Real.log (2 + ‖1 - s‖)
          ≤ A₁ * (2 * (1 + ‖s‖)) * (2 * Real.log (2 + ‖s‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg s]) hA₁_pos.le) hlg
              (Real.log_nonneg (by linarith [norm_nonneg (1 - s)])) (by positivity)
        _ ≤ C_all * U := by dsimp [C_all, U]; nlinarith
    · push Not at hgt hlt
      have hstrip := norm_completedDedekindZeta₀_le (K := K) hlt hgt
      have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by linarith [norm_sub_le s (1 : ℂ), norm_one (α := ℂ)]
      have hmid : ‖dedekindXi K s‖ ≤ M₀ * (1 + ‖s‖) ^ 2 := by
        rw [dedekindXi_def]
        have hcn : ‖(zetaKernelConst K : ℂ)‖ = zetaKernelConst K := by
          rw [Complex.norm_real, Real.norm_of_nonneg (zetaKernelConst_pos (K := K)).le]
        have hh : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
        calc _ ≤ ‖(1 / 2 : ℂ)‖ * ‖s‖ * ‖s - 1‖ * ‖completedDedekindZeta₀ K s‖ + zetaKernelConst K :=
              (norm_add_le _ _).trans_eq (by simp only [norm_mul, hcn])
          _ ≤ 1 * (1 + ‖s‖) * (1 + ‖s‖) * (2 * (completedDedekindZeta₀ K 4).re) +
                zetaKernelConst K := by gcongr; linarith
          _ ≤ M₀ * (1 + ‖s‖) ^ 2 := by
              have : 1 ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
              dsimp [M₀]; nlinarith [zetaKernelConst_pos (K := K)]
      have h1s : (1 + ‖s‖) ^ 2 ≤ Real.exp (4 * U) :=
        (pow_le_pow_left₀ (by positivity) (h1s_exp s) 2).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      have hM₀_e : M₀ ≤ Real.exp ((2 * max (Real.log M₀) 0) * U) :=
        (Real.exp_log hM₀_pos).symm.trans_le (Real.exp_le_exp.mpr
          (by nlinarith [le_max_left (Real.log M₀) 0, le_max_right (Real.log M₀) 0]))
      calc ‖dedekindXi K s‖ ≤ Real.exp ((2 * max (Real.log M₀) 0) * U) * Real.exp (4 * U) :=
            hmid.trans (by gcongr)
        _ ≤ Real.exp (C_all * U) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [C_all]; nlinarith)

/-- **Zero-counting estimate (`\label{N_K}`)**: $N_K(T) \ll T(\log T + 2)$ as $T \to \infty$. -/
theorem zeroCount_isBigO (K : Type*) [Field K] [NumberField K] :
    (fun T : ℝ ↦ (zeroCount K T : ℝ)) =O[atTop] (fun T : ℝ ↦ T * (Real.log T + 2)) := by
  classical
  obtain ⟨C, hC_pos, hxi_bd⟩ := exists_norm_dedekindXi_le_exp_mul_log K
  have hxi0_pos : 0 < ‖dedekindXi K 0‖ := norm_pos_iff.mpr dedekindXi_zero_ne_zero
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B : ℝ := (12 * C + max (-Real.log ‖dedekindXi K 0‖) 0) / Real.log 2
  refine Asymptotics.IsBigO.of_bound B ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  set r : ℝ := T + 1; have hr_pos : 0 < r := by dsimp [r]; linarith
  have han : AnalyticOnNhd ℂ (dedekindXi K) univ := analyticOnNhd_dedekindXi
  have hcount_le : (zeroCount K T : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor (dedekindXi K) (closedBall 0 r) u : ℤ) : ℝ) := by
    let S₀ : Set (MeromorphicOn.divisor (dedekindXi K) univ).support :=
      {ρ | (ρ : ℂ) ∈ upperZerosLE K T}
    have hle := han.tsum_divisor_subtype_le_sum_closedBall (R := r) S₀ fun ρ hρ ↦ by
      have h2 := norm_le_one_add_abs_im hρ.1; rw [abs_of_pos hρ.2.1] at h2
      dsimp [r]; linarith [hρ.2.2]
    let hfin := upperZerosLE_finite K T; let F := hfin.toFinset
    let e : S₀ ≃ F :=
      { toFun := fun ρ ↦ ⟨ρ.1.1, (Set.Finite.mem_toFinset hfin).mpr ρ.2⟩
        invFun := fun ρ ↦ ⟨⟨ρ.1, by
          rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
            (differentiable_dedekindXi.analyticAt ρ.1) (mem_univ _)]
          exact Nat.cast_ne_zero.mpr (zeroMult_ne_zero_iff.mpr
            ((Set.Finite.mem_toFinset hfin).mp ρ.2).1)⟩, (Set.Finite.mem_toFinset hfin).mp ρ.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hEq : (zeroCount K T : ℝ) =
        ∑' ρ : S₀, (MeromorphicOn.divisor (dedekindXi K) univ ρ.1 : ℝ) := by
      rw [zeroCount_def, finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.cast_sum,
        ← e.symm.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp only [e, Equiv.coe_fn_symm_mk]
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
        (differentiable_dedekindXi.analyticAt ρ.1) (mem_univ _), Int.cast_natCast, zeroMult_def]
    linarith
  set M : ℝ := Real.exp (C * (1 + 2 * r) * Real.log (2 + 2 * r))
  have hj := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := r) (R := 2 * r) (M := M)
    (by rw [abs_of_pos hr_pos]; exact hr_pos)
    (by rw [abs_of_pos hr_pos, abs_of_pos (by linarith)]; linarith)
    (Real.one_le_exp (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))))
    (fun z _ ↦ differentiable_dedekindXi.analyticAt z) dedekindXi_zero_ne_zero
    (fun z hz ↦ by
      rw [abs_of_pos (by linarith : 0 < 2 * r), mem_sphere, dist_zero_right] at hz
      simpa [M, hz] using hxi_bd z)
  rw [abs_of_pos hr_pos, mul_div_cancel_right₀ 2 hr_pos.ne',
    Real.log_div (Real.exp_pos _).ne' hxi0_pos.ne', Real.log_exp] at hj
  have hlog_le : Real.log (2 + 2 * r) ≤ 3 * (Real.log T + 2) := by
    have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_log (by norm_num) (by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
      : (4 : ℝ) ≤ Real.exp 2)).trans_eq (Real.log_exp 2)
    calc Real.log (2 + 2 * r) ≤ Real.log (4 * T) :=
          Real.log_le_log (by positivity) (by dsimp [r]; linarith)
      _ = Real.log 4 + Real.log T := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 3 * (Real.log T + 2) := by linarith
  have hnum : C * (1 + 2 * r) * Real.log (2 + 2 * r) - Real.log ‖dedekindXi K 0‖ ≤
      (12 * C + max (-Real.log ‖dedekindXi K 0‖) 0) * (T * (Real.log T + 2)) := by
    have h1 : C * (1 + 2 * r) * Real.log (2 + 2 * r) ≤ 12 * C * (T * (Real.log T + 2)) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp [r]; linarith : 1 + 2 * r ≤ 4 * T)
        hC_pos.le) hlog_le (Real.log_nonneg (by linarith)) (by positivity)).trans_eq (by ring)
    have h2 : -Real.log ‖dedekindXi K 0‖ ≤
        max (-Real.log ‖dedekindXi K 0‖) 0 * (T * (Real.log T + 2)) :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) (by nlinarith))
    linarith
  exact (hcount_le.trans hj).trans ((div_le_div_of_nonneg_right hnum hlog2_pos.le).trans_eq
    (by dsimp [B]; ring))

end Zeros

/-! ### 2. Euler Product and Lemma 2.1 (`\label{Euler}`, `\label{ideals}`) -/

section EulerAndLemma21

variable {K : Type*} [Field K] [NumberField K]

/-- **Euler product (`\label{Euler}`)**:
$\zeta_K(s) = \prod_{\mathfrak{p}} (1 - (N\mathfrak{p})^{-s})^{-1}$
for $\mathrm{Re}\,s > 1$. -/
theorem dedekindZeta_eq_tprod_euler {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      ∏' P : HeightOneSpectrum (𝓞 K), (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹ :=
  (TauCeti.dedekindZeta_eulerProduct_hasProd hs).tprod_eq.symm

/-- **Lemma 2.1 (logarithmic ratio, `HasSum` form)** for $\sigma_0, \sigma_1 > 1$. -/
theorem hasSum_log_dedekindZeta_div {σ₀ σ₁ : ℝ} (h0 : 1 < σ₀) (h1 : 1 < σ₁) :
    HasSum (fun P : HeightOneSpectrum (𝓞 K) ↦
        Real.log ((1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ₀)) /
          (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ₁))))
      (Real.log ((dedekindZeta K σ₁).re / (dedekindZeta K σ₀).re)) := by
  have hs0 := (TauCeti.summable_neg_log_one_sub_absNorm_rpow (K := K) h0).hasSum
  have hs1 := (TauCeti.summable_neg_log_one_sub_absNorm_rpow (K := K) h1).hasSum
  rw [← TauCeti.log_dedekindZeta_re_eq_tsum_neg_log_one_sub h0] at hs0
  rw [← TauCeti.log_dedekindZeta_re_eq_tsum_neg_log_one_sub h1] at hs1
  have hsub := hs1.sub hs0
  rw [← Real.log_div (TauCeti.dedekindZeta_re_pos h1).ne'
    (TauCeti.dedekindZeta_re_pos h0).ne'] at hsub
  refine hsub.congr_fun fun P ↦ ?_
  rw [Real.log_div (by linarith [P.absNorm_rpow_neg_le_half h0.le] : (0 : ℝ) < _).ne'
    (by linarith [P.absNorm_rpow_neg_le_half h1.le] : (0 : ℝ) < _).ne']; ring

/-- Summability of the prime-ideal logarithmic Euler ratio for $\sigma_0, \sigma_1 > 1$. -/
theorem summable_log_euler_ratio {σ₀ σ₁ : ℝ} (h0 : 1 < σ₀) (h1 : 1 < σ₁) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦
      Real.log ((1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ₀)) /
        (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ₁))) :=
  (hasSum_log_dedekindZeta_div h0 h1).summable

/-- **Lemma 2.1 (logarithmic ratio, `\label{ideals}`)** for $\sigma_0, \sigma_1 > 1$. -/
theorem log_dedekindZeta_div_eq_tsum {σ₀ σ₁ : ℝ} (h0 : 1 < σ₀) (h1 : 1 < σ₁) :
    Real.log ((dedekindZeta K σ₁).re / (dedekindZeta K σ₀).re) =
      ∑' P : HeightOneSpectrum (𝓞 K),
        Real.log ((1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ₀)) /
          (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ₁))) :=
  (hasSum_log_dedekindZeta_div h0 h1).tsum_eq.symm

private lemma one_div_cpow_pow_succ (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) (s : ℂ) :
    ((1 : ℂ) / (Ideal.absNorm P.asIdeal : ℂ) ^ s) ^ (e + 1) =
      ((Ideal.absNorm P.asIdeal : ℂ) ^ (((e + 1 : ℕ) : ℂ) * s))⁻¹ := by
  rw [one_div, inv_pow, ← Complex.cpow_nat_mul]

private lemma summable_prime_pow_log_norm {s : ℂ} (hs : 1 < s.re) :
    Summable fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      ‖Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) /
        ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (((pe.2 + 1 : ℕ) : ℂ) * s))‖ := by
  obtain ⟨σ₀, h1σ, hσs⟩ := exists_between hs
  have hsum0 : Summable
      (idealTerm K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction (σ₀ : ℂ)) := by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one]
    exact summable_idealTerm_one_iff.mpr (by simpa using h1σ)
  refine ((1 : MultiplicativeIdealWeight K).summable_log_absNorm_mul_norm_prime_pow
    (s := (σ₀ : ℂ)) (s' := s) (by simpa using hσs) hsum0).congr fun pe ↦ ?_
  have hN2 := TauCeti.two_le_absNorm_asIdeal_real pe.1
  rw [MultiplicativeIdealWeight.one_apply, ite_eq_right pe.1.ne_bot, ← norm_pow,
    one_div_cpow_pow_succ, norm_div, div_eq_mul_inv, norm_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (by linarith), Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith))]

/-- **Lemma 2.1 (prime-power expansion of $-\zeta_K'/\zeta_K$)** for $\mathrm{Re}\,s > 1$. -/
theorem neg_logDeriv_dedekindZeta_eq_tsum_prime_pow {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (dedekindZeta K) s =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) /
          ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (((pe.2 + 1 : ℕ) : ℂ) * s)) := by
  have heq : dedekindZeta K =
      LSeries (normCoeff K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction) :=
    funext fun _ ↦ by
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
        TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
  have habs := TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded (K := K)
    (f := (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction) (C := 1)
    (fun _ ↦ by rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one]; simp) hs
  rw [heq, (1 : MultiplicativeIdealWeight K).logDeriv_LSeries_eq_tsum_prime_pow habs, ← tsum_neg]
  exact tsum_congr fun pe ↦ by
    rw [neg_neg, MultiplicativeIdealWeight.one_apply, ite_eq_right pe.1.ne_bot,
      one_div_cpow_pow_succ, div_eq_mul_inv]

private lemma prime_cpow_inv_props {s : ℂ} (hs : 1 < s.re) (P : HeightOneSpectrum (𝓞 K)) :
    ‖((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹‖ < 1 ∧ (Ideal.absNorm P.asIdeal : ℂ) ^ s ≠ 0 ∧
      (Ideal.absNorm P.asIdeal : ℂ) ^ s - 1 ≠ 0 ∧
      (1 : ℂ) - ((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹ ≠ 0 := by
  have hpow : (Ideal.absNorm P.asIdeal : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl P.natCast_absNorm_ne_zero)
  have hsub := P.absNorm_cpow_sub_one_ne_zero (zero_lt_one.trans hs)
  refine ⟨by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ (P.one_lt_norm_absNorm_cpow (zero_lt_one.trans hs)),
    hpow, hsub, ?_⟩
  rw [show (1 : ℂ) - ((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹ =
    ((Ideal.absNorm P.asIdeal : ℂ) ^ s - 1) / (Ideal.absNorm P.asIdeal : ℂ) ^ s by
      field_simp [hpow]]
  exact div_ne_zero hsub hpow

/-- **Prime-grouped expansion of $-\zeta_K'/\zeta_K$** for $\mathrm{Re}\,s > 1$. -/
theorem neg_logDeriv_dedekindZeta_eq_tsum_primes {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (dedekindZeta K) s =
      ∑' P : HeightOneSpectrum (𝓞 K),
        Complex.log (Ideal.absNorm P.asIdeal : ℂ) / ((Ideal.absNorm P.asIdeal : ℂ) ^ s - 1) := by
  rw [neg_logDeriv_dedekindZeta_eq_tsum_prime_pow hs,
    (summable_prime_pow_log_norm hs).of_norm.tsum_prod]
  refine tsum_congr fun P ↦ ?_
  obtain ⟨hr, hpow, hsub, h1r⟩ := prime_cpow_inv_props (K := K) hs P
  set r : ℂ := ((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹
  have hgeo : ∑' e : ℕ, r ^ (e + 1) = r * (1 - r)⁻¹ := by
    simpa [pow_succ'] using ((hasSum_geometric_of_norm_lt_one hr).mul_left r).tsum_eq
  have hrew : (∑' e : ℕ, Complex.log (Ideal.absNorm P.asIdeal : ℂ) /
      ((Ideal.absNorm P.asIdeal : ℂ) ^ (((e + 1 : ℕ) : ℂ) * s))) =
      ∑' e : ℕ, Complex.log (Ideal.absNorm P.asIdeal : ℂ) * r ^ (e + 1) :=
    tsum_congr fun e ↦ by rw [div_eq_mul_inv, ← one_div_cpow_pow_succ, one_div]
  rw [hrew, tsum_mul_left, hgeo]; dsimp [r] at h1r ⊢; field_simp [hpow, hsub, h1r]

private lemma tsum_succ_mul_pow_succ {r : ℂ} (hr : ‖r‖ < 1) :
    ∑' e : ℕ, ((e + 1 : ℕ) : ℂ) * r ^ (e + 1) = r / (1 - r) ^ 2 := by
  have hnorm : Summable fun n : ℕ ↦ ‖r ^ n‖ :=
    (summable_geometric_of_lt_one (norm_nonneg r) hr).congr fun n ↦ (norm_pow r n).symm
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm
  rw [tsum_geometric_of_norm_lt_one hr] at hprod
  have heq : ∑' e : ℕ, ((e + 1 : ℕ) : ℂ) * r ^ e = (1 - r)⁻¹ * (1 - r)⁻¹ := by
    rw [hprod]; refine tsum_congr fun n ↦ ?_
    calc ((n + 1 : ℕ) : ℂ) * r ^ n = ∑ _p ∈ Finset.antidiagonal n, r ^ n := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      _ = ∑ p ∈ Finset.antidiagonal n, r ^ p.1 * r ^ p.2 := Finset.sum_congr rfl fun p hp ↦ by
          rw [← pow_add, Finset.mem_antidiagonal.mp hp]
  calc _ = r * ∑' e : ℕ, ((e + 1 : ℕ) : ℂ) * r ^ e := by
        rw [← tsum_mul_left]; exact tsum_congr fun e ↦ by rw [pow_succ']; ring
    _ = r / (1 - r) ^ 2 := by rw [heq, ← sq, inv_pow, ← div_eq_mul_inv]

private lemma deriv_logDeriv_dedekindZeta_summable_and_eq {s : ℂ} (hs : 1 < s.re) :
    Summable (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
      ‖((pe.2 + 1 : ℕ) : ℂ) * (Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)) ^ 2 /
        ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (((pe.2 + 1 : ℕ) : ℂ) * s))‖) ∧
    deriv (logDeriv (dedekindZeta K)) s =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        ((pe.2 + 1 : ℕ) : ℂ) * (Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)) ^ 2 /
          ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (((pe.2 + 1 : ℕ) : ℂ) * s)) := by
  let R : ℝ := (s.re - 1) / 2; have hR : 0 < R := by dsimp [R]; linarith
  let σ : ℝ := 1 + R; have hσ_gt : 1 < σ := by dsimp [σ]; linarith
  have hball_re {z : ℂ} (hz : z ∈ closedBall s R) : σ ≤ z.re := by
    have hd : ‖z - s‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
    have h1 := Complex.abs_re_le_norm (z - s); rw [sub_re] at h1
    dsimp [σ, R] at *; linarith [neg_le_abs (z.re - s.re)]
  have hld_diff : DifferentiableOn ℂ (logDeriv (dedekindZeta K)) (closedBall s R) := fun z hz ↦ by
    have hz1 : 1 < z.re := hσ_gt.trans_le (hball_re hz)
    have hana : AnalyticAt ℂ (dedekindZeta K) z :=
      (analyticOnNhd_dedekindZetaCont_re_pos_ne_one z ⟨zero_lt_one.trans hz1,
        fun h ↦ by simp [h] at hz1⟩).congr (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz1] with w hw
        exact dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hw)
    rw [show logDeriv (dedekindZeta K) = fun w ↦ deriv (dedekindZeta K) w / dedekindZeta K w
      from funext fun _ ↦ logDeriv_apply _ _]
    exact (hana.deriv.div hana (TauCeti.dedekindZeta_ne_zero_of_one_lt_re hz1)
      ).differentiableAt.differentiableWithinAt
  let g : HeightOneSpectrum (𝓞 K) × ℕ → ℂ → ℂ := fun pe z ↦
    -(Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) /
      ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (((pe.2 + 1 : ℕ) : ℂ) * z)))
  have hg_exp (pe : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) :
      g pe z = (-Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)) *
        Complex.exp ((-(((pe.2 + 1 : ℕ) : ℂ) *
          Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ))) * z) := by
    dsimp [g]
    rw [Complex.cpow_def_of_ne_zero pe.1.natCast_absNorm_ne_zero, div_eq_mul_inv, ← Complex.exp_neg]
    ring_nf
  have hM_bd (pe : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) (hz : z ∈ sphere s R) :
      ‖g pe z‖ ≤ ‖Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) /
        ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (((pe.2 + 1 : ℕ) : ℂ) * (σ : ℂ)))‖ := by
    have hNpos : 0 < Ideal.absNorm pe.1.asIdeal :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp pe.1.ne_bot)
    dsimp [g]; rw [norm_neg, norm_div, norm_div, Complex.norm_natCast_cpow_of_pos hNpos,
      Complex.norm_natCast_cpow_of_pos hNpos]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow_of_exponent_le
        (one_le_two.trans (TauCeti.two_le_absNorm_asIdeal_real pe.1)) ?_)
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (hball_re (sphere_subset_closedBall hz)) (Nat.cast_nonneg _)
  obtain ⟨hsum_d, htsum_d⟩ := TauCeti.LFunctions.iteratedDeriv_div_factorial_tsum_eq hR 1 hld_diff
    (fun pe ↦ by rw [funext (hg_exp pe)]; exact ((differentiable_id.const_mul _).cexp.const_mul _
      ).differentiableOn)
    (summable_prime_pow_log_norm (by simpa using hσ_gt)) hM_bd
    (fun z hz ↦ by
      have hneg := neg_logDeriv_dedekindZeta_eq_tsum_prime_pow (K := K)
        (hσ_gt.trans_le (hball_re (sphere_subset_closedBall hz)))
      rw [← neg_neg (logDeriv (dedekindZeta K) z), hneg, ← tsum_neg])
  have hterm (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
      iteratedDeriv 1 (g pe) s / ((Nat.factorial 1 : ℕ) : ℂ) =
      ((pe.2 + 1 : ℕ) : ℂ) * (Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)) ^ 2 /
        ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (((pe.2 + 1 : ℕ) : ℂ) * s)) := by
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, funext (hg_exp pe)]
    set c : ℂ := -(((pe.2 + 1 : ℕ) : ℂ) * Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ))
    have h1 : HasDerivAt (fun z : ℂ ↦ c * z) c s := by simpa using (hasDerivAt_id' s).const_mul c
    rw [(h1.cexp.const_mul (-Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ))).deriv,
      Complex.cpow_def_of_ne_zero pe.1.natCast_absNorm_ne_zero, div_eq_mul_inv, ← Complex.exp_neg]
    dsimp [c]; ring_nf
  refine ⟨hsum_d.congr fun pe ↦ by rw [hterm pe], ?_⟩
  rw [tsum_congr hterm] at htsum_d
  simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] using htsum_d

/-- **Lemma 2.1 (prime-power expansion of $(\zeta_K'/\zeta_K)'$)** for $\mathrm{Re}\,s > 1$. -/
theorem deriv_logDeriv_dedekindZeta_eq_tsum_prime_pow {s : ℂ} (hs : 1 < s.re) :
    deriv (logDeriv (dedekindZeta K)) s =
      ∑' pe : HeightOneSpectrum (𝓞 K) × ℕ,
        ((pe.2 + 1 : ℕ) : ℂ) * (Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)) ^ 2 /
          ((Ideal.absNorm pe.1.asIdeal : ℂ) ^ (((pe.2 + 1 : ℕ) : ℂ) * s)) :=
  (deriv_logDeriv_dedekindZeta_summable_and_eq hs).2

/-- **Prime-grouped expansion of $(\zeta_K'/\zeta_K)'$** for $\mathrm{Re}\,s > 1$. -/
theorem deriv_logDeriv_dedekindZeta_eq_tsum_primes {s : ℂ} (hs : 1 < s.re) :
    deriv (logDeriv (dedekindZeta K)) s =
      ∑' P : HeightOneSpectrum (𝓞 K),
        (Ideal.absNorm P.asIdeal : ℂ) ^ s * (Complex.log (Ideal.absNorm P.asIdeal : ℂ)) ^ 2 /
          ((Ideal.absNorm P.asIdeal : ℂ) ^ s - 1) ^ 2 := by
  obtain ⟨hsum, heq⟩ := deriv_logDeriv_dedekindZeta_summable_and_eq (K := K) hs
  rw [heq, hsum.of_norm.tsum_prod]
  refine tsum_congr fun P ↦ ?_
  obtain ⟨hr, hpow, hsub, h1r⟩ := prime_cpow_inv_props (K := K) hs P
  set r : ℂ := ((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹
  have hrew : (∑' e : ℕ, ((e + 1 : ℕ) : ℂ) * (Complex.log (Ideal.absNorm P.asIdeal : ℂ)) ^ 2 /
      ((Ideal.absNorm P.asIdeal : ℂ) ^ (((e + 1 : ℕ) : ℂ) * s))) =
      ∑' e : ℕ, (Complex.log (Ideal.absNorm P.asIdeal : ℂ)) ^ 2 *
        (((e + 1 : ℕ) : ℂ) * r ^ (e + 1)) :=
    tsum_congr fun e ↦ by rw [div_eq_mul_inv, ← one_div_cpow_pow_succ, one_div]; ring
  rw [hrew, tsum_mul_left, tsum_succ_mul_pow_succ hr]
  dsimp [r] at h1r ⊢; field_simp [hpow, hsub, h1r]

private lemma exists_heightOneSpectrum : Nonempty (HeightOneSpectrum (𝓞 K)) := by
  have hne_top : Ideal.span {(2 : 𝓞 K)} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]; intro hu
    have hnorm := hu.map (Algebra.norm ℤ)
    rw [show (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 by simp, Algebra.norm_algebraMap] at hnorm
    exact absurd (Int.isUnit_iff.mp ((isUnit_pow_iff (Module.finrank_pos (R := ℤ) (M := 𝓞 K)).ne'
      ).mp hnorm)) (by decide)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne_top
  exact ⟨⟨M, hM.isPrime, fun hbot ↦ two_ne_zero <|
    Ideal.mem_bot.mp (hbot ▸ hle (Ideal.subset_span rfl))⟩⟩

private lemma two_le_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) (P : HeightOneSpectrum (𝓞 K)) :
    (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ σ :=
  (Real.rpow_one 2).symm.le.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two hσ.le).trans
    (Real.rpow_le_rpow zero_le_two (TauCeti.two_le_absNorm_asIdeal_real P) (by linarith)))

/-- Summability of $\sum_{\mathfrak{p}} \frac{\log N\mathfrak{p}}{(N\mathfrak{p})^\sigma - 1}$
for $\sigma > 1$. -/
theorem summable_log_div_absNorm_rpow_sub_one {σ : ℝ} (hσ : 1 < σ) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦
      Real.log (Ideal.absNorm P.asIdeal) / ((Ideal.absNorm P.asIdeal : ℝ) ^ σ - 1) := by
  have hslice := (summable_prime_pow_log_norm (K := K) (s := (σ : ℂ)) (by simpa using hσ)
    ).comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1 :
      Function.Injective fun P : HeightOneSpectrum (𝓞 K) ↦ (P, 0))
  refine Summable.of_nonneg_of_le (fun P ↦ div_nonneg
      (Real.log_nonneg (by linarith [TauCeti.two_le_absNorm_asIdeal_real P]))
      (by linarith [two_le_absNorm_rpow hσ P])) (fun P ↦ ?_) (hslice.mul_left 2)
  have h2 := TauCeti.two_le_absNorm_asIdeal_real P; have h2p := two_le_absNorm_rpow hσ P
  have hNpos : 0 < Ideal.absNorm P.asIdeal :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
  dsimp only [Function.comp_apply]
  rw [zero_add, Nat.cast_one, one_mul, norm_div, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (by linarith), Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hNpos), Complex.ofReal_re,
    ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Ideal.absNorm P.asIdeal)]

/-- Summability of $\sum_{\mathfrak{p}} \frac{(N\mathfrak{p})^\sigma \log^2 N\mathfrak{p}}
{((N\mathfrak{p})^\sigma - 1)^2}$ for $\sigma > 1$. -/
theorem summable_absNorm_rpow_mul_log_sq_div_sq {σ : ℝ} (hσ : 1 < σ) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦
      (Ideal.absNorm P.asIdeal : ℝ) ^ σ * Real.log (Ideal.absNorm P.asIdeal) ^ 2 /
        ((Ideal.absNorm P.asIdeal : ℝ) ^ σ - 1) ^ 2 := by
  have hslice := (deriv_logDeriv_dedekindZeta_summable_and_eq (K := K) (s := (σ : ℂ))
    (by simpa using hσ)).1.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1 :
      Function.Injective fun P : HeightOneSpectrum (𝓞 K) ↦ (P, 0))
  refine Summable.of_nonneg_of_le (fun P ↦ by have := two_le_absNorm_rpow hσ P; positivity)
    (fun P ↦ ?_) (hslice.mul_left 4)
  have h2 := TauCeti.two_le_absNorm_asIdeal_real P; have h2p := two_le_absNorm_rpow hσ P
  have hNpos : 0 < Ideal.absNorm P.asIdeal :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
  dsimp only [Function.comp_apply]
  rw [zero_add, Nat.cast_one, one_mul, one_mul, norm_div, norm_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (by linarith), Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hNpos), Complex.ofReal_re,
    ← mul_div_assoc, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [sq_nonneg (Real.log (Ideal.absNorm P.asIdeal)),
    (by nlinarith : ((Ideal.absNorm P.asIdeal : ℝ) ^ σ) ^ 2 ≤
      4 * ((Ideal.absNorm P.asIdeal : ℝ) ^ σ - 1) ^ 2)]

private lemma neg_logDeriv_dedekindZeta_ofReal {σ : ℝ} (hσ : 1 < σ) :
    -logDeriv (dedekindZeta K) (σ : ℂ) =
      ((∑' P : HeightOneSpectrum (𝓞 K),
        Real.log (Ideal.absNorm P.asIdeal) / ((Ideal.absNorm P.asIdeal : ℝ) ^ σ - 1) : ℝ) : ℂ) := by
  rw [neg_logDeriv_dedekindZeta_eq_tsum_primes (by simpa using hσ), Complex.ofReal_tsum]
  refine tsum_congr fun P ↦ ?_
  have h2 := TauCeti.two_le_absNorm_asIdeal_real P
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow (by linarith), Complex.ofReal_log (by linarith), Complex.ofReal_natCast]

/-- Real prime-sum expansion of $-\frac{\zeta_K'}{\zeta_K}(\sigma)$ for $\sigma > 1$. -/
theorem neg_logDeriv_dedekindZeta_real_eq_tsum_primes {σ : ℝ} (hσ : 1 < σ) :
    (-logDeriv (dedekindZeta K) (σ : ℂ)).re =
      ∑' P : HeightOneSpectrum (𝓞 K),
        Real.log (Ideal.absNorm P.asIdeal) / ((Ideal.absNorm P.asIdeal : ℝ) ^ σ - 1) := by
  rw [neg_logDeriv_dedekindZeta_ofReal hσ, Complex.ofReal_re]

/-- For real $\sigma > 1$, $-\frac{\zeta_K'}{\zeta_K}(\sigma)$ has zero imaginary part. -/
theorem neg_logDeriv_dedekindZeta_real_im {σ : ℝ} (hσ : 1 < σ) :
    (-logDeriv (dedekindZeta K) (σ : ℂ)).im = 0 := by
  rw [neg_logDeriv_dedekindZeta_ofReal hσ, Complex.ofReal_im]

/-- **Lemma 2.1**: $-\frac{\zeta_K'}{\zeta_K}(\sigma) > 0$ for $\sigma > 1$. -/
theorem neg_logDeriv_dedekindZeta_real_pos {σ : ℝ} (hσ : 1 < σ) :
    0 < (-logDeriv (dedekindZeta K) (σ : ℂ)).re := by
  rw [neg_logDeriv_dedekindZeta_real_eq_tsum_primes hσ]
  obtain ⟨P₀⟩ := exists_heightOneSpectrum (K := K)
  exact (summable_log_div_absNorm_rpow_sub_one (K := K) hσ).tsum_pos
    (fun P ↦ div_nonneg (Real.log_nonneg (by linarith [TauCeti.two_le_absNorm_asIdeal_real P]))
      (by linarith [two_le_absNorm_rpow hσ P])) P₀
    (div_pos (Real.log_pos (by linarith [TauCeti.two_le_absNorm_asIdeal_real P₀]))
      (by linarith [two_le_absNorm_rpow hσ P₀]))

private lemma deriv_logDeriv_dedekindZeta_ofReal {σ : ℝ} (hσ : 1 < σ) :
    deriv (logDeriv (dedekindZeta K)) (σ : ℂ) =
      ((∑' P : HeightOneSpectrum (𝓞 K),
        (Ideal.absNorm P.asIdeal : ℝ) ^ σ * Real.log (Ideal.absNorm P.asIdeal) ^ 2 /
          ((Ideal.absNorm P.asIdeal : ℝ) ^ σ - 1) ^ 2 : ℝ) : ℂ) := by
  rw [deriv_logDeriv_dedekindZeta_eq_tsum_primes (by simpa using hσ), Complex.ofReal_tsum]
  refine tsum_congr fun P ↦ ?_
  have h2 := TauCeti.two_le_absNorm_asIdeal_real P
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (by linarith),
    Complex.ofReal_log (by linarith), Complex.ofReal_natCast]

/-- Real prime-sum expansion of $(\frac{\zeta_K'}{\zeta_K})'(\sigma)$ for $\sigma > 1$. -/
theorem deriv_logDeriv_dedekindZeta_real_eq_tsum_primes {σ : ℝ} (hσ : 1 < σ) :
    (deriv (logDeriv (dedekindZeta K)) (σ : ℂ)).re =
      ∑' P : HeightOneSpectrum (𝓞 K),
        (Ideal.absNorm P.asIdeal : ℝ) ^ σ * Real.log (Ideal.absNorm P.asIdeal) ^ 2 /
          ((Ideal.absNorm P.asIdeal : ℝ) ^ σ - 1) ^ 2 := by
  rw [deriv_logDeriv_dedekindZeta_ofReal hσ, Complex.ofReal_re]

/-- For real $\sigma > 1$, $(\frac{\zeta_K'}{\zeta_K})'(\sigma)$ has zero imaginary part. -/
theorem deriv_logDeriv_dedekindZeta_real_im {σ : ℝ} (hσ : 1 < σ) :
    (deriv (logDeriv (dedekindZeta K)) (σ : ℂ)).im = 0 := by
  rw [deriv_logDeriv_dedekindZeta_ofReal hσ, Complex.ofReal_im]

/-- **Lemma 2.1**: $(\frac{\zeta_K'}{\zeta_K})'(\sigma) > 0$ for $\sigma > 1$. -/
theorem deriv_logDeriv_dedekindZeta_real_pos {σ : ℝ} (hσ : 1 < σ) :
    0 < (deriv (logDeriv (dedekindZeta K)) (σ : ℂ)).re := by
  rw [deriv_logDeriv_dedekindZeta_real_eq_tsum_primes hσ]
  obtain ⟨P₀⟩ := exists_heightOneSpectrum (K := K)
  refine (summable_absNorm_rpow_mul_log_sq_div_sq (K := K) hσ).tsum_pos
    (fun P ↦ by have := two_le_absNorm_rpow hσ P; positivity) P₀ ?_
  have h2p := two_le_absNorm_rpow hσ P₀
  exact div_pos (mul_pos (by linarith) (pow_pos
    (Real.log_pos (by linarith [TauCeti.two_le_absNorm_asIdeal_real P₀])) 2))
    (pow_pos (by linarith) 2)

/-- On $\mathrm{Re}\,s > 1$, $\frac{\zeta_K'}{\zeta_K}$ agrees for `dedekindZetaC` and
`dedekindZeta`. -/
theorem logDeriv_dedekindZetaC_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    logDeriv (dedekindZetaC K) s = logDeriv (dedekindZeta K) s := by
  have hev : dedekindZetaC K =ᶠ[𝓝 s] dedekindZeta K := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    rw [dedekindZetaC_eq_dedekindZetaCont (zero_lt_one.trans hz) (fun h ↦ by simp [h] at hz),
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz]
  rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]

/-- On $\mathrm{Re}\,s > 1$, $(\frac{\zeta_K'}{\zeta_K})'$ agrees for `dedekindZetaC` and
`dedekindZeta`. -/
theorem deriv_logDeriv_dedekindZetaC_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    deriv (logDeriv (dedekindZetaC K)) s = deriv (logDeriv (dedekindZeta K)) s :=
  Filter.EventuallyEq.deriv_eq (by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact logDeriv_dedekindZetaC_eq_of_one_lt_re hz)

end EulerAndLemma21

end Papers.arxiv_2610_16010
