module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Groh, "Spectral Properties of $
   C_{0}$-Semigroups of Positive Operators on C$^*$-Algebras", arXiv:2601.05025v2,
   https://arxiv.org/abs/2601.05025v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.CStarAlgebra.State.Space
public import «Papers».arxiv_2601_05025.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Compactness.Compact

/-!
# Section 2: Spectral Properties of Positive Operators on $C^*$-Algebras

This module formalizes Section 2 ("Positive Operators", `ams-sec2.tex:7-150`) of `arXiv:2601.05025`
by Ulrich Groh:

* Neumann series representation $\mathcal{R}(\lambda, T) = \sum_{k=0}^\infty \lambda^{-(k+1)} T^k$
  in operator norm for $|\lambda| > r(T)$ (`hasSum_resolvent_of_spectralRadius_toReal_lt`,
  `ams-sec2.tex:10-12`), together with positivity and monotonicity of the real resolvent
  $\mathcal{R}(\mu, T)$ for $\mu > r(T)$.
* **Lemma 2.1** (`lemma_2_1_resolvent_inequality`, `lemma_2_1_resolvent_inequality_norm_le_re`,
  Eq. (1), `ams-sec2.tex:16-41`): for any positive operator $T$ on a $C^*$-algebra $\mathfrak{A}$,
  $|\lambda| > r(T)$, $0 \le \phi \in \mathfrak{A}^*$, and $0 \le x \in \mathfrak{A}$,
  $|\phi(\mathcal{R}(\lambda, T) x)| \le \phi(\mathcal{R}(|\lambda|, T) x)$.
* **Theorem 2.2** (`theorem_2_2_spectralRadius_mem_spectrum`,
  `theorem_2_2_exists_state_dualAdjoint_eq`, `theorem_2_2`, `ams-sec2.tex:43-132`): on any
  nontrivial $C^*$-algebra $\mathfrak{A}$, (i) $r(T) \in \sigma(T)$, and (ii) if $\mathfrak{A}$ is
  unital, there exists a state $\phi \in \mathbf{S}(\mathfrak{A})$ ($0 \le \phi$, $\|\phi\| = 1$)
  with $T' \phi = r(T) \phi$; plus `not_theorem_2_2_subsingleton` witnessing necessity of
  `[Nontrivial A]`.
* **Corollary 2.3** (`corollary_2_3_pole_order_le`, `ams-sec2.tex:134-150`):
  if $r(T)$ is a pole of $\mathcal{R}(\cdot, T)$, its order is maximal among all poles in the
  peripheral spectrum $\{\alpha \in \sigma(T) \colon |\alpha| = r(T)\}$.
* Concrete non-vacuity witness (`swapOp` on the commutative $C^*$-algebra `Fin 2 → ℂ`) exhibiting
  distinct simple poles at $1 = r(T)$ and $-1 \in \mathrm{peripheralSpectrum}(T)$.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2601_05025

/-! ### Pole criterion and Neumann series of the resolvent (`ams-sec2.tex:9-13`) -/

section NeumannAndPoles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Sufficient local criterion for `IsPoleOfOrder R α k`: if $1 \le k$, $g$ is analytic at $\alpha$
with $g(\alpha) \neq 0$, and $R(z) = (z - \alpha)^{-k} g(z)$ on a punctured neighborhood of
$\alpha$, then $\alpha$ is a pole of $R$ of order $k$. -/
theorem IsPoleOfOrder.of_eventuallyEq_zpow_smul {R : ℂ → E →L[ℂ] E} {α : ℂ} {k : ℕ}
    (hk : 1 ≤ k) {g : ℂ → E →L[ℂ] E} (hg_an : AnalyticAt ℂ g α) (hg_ne : g α ≠ 0)
    (hev : ∀ᶠ z in 𝓝[≠] α, R z = (z - α) ^ (-k : ℤ) • g z) :
    IsPoleOfOrder R α k := by
  have hmero : MeromorphicAt R α := by
    refine ⟨k + 1, ?_⟩
    have hcongr : (fun z : ℂ ↦ (z - α) ^ (k + 1) • R z) =ᶠ[𝓝 α]
        fun z : ℂ ↦ (z - α) • g z := by
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with z hz
      by_cases hza : z = α
      · subst hza
        simp
      · have hsub : z - α ≠ 0 := sub_ne_zero.mpr hza
        rw [hz hza, smul_smul, ← zpow_natCast (z - α) (k + 1), ← zpow_add₀ hsub]
        have hexp : ((k + 1 : ℕ) : ℤ) + -(k : ℤ) = 1 := by omega
        rw [hexp, zpow_one]
    exact ((analyticAt_id.sub analyticAt_const).smul hg_an).congr hcongr.symm
  exact ⟨hk, hmero, (meromorphicOrderAt_eq_int_iff hmero).mpr ⟨g, hg_an, hg_ne, hev⟩⟩

variable [CompleteSpace E]

/-- Any $\lambda \in \mathbb{C}$ with $r(T) < |\lambda|$ lies in the resolvent set $\rho(T)$ and is
nonzero (`ams-sec2.tex:10`). -/
theorem mem_resolventSet_of_spectralRadius_toReal_lt {T : E →L[ℂ] E} {lam : ℂ}
    (hlam : (spectralRadius ℂ T).toReal < ‖lam‖) :
    lam ∈ resolventSet ℂ T ∧ lam ≠ 0 := by
  rw [spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg T)] at hlam
  have hpos : 0 < ‖lam‖ := (gelfandRadius_nonneg T).trans_lt hlam
  have hlt : spectralRadius ℂ T < (‖lam‖₊ : ℝ≥0∞) := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlam
  exact ⟨spectrum.mem_resolventSet_of_spectralRadius_lt hlt, norm_pos_iff.mp hpos⟩

/-- **Neumann series representation of the resolvent** (`ams-sec2.tex:10-12`): for any bounded
operator $T \in \mathcal{L}(E)$ on a complex Banach space $E$ and $\lambda \in \mathbb{C}$ with
$|\lambda| > r(T)$, the series $\sum_{k=0}^\infty \lambda^{-(k+1)} T^k$ converges in operator norm
to $\mathcal{R}(\lambda, T)$. -/
theorem hasSum_resolvent_of_spectralRadius_toReal_lt (T : E →L[ℂ] E) {lam : ℂ}
    (hlam : (spectralRadius ℂ T).toReal < ‖lam‖) :
    HasSum (fun k : ℕ ↦ (lam ^ (k + 1))⁻¹ • T ^ k) (resolvent T lam) := by
  have hlam_ne : lam ≠ 0 := (mem_resolventSet_of_spectralRadius_toReal_lt hlam).2
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hg_lt : gelfandRadius T < ‖lam‖ := by
    rwa [spectrum.spectralRadius_eq_gelfandRadius,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg T)] at hlam
  set r : ℝ := (gelfandRadius T + ‖lam‖) / 2
  have hr_gt : gelfandRadius T < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := (gelfandRadius_nonneg T).trans_lt hr_gt
  have hr_lt : r < ‖lam‖ := by dsimp only [r]; linarith
  obtain ⟨C, -, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hr_gt
  have hC_nn : 0 ≤ C := by
    have h0 := hpow 0
    rw [pow_zero, pow_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  set q : ℝ := r / ‖lam‖
  have hq_nn : 0 ≤ q := div_nonneg hr_pos.le hlam_pos.le
  have hq_lt : q < 1 := (div_lt_one hlam_pos).mpr hr_lt
  have hsummable : Summable (fun k : ℕ ↦ (lam ^ (k + 1))⁻¹ • T ^ k) := by
    refine .of_norm_bounded (g := fun k : ℕ ↦ (C / ‖lam‖) * q ^ k)
      ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left _) fun k ↦ ?_
    rw [norm_smul, norm_inv, norm_pow]
    calc (‖lam‖ ^ (k + 1))⁻¹ * ‖T ^ k‖
        ≤ (‖lam‖ ^ (k + 1))⁻¹ * (C * r ^ k) :=
          mul_le_mul_of_nonneg_left (hpow k) (by positivity)
      _ = (C / ‖lam‖) * q ^ k := by
          change _ = (C / ‖lam‖) * (((gelfandRadius T + ‖lam‖) / 2) / ‖lam‖) ^ k
          rw [div_pow, div_pow, pow_succ']
          field_simp [hlam_pos.ne']
          rw [mul_assoc C, ← mul_pow]
          ring
  set S := ∑' k : ℕ, (lam ^ (k + 1))⁻¹ • T ^ k
  have hhasSum : HasSum (fun k : ℕ ↦ (lam ^ (k + 1))⁻¹ • T ^ k) S := hsummable.hasSum
  let B : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) lam - T
  have htele_left (N : ℕ) :
      ∑ k ∈ Finset.range N, B * ((lam ^ (k + 1))⁻¹ • T ^ k) = 1 - (lam⁻¹ • T) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : B * ((lam ^ (N + 1))⁻¹ • T ^ N) =
          (lam⁻¹ • T) ^ N - (lam⁻¹ • T) ^ (N + 1) := by
        dsimp only [B]
        rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_smul_comm, one_mul,
          mul_smul_comm, ← pow_succ', smul_pow, smul_pow, inv_pow, inv_pow]
        congr 1
        have hscalar : lam * (lam ^ (N + 1))⁻¹ = (lam ^ N)⁻¹ := by
          rw [pow_succ', mul_inv, mul_inv_cancel_left₀ hlam_ne]
        rw [hscalar]
      rw [hterm]
      abel
  have htele_right (N : ℕ) :
      ∑ k ∈ Finset.range N, ((lam ^ (k + 1))⁻¹ • T ^ k) * B = 1 - (lam⁻¹ • T) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : ((lam ^ (N + 1))⁻¹ • T ^ N) * B =
          (lam⁻¹ • T) ^ N - (lam⁻¹ • T) ^ (N + 1) := by
        dsimp only [B]
        rw [Algebra.algebraMap_eq_smul_one, mul_sub, smul_mul_smul_comm, mul_one,
          smul_mul_assoc, ← pow_succ, smul_pow, smul_pow, inv_pow, inv_pow]
        congr 1
        have hscalar : (lam ^ (N + 1))⁻¹ * lam = (lam ^ N)⁻¹ := by
          rw [pow_succ, mul_inv, inv_mul_cancel_right₀ hlam_ne]
        rw [hscalar]
      rw [hterm]
      abel
  have hpow_zero : Tendsto (fun N : ℕ ↦ (lam⁻¹ • T) ^ N) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul C)
    rw [smul_pow, norm_smul, norm_pow, norm_inv]
    calc ‖lam‖⁻¹ ^ N * ‖T ^ N‖
        ≤ ‖lam‖⁻¹ ^ N * (C * r ^ N) := mul_le_mul_of_nonneg_left (hpow N) (by positivity)
      _ = C * q ^ N := by
          change _ = C * (((gelfandRadius T + ‖lam‖) / 2) / ‖lam‖) ^ N
          rw [div_pow, div_pow, inv_pow]
          field_simp [hlam_pos.ne']
          rw [mul_assoc C, ← mul_pow]
          ring
  have hlim1 : Tendsto (fun N : ℕ ↦ (1 : E →L[ℂ] E) - (lam⁻¹ • T) ^ N) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow_zero
  have hBS : B * S = 1 := by
    have ht1 := (hhasSum.mul_left B).tendsto_sum_nat
    have ht2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, B * ((lam ^ (k + 1))⁻¹ • T ^ k))
        atTop (𝓝 1) := by simpa only [htele_left] using hlim1
    exact tendsto_nhds_unique ht1 ht2
  have hSB : S * B = 1 := by
    have ht1 := (hhasSum.mul_right B).tendsto_sum_nat
    have ht2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((lam ^ (k + 1))⁻¹ • T ^ k) * B)
        atTop (𝓝 1) := by simpa only [htele_right] using hlim1
    exact tendsto_nhds_unique ht1 ht2
  let u : (E →L[ℂ] E)ˣ := ⟨B, S, hBS, hSB⟩
  have hres : resolvent T lam = S := by
    change Ring.inverse B = S
    change Ring.inverse (u : E →L[ℂ] E) = (↑u⁻¹ : E →L[ℂ] E)
    exact Ring.inverse_unit u
  rwa [hres]

/-- Near any spectral value $\alpha \in \sigma(T)$, the resolvent norm satisfies the lower bound
$1 \le \|\lambda - \alpha\| \cdot \|\mathcal{R}(\lambda, T)\|$ for all $\lambda \in \rho(T)$
(`ams-sec2.tex:63-66`). -/
theorem one_le_norm_sub_mul_norm_resolvent {T : E →L[ℂ] E} {α lam : ℂ}
    (hα : α ∈ spectrum ℂ T) (hlam : lam ∈ resolventSet ℂ T) :
    1 ≤ ‖lam - α‖ * ‖resolvent T lam‖ := by
  by_contra! hlt
  have hnorm : ‖(lam - α) • resolvent T lam‖ < 1 := by rwa [norm_smul]
  have hu_lam : IsUnit (algebraMap ℂ (E →L[ℂ] E) lam - T) := hlam
  have hmul : (algebraMap ℂ (E →L[ℂ] E) lam - T) * resolvent T lam = 1 :=
    Ring.mul_inverse_cancel _ hu_lam
  have hfac : algebraMap ℂ (E →L[ℂ] E) α - T =
      (algebraMap ℂ (E →L[ℂ] E) lam - T) * (1 - (lam - α) • resolvent T lam) := by
    rw [mul_sub, mul_one, mul_smul_comm, hmul, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  have hu_α : IsUnit (algebraMap ℂ (E →L[ℂ] E) α - T) := by
    rw [hfac]
    exact hu_lam.mul (isUnit_one_sub_of_norm_lt_one hnorm)
  exact hα hu_α

end NeumannAndPoles

/-! ### Lemma 2.1: Resolvent Inequality for Positive Operators (`ams-sec2.tex:16-41`) -/

section Lemma21

private lemma hasSum_clm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℕ → X →L[ℂ] X} {S : X →L[ℂ] X} (hf : HasSum f S) (x : X) :
    HasSum (fun n ↦ f n x) (S x) := by
  let ev : (X →L[ℂ] X) →L[ℂ] X :=
    LinearMap.mkContinuous
      { toFun T := T x
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      ‖x‖ fun T ↦ by simpa [mul_comm] using T.le_opNorm x
  exact ev.hasSum hf

/-- Positivity of $\mathcal{R}(\mu, T)$ for any real $\mu > r(T)$ when $E$ has a closed positive
cone. -/
theorem IsPositiveOperator.resolvent_ofReal_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [PartialOrder E]
    (hclosed : IsClosed {x : E | 0 ≤ x})
    (hadd : ∀ {x y : E}, 0 ≤ x → 0 ≤ y → 0 ≤ x + y)
    (hsmul : ∀ {c : ℝ} {x : E}, 0 ≤ c → 0 ≤ x → 0 ≤ c • x)
    {T : E →L[ℂ] E} (hT : IsPositiveOperator T) {μ : ℝ}
    (hμ : (spectralRadius ℂ T).toReal < μ) :
    IsPositiveOperator (resolvent T (μ : ℂ)) := by
  intro x hx
  have hμ_pos : 0 < μ := ENNReal.toReal_nonneg.trans_lt hμ
  have hnorm_μ : (spectralRadius ℂ T).toReal < ‖(μ : ℂ)‖ := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hμ_pos.le]
  have hsum := hasSum_clm_apply (hasSum_resolvent_of_spectralRadius_toReal_lt T hnorm_μ) x
  have hpartial (N : ℕ) : 0 ≤ ∑ k ∈ Finset.range N, (((μ : ℂ) ^ (k + 1))⁻¹ • T ^ k) x := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      refine hadd ih ?_
      have hscalar : (((μ : ℂ) ^ (N + 1))⁻¹ : ℂ) = (((μ ^ (N + 1))⁻¹ : ℝ) : ℂ) := by
        push_cast
        rfl
      change 0 ≤ (((μ : ℂ) ^ (N + 1))⁻¹ : ℂ) • (T ^ N) x
      rw [hscalar, Complex.coe_smul]
      exact hsmul (by positivity) ((hT.pow N) x hx)
  exact hclosed.mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall hpartial)

/-- Monotonicity of $\mu \mapsto \phi(\mathcal{R}(\mu, T) x)$ for $r(T) < \mu_1 \le \mu_2$,
$0 \le \phi \in E^*$, and $0 \le x \in E$. -/
theorem IsPositiveOperator.resolvent_ofReal_antitone_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [PartialOrder E]
    {T : E →L[ℂ] E} (hT : IsPositiveOperator T) {μ₁ μ₂ : ℝ}
    (hμ₁ : (spectralRadius ℂ T).toReal < μ₁) (hle : μ₁ ≤ μ₂)
    {φ : StrongDual ℂ E} (hφ : IsPositiveFunctional φ) {x : E} (hx : 0 ≤ x) :
    φ (resolvent T (μ₂ : ℂ) x) ≤ φ (resolvent T (μ₁ : ℂ) x) := by
  have hμ₁_pos : 0 < μ₁ := ENNReal.toReal_nonneg.trans_lt hμ₁
  have hn1 : (spectralRadius ℂ T).toReal < ‖(μ₁ : ℂ)‖ := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hμ₁_pos.le]
  have hn2 : (spectralRadius ℂ T).toReal < ‖(μ₂ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hμ₁_pos.le.trans hle)]
    exact hμ₁.trans_le hle
  have hs1 := φ.hasSum (hasSum_clm_apply (hasSum_resolvent_of_spectralRadius_toReal_lt T hn1) x)
  have hs2 := φ.hasSum (hasSum_clm_apply (hasSum_resolvent_of_spectralRadius_toReal_lt T hn2) x)
  have isClosed_le_C : IsClosed {p : ℂ × ℂ | p.1 ≤ p.2} := by
    have heq : {p : ℂ × ℂ | p.1 ≤ p.2} =
        {p : ℂ × ℂ | p.1.re ≤ p.2.re ∧ p.1.im = p.2.im} := by
      ext p
      exact Complex.le_def
    rw [heq]
    exact (isClosed_le (Complex.continuous_re.comp continuous_fst)
      (Complex.continuous_re.comp continuous_snd)).inter
      (isClosed_eq (Complex.continuous_im.comp continuous_fst)
        (Complex.continuous_im.comp continuous_snd))
  refine isClosed_le_C.mem_of_tendsto (hs2.tendsto_sum_nat.prodMk_nhds hs1.tendsto_sum_nat)
    (Eventually.of_forall fun N ↦ ?_)
  change ∑ k ∈ Finset.range N, φ ((((μ₂ : ℂ) ^ (k + 1))⁻¹ • T ^ k) x) ≤
    ∑ k ∈ Finset.range N, φ ((((μ₁ : ℂ) ^ (k + 1))⁻¹ • T ^ k) x)
  rw [Complex.le_def, Complex.re_sum, Complex.re_sum, Complex.im_sum, Complex.im_sum]
  refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, Finset.sum_congr rfl fun k _ ↦ ?_⟩
  · simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
    have hinv_le : (μ₂ ^ (k + 1))⁻¹ ≤ (μ₁ ^ (k + 1))⁻¹ :=
      inv_anti₀ (pow_pos hμ₁_pos (k + 1)) (pow_le_pow_left₀ hμ₁_pos.le hle (k + 1))
    have hcast1 : (((μ₁ : ℂ) ^ (k + 1))⁻¹ : ℂ) = (((μ₁ ^ (k + 1))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    have hcast2 : (((μ₂ : ℂ) ^ (k + 1))⁻¹ : ℂ) = (((μ₂ ^ (k + 1))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast1, hcast2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hre_nn : 0 ≤ (φ ((T ^ k) x)).re := hφ.re_nonneg ((hT.pow k) x hx)
    nlinarith
  · simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
    have hcast1 : (((μ₁ : ℂ) ^ (k + 1))⁻¹ : ℂ) = (((μ₁ ^ (k + 1))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    have hcast2 : (((μ₂ : ℂ) ^ (k + 1))⁻¹ : ℂ) = (((μ₂ ^ (k + 1))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast1, hcast2, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
      hφ.im_eq_zero ((hT.pow k) x hx), mul_zero, mul_zero]

/-- **Lemma 2.1 (Eq. (1), `ams-sec2.tex:16-25`)**: let $T$ be a positive operator on a (possibly
non-unital) $C^*$-algebra $\mathfrak{A}$, and let $\lambda \in \mathbb{C}$ satisfy
$|\lambda| > r(T)$. Then for all $0 \le \phi \in \mathfrak{A}^*$ and $0 \le x \in \mathfrak{A}$,
$|\phi(\mathcal{R}(\lambda, T) x)| \le \phi(\mathcal{R}(|\lambda|, T) x)$ in the complex order on
$\mathbb{C}$. -/
theorem lemma_2_1_resolvent_inequality
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {T : A →L[ℂ] A} (hT : IsPositiveOperator T) {lam : ℂ}
    (hlam : (spectralRadius ℂ T).toReal < ‖lam‖)
    {φ : StrongDual ℂ A} (hφ : IsPositiveFunctional φ) {x : A} (hx : 0 ≤ x) :
    (‖φ (resolvent T lam x)‖ : ℂ) ≤ φ (resolvent T (‖lam‖ : ℂ) x) := by
  have hlam_pos : 0 < ‖lam‖ := ENNReal.toReal_nonneg.trans_lt hlam
  have hnorm_abs : (spectralRadius ℂ T).toReal < ‖(‖lam‖ : ℂ)‖ := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  have hs_lam := φ.hasSum (hasSum_clm_apply (hasSum_resolvent_of_spectralRadius_toReal_lt T hlam) x)
  have hs_abs := φ.hasSum
    (hasSum_clm_apply (hasSum_resolvent_of_spectralRadius_toReal_lt T hnorm_abs) x)
  have hpos_abs : 0 ≤ φ (resolvent T (‖lam‖ : ℂ) x) := by
    have hR_pos := hT.resolvent_ofReal_of_lt isClosed_Ici (fun hx hy ↦ add_nonneg hx hy)
      (fun hc hx ↦ smul_nonneg hc hx) hlam
    exact hφ _ (hR_pos x hx)
  rw [Complex.le_def]
  refine ⟨?_, by simpa using (Complex.nonneg_iff.mp hpos_abs).2⟩
  simp only [Complex.ofReal_re]
  have ht1 : Tendsto (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, φ (((lam ^ (k + 1))⁻¹ • T ^ k) x)‖)
      atTop (𝓝 ‖φ (resolvent T lam x)‖) := hs_lam.tendsto_sum_nat.norm
  have ht2 : Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range N, φ ((((‖lam‖ : ℂ) ^ (k + 1))⁻¹ • T ^ k) x)).re)
      atTop (𝓝 (φ (resolvent T (‖lam‖ : ℂ) x)).re) :=
    (Complex.continuous_re.tendsto _).comp hs_abs.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun N ↦ ?_)
  calc ‖∑ k ∈ Finset.range N, φ (((lam ^ (k + 1))⁻¹ • T ^ k) x)‖
      ≤ ∑ k ∈ Finset.range N, ‖φ (((lam ^ (k + 1))⁻¹ • T ^ k) x)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range N, (φ ((((‖lam‖ : ℂ) ^ (k + 1))⁻¹ • T ^ k) x)).re := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hTk : 0 ≤ (T ^ k) x := (hT.pow k) x hx
        simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, norm_mul,
          norm_inv, norm_pow, hφ.norm_apply_eq_re hTk]
        have hcast : (((‖lam‖ : ℂ) ^ (k + 1))⁻¹ : ℂ) = (((‖lam‖ ^ (k + 1))⁻¹ : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hcast, Complex.re_ofReal_mul]
    _ = (∑ k ∈ Finset.range N, φ ((((‖lam‖ : ℂ) ^ (k + 1))⁻¹ • T ^ k) x)).re :=
        (Complex.re_sum _ _).symm

/-- Real-part / norm form of Lemma 2.1 (Eq. (1), `ams-sec2.tex:20-23`):
$\|\phi(\mathcal{R}(\lambda, T) x)\| \le \mathrm{Re}\,\phi(\mathcal{R}(|\lambda|, T) x) =
\|\phi(\mathcal{R}(|\lambda|, T) x)\|$. -/
theorem lemma_2_1_resolvent_inequality_norm_le_re
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {T : A →L[ℂ] A} (hT : IsPositiveOperator T) {lam : ℂ}
    (hlam : (spectralRadius ℂ T).toReal < ‖lam‖)
    {φ : StrongDual ℂ A} (hφ : IsPositiveFunctional φ) {x : A} (hx : 0 ≤ x) :
    ‖φ (resolvent T lam x)‖ ≤ (φ (resolvent T (‖lam‖ : ℂ) x)).re ∧
      ‖φ (resolvent T lam x)‖ ≤ ‖φ (resolvent T (‖lam‖ : ℂ) x)‖ := by
  have h := lemma_2_1_resolvent_inequality hT hlam hφ hx
  have hre : ‖φ (resolvent T lam x)‖ ≤ (φ (resolvent T (‖lam‖ : ℂ) x)).re := by
    simpa using (Complex.le_def.mp h).1
  exact ⟨hre, hre.trans (Complex.re_le_norm _)⟩

end Lemma21

/-! ### Theorem 2.2: Krein–Rutman Spectral Radius & Dual Eigenstate (`ams-sec2.tex:43-132`) -/

section Theorem22

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

private lemma nontrivial_clm_of_nontrivial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] : Nontrivial (E →L[ℂ] E) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨⟨ContinuousLinearMap.id ℂ E, 0, fun h ↦ hx (by simpa using DFunLike.congr_fun h x)⟩⟩

/-- **Theorem 2.2(i) (`ams-sec2.tex:46-48`)**: for any positive operator $T$ on a nontrivial
(possibly non-unital) $C^*$-algebra $\mathfrak{A}$, the spectral radius $r(T)$ belongs to the
spectrum $\sigma(T)$. -/
theorem theorem_2_2_spectralRadius_mem_spectrum
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    {T : A →L[ℂ] A} (hT : IsPositiveOperator T) :
    ((spectralRadius ℂ T).toReal : ℂ) ∈ spectrum ℂ T := by
  have : Nontrivial (A →L[ℂ] A) := nontrivial_clm_of_nontrivial A
  set r : ℝ := (spectralRadius ℂ T).toReal
  have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
  have hspec_ne : (spectrum ℂ T).Nonempty := spectrum.nonempty T
  obtain ⟨α, hα_spec, hα_nnnorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hspec_ne
  have hα_norm : ‖α‖ = r := by
    have hfin : spectralRadius ℂ T ≠ ⊤ := by
      rw [spectrum.spectralRadius_eq_gelfandRadius]
      exact ENNReal.ofReal_ne_top
    have h1 := congrArg ENNReal.toReal hα_nnnorm
    simpa [r] using h1
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · have hα0 : α = 0 := norm_eq_zero.mp (hα_norm.trans hr0.symm)
    simpa [← hr0, ← hα0] using hα_spec
  · by_contra hr_not_spec
    have hr_res : (r : ℂ) ∈ resolventSet ℂ T := Set.notMem_compl_iff.mp hr_not_spec
    let lam : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * α
    have hlam_norm (n : ℕ) : ‖lam n‖ = (1 + ((n : ℝ) + 1)⁻¹) * r := by
      dsimp only [lam]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hα_norm]
    have hlam_gt (n : ℕ) : r < ‖lam n‖ := by
      rw [hlam_norm n]
      have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      nlinarith
    have hlam_res (n : ℕ) : lam n ∈ resolventSet ℂ T :=
      (mem_resolventSet_of_spectralRadius_toReal_lt (hlam_gt n)).1
    have hlam_sub_norm (n : ℕ) : ‖lam n - α‖ = ((n : ℝ) + 1)⁻¹ * r := by
      have hsub : lam n - α = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * α := by
        dsimp only [lam]
        push_cast
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hα_norm]
    have hunb : ∀ C : ℝ, ∃ n : ℕ, C < ‖resolvent T (lam n)‖ := by
      intro C
      obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 * r)
      refine ⟨n, ?_⟩
      have h1 := one_le_norm_sub_mul_norm_resolvent hα_spec (hlam_res n)
      rw [hlam_sub_norm n] at h1
      have hpos_n : 0 < (n : ℝ) + 1 := by positivity
      have hn_le : ((n : ℝ) + 1) / r ≤ ‖resolvent T (lam n)‖ := by
        rw [div_le_iff₀ hr_pos]
        have hmul := mul_le_mul_of_nonneg_left h1 hpos_n.le
        rwa [mul_one, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos_n.ne', one_mul,
          mul_comm r] at hmul
      have hlt_div : C < ((n : ℝ) + 1) / r := by
        rw [lt_div_iff₀ hr_pos]
        have hc_le : C * r ≤ max C 0 * r :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hr_pos.le
        linarith
      exact hlt_div.trans_le hn_le
    obtain ⟨φ, x, hφ_pos, hφ_norm, hx_pos, hx_norm, hunb_pt⟩ :=
      cstarIsJordanOrderedSpace.exists_nonneg_unbounded_of_norm_unbounded
        (fun n ↦ resolvent T (lam n)) hunb
    have hpt_le_abs (n : ℕ) : ‖φ (resolvent T (lam n) x)‖ ≤ ‖resolvent T (‖lam n‖ : ℂ)‖ := by
      have hineq := (lemma_2_1_resolvent_inequality_norm_le_re hT (hlam_gt n) hφ_pos hx_pos).2
      refine hineq.trans ?_
      calc ‖φ (resolvent T (‖lam n‖ : ℂ) x)‖
          ≤ ‖φ‖ * ‖resolvent T (‖lam n‖ : ℂ) x‖ := φ.le_opNorm _
        _ ≤ 1 * (‖resolvent T (‖lam n‖ : ℂ)‖ * ‖x‖) :=
            mul_le_mul hφ_norm ((resolvent T (‖lam n‖ : ℂ)).le_opNorm x)
              (norm_nonneg _) zero_le_one
        _ ≤ ‖resolvent T (‖lam n‖ : ℂ)‖ * 1 := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
        _ = ‖resolvent T (‖lam n‖ : ℂ)‖ := mul_one _
    have hcont_res : ContinuousAt (resolvent T) (r : ℂ) := by
      have hcont_u : Continuous fun z : ℂ ↦ algebraMap ℂ (A →L[ℂ] A) z - T := by
        have heq : (fun z : ℂ ↦ algebraMap ℂ (A →L[ℂ] A) z - T) =
            fun z : ℂ ↦ z • (1 : A →L[ℂ] A) - T := by
          ext z x
          simp [Algebra.algebraMap_eq_smul_one]
        rw [heq]
        fun_prop
      have hinv : ContinuousAt Ring.inverse (algebraMap ℂ (A →L[ℂ] A) (r : ℂ) - T) := by
        rw [← IsUnit.unit_spec hr_res]
        exact NormedRing.inverse_continuousAt hr_res.unit
      exact ContinuousAt.comp (g := Ring.inverse)
        (f := fun z : ℂ ↦ algebraMap ℂ (A →L[ℂ] A) z - T) hinv hcont_u.continuousAt
    have htend_abs : Tendsto (fun n : ℕ ↦ (‖lam n‖ : ℂ)) atTop (𝓝 (r : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) * r) atTop (𝓝 r) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_nat_add_one).mul_const r
      exact (Complex.continuous_ofReal.tendsto r).comp
        (hreal.congr' (Eventually.of_forall fun n ↦ (hlam_norm n).symm))
    have htend_norm : Tendsto (fun n : ℕ ↦ ‖resolvent T (‖lam n‖ : ℂ)‖) atTop
        (𝓝 ‖resolvent T (r : ℂ)‖) := (hcont_res.tendsto.comp htend_abs).norm
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (htend_norm.eventually (gt_mem_nhds (lt_add_one ‖resolvent T (r : ℂ)‖)))
    set B_sup : ℝ :=
      max (‖resolvent T (r : ℂ)‖ + 1)
        (∑ k ∈ Finset.range M, ‖resolvent T (‖lam k‖ : ℂ)‖)
    obtain ⟨n, hn⟩ := hunb_pt B_sup
    have habs_le : ‖resolvent T (‖lam n‖ : ℂ)‖ ≤ B_sup := by
      rcases le_or_gt M n with hMn | hMn
      · exact (hM n hMn).le.trans (le_max_left _ _)
      · refine (Finset.single_le_sum (f := fun k ↦ ‖resolvent T (‖lam k‖ : ℂ)‖)
          (fun k _ ↦ norm_nonneg _) (Finset.mem_range.mpr hMn)).trans (le_max_right _ _)
    exact ((hpt_le_abs n).trans habs_le).not_gt hn

/-- **Theorem 2.2(ii) (`ams-sec2.tex:50-54`)**: if $T$ is a positive operator on a nontrivial
unital $C^*$-algebra $\mathfrak{A}$, then there exists a state $\phi_0 \in \mathfrak{A}^*$
(`IsPositiveFunctional φ₀`, `‖φ₀‖ = 1`, `StrongDual.toWeakDual φ₀ ∈ TauCeti.stateSpace A`) such
that $T' \phi_0 = r(T) \phi_0$. -/
theorem theorem_2_2_exists_state_dualAdjoint_eq
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    {T : A →L[ℂ] A} (hT : IsPositiveOperator T) :
    ∃ φ₀ : StrongDual ℂ A,
      IsPositiveFunctional φ₀ ∧ ‖φ₀‖ = 1 ∧ StrongDual.toWeakDual φ₀ ∈ TauCeti.stateSpace A ∧
        dualAdjoint T φ₀ = ((spectralRadius ℂ T).toReal : ℂ) • φ₀ := by
  set r : ℝ := (spectralRadius ℂ T).toReal
  have hr_spec : (r : ℂ) ∈ spectrum ℂ T := theorem_2_2_spectralRadius_mem_spectrum hT
  let lam : ℕ → ℝ := fun n ↦ r + ((n : ℝ) + 1)⁻¹
  have hlam_gt (n : ℕ) : r < lam n := lt_add_of_pos_right r (by positivity)
  have hlam_nn (n : ℕ) : 0 ≤ lam n := ENNReal.toReal_nonneg.trans (hlam_gt n).le
  have hlam_norm_gt (n : ℕ) : r < ‖(lam n : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hlam_nn n)]
    exact hlam_gt n
  have hlam_res (n : ℕ) : (lam n : ℂ) ∈ resolventSet ℂ T :=
    (mem_resolventSet_of_spectralRadius_toReal_lt (hlam_norm_gt n)).1
  have hunb : ∀ C : ℝ, ∃ n : ℕ, C < ‖resolvent T (lam n : ℂ)‖ := by
    intro C
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨n, ?_⟩
    have h1 := one_le_norm_sub_mul_norm_resolvent hr_spec (hlam_res n)
    have hsub : ‖(lam n : ℂ) - (r : ℂ)‖ = ((n : ℝ) + 1)⁻¹ := by
      dsimp only [lam]
      rw [← Complex.ofReal_sub, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hsub] at h1
    have hpos_n : 0 < (n : ℝ) + 1 := by positivity
    have hle : (n : ℝ) + 1 ≤ ‖resolvent T (lam n : ℂ)‖ := by
      have hmul := mul_le_mul_of_nonneg_left h1 hpos_n.le
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hpos_n.ne', one_mul] at hmul
    linarith
  obtain ⟨ψ, hψ_pos, -, hunb_dual⟩ :=
    cstarIsJordanOrderedSpace.exists_nonneg_dual_unbounded_of_norm_unbounded
      (fun n ↦ resolvent T (lam n : ℂ)) hunb
  let η : ℕ → StrongDual ℂ A := fun n ↦ dualAdjoint (resolvent T (lam n : ℂ)) ψ
  have hη_pos (n : ℕ) : IsPositiveFunctional (η n) :=
    (hT.resolvent_ofReal_of_lt isClosed_Ici (fun hx hy ↦ add_nonneg hx hy)
      (fun hc hx ↦ smul_nonneg hc hx) (hlam_gt n)).isPositiveFunctional_dualAdjoint hψ_pos
  have hη_mono : Monotone fun n : ℕ ↦ ‖η n‖ := by
    intro m n hmn
    have hlam_anti : lam n ≤ lam m := by
      dsimp only [lam]
      gcongr
    exact (hη_pos m).norm_le_of_le fun x hx ↦
      hT.resolvent_ofReal_antitone_apply (hlam_gt n) hlam_anti hψ_pos hx
  have hη_atTop : Tendsto (fun n : ℕ ↦ ‖η n‖) atTop atTop :=
    tendsto_atTop_atTop_of_monotone hη_mono fun b ↦
      let ⟨n, hn⟩ := hunb_dual b
      ⟨n, hn.le⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hη_atTop.eventually (eventually_gt_atTop (0 : ℝ)))
  let φ_seq : ℕ → StrongDual ℂ A := fun k ↦ ‖η (k + N₀)‖⁻¹ • η (k + N₀)
  have hφ_pos (k : ℕ) : IsPositiveFunctional (φ_seq k) :=
    (hη_pos (k + N₀)).real_smul (inv_nonneg.mpr (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).le)
  have hφ_norm (k : ℕ) : ‖φ_seq k‖ = 1 := by
    have hk_pos : 0 < ‖η (k + N₀)‖ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), inv_mul_cancel₀ hk_pos.ne']
  have hφ_state (k : ℕ) : StrongDual.toWeakDual (φ_seq k) ∈ TauCeti.stateSpace A :=
    TauCeti.mem_stateSpace_iff.mpr ⟨hφ_pos k, hφ_norm k⟩
  let 𝔘 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝔘_le : (𝔘 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let 𝔙 : Ultrafilter (WeakDual ℂ A) := 𝔘.map (fun k ↦ StrongDual.toWeakDual (φ_seq k))
  have hmem_state : TauCeti.stateSpace A ∈ 𝔙 :=
    Filter.mem_map.mpr (Filter.univ_mem' hφ_state)
  obtain ⟨w₀, hw₀_state, hw₀_lim⟩ :=
    (isCompact_iff_ultrafilter_le_nhds'.mp TauCeti.isCompact_stateSpace) 𝔙 hmem_state
  let φ₀ : StrongDual ℂ A := WeakDual.toStrongDual w₀
  have hw₀_eq : StrongDual.toWeakDual φ₀ = w₀ := rfl
  obtain ⟨hφ₀_pos, hφ₀_norm⟩ := TauCeti.mem_stateSpace_iff.mp hw₀_state
  refine ⟨φ₀, hφ₀_pos, hφ₀_norm, hw₀_state, ?_⟩
  ext x
  have htend_u : Tendsto (fun k : ℕ ↦ StrongDual.toWeakDual (φ_seq k)) (𝔘 : Filter ℕ) (𝓝 w₀) :=
    hw₀_lim
  let y : A := (r : ℂ) • x - T x
  have heval_u : Tendsto (fun k : ℕ ↦ φ_seq k y) (𝔘 : Filter ℕ) (𝓝 (φ₀ y)) :=
    ((WeakDual.eval_continuous y).tendsto w₀).comp htend_u
  have hident (k : ℕ) :
      φ_seq k y = ((r - lam (k + N₀) : ℝ) : ℂ) * φ_seq k x +
        (‖η (k + N₀)‖⁻¹ : ℝ) • ψ x := by
    have hres_inv : resolvent T (lam (k + N₀) : ℂ)
        (algebraMap ℂ (A →L[ℂ] A) (lam (k + N₀) : ℂ) x - T x) = x := by
      have hmul : resolvent T (lam (k + N₀) : ℂ) *
          (algebraMap ℂ (A →L[ℂ] A) (lam (k + N₀) : ℂ) - T) = 1 :=
        Ring.inverse_mul_cancel _ (hlam_res (k + N₀))
      simpa using DFunLike.congr_fun hmul x
    have hy_split : y = ((r - lam (k + N₀) : ℝ) : ℂ) • x +
        (algebraMap ℂ (A →L[ℂ] A) (lam (k + N₀) : ℂ) x - T x) := by
      dsimp only [y]
      rw [Algebra.algebraMap_eq_smul_one, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, Complex.ofReal_sub, sub_smul]
      abel
    change (‖η (k + N₀)‖⁻¹ : ℝ) • ψ (resolvent T (lam (k + N₀) : ℂ) y) = _
    rw [hy_split, map_add, map_smul, hres_inv, map_add, map_smul, smul_add]
    congr 1
    change (‖η (k + N₀)‖⁻¹ : ℝ) • (((r - lam (k + N₀) : ℝ) : ℂ) *
      (η (k + N₀) x)) = ((r - lam (k + N₀) : ℝ) : ℂ) * ((‖η (k + N₀)‖⁻¹ : ℝ) • η (k + N₀) x)
    rw [Complex.real_smul, Complex.real_smul]
    ring
  have htend_zero : Tendsto (fun k : ℕ ↦ φ_seq k y) atTop (𝓝 0) := by
    refine Tendsto.congr' (Eventually.of_forall fun k ↦ (hident k).symm) ?_
    have hreal : Tendsto (fun k : ℕ ↦ r - lam (k + N₀)) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ r - lam (k + N₀)) =
          fun k : ℕ ↦ -(((k + N₀ : ℕ) : ℝ) + 1)⁻¹ := by
        ext k
        dsimp only [lam]
        ring
      rw [heq]
      simpa only [Function.comp_def, neg_zero] using
        (tendsto_inv_nat_add_one.comp (tendsto_add_atTop_nat N₀)).neg
    have ht1 : Tendsto (fun k : ℕ ↦ ((r - lam (k + N₀) : ℝ) : ℂ) * φ_seq k x) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (g := fun k ↦ ‖r - lam (k + N₀)‖ * ‖x‖) (fun _ ↦ norm_nonneg _)
        (fun k ↦ by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left
            (((φ_seq k).le_opNorm x).trans_eq (by rw [hφ_norm k, one_mul])) (norm_nonneg _))
        (by simpa only [norm_zero, zero_mul] using hreal.norm.mul_const ‖x‖)
    have ht2 : Tendsto (fun k : ℕ ↦ (‖η (k + N₀)‖⁻¹ : ℝ) • ψ x) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ‖η (k + N₀)‖⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hη_atTop.comp (tendsto_add_atTop_nat N₀))
      simpa using hinv.smul_const (ψ x)
    simpa using ht1.add ht2
  have hφ₀_y : φ₀ y = 0 := tendsto_nhds_unique heval_u (htend_zero.mono_left h𝔘_le)
  dsimp only [y] at hφ₀_y
  rw [map_sub, map_smul, sub_eq_zero] at hφ₀_y
  exact hφ₀_y.symm

/-- **Theorem 2.2 (`ams-sec2.tex:43-56`)**: combined statement for a positive operator $T$ on a
nontrivial unital $C^*$-algebra $\mathfrak{A}$. -/
theorem theorem_2_2
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    {T : A →L[ℂ] A} (hT : IsPositiveOperator T) :
    ((spectralRadius ℂ T).toReal : ℂ) ∈ spectrum ℂ T ∧
      ∃ φ₀ : StrongDual ℂ A,
        IsPositiveFunctional φ₀ ∧ ‖φ₀‖ = 1 ∧
          dualAdjoint T φ₀ = ((spectralRadius ℂ T).toReal : ℂ) • φ₀ := by
  obtain ⟨φ₀, hpos, hnorm, -, heig⟩ := theorem_2_2_exists_state_dualAdjoint_eq hT
  exact ⟨theorem_2_2_spectralRadius_mem_spectrum hT, φ₀, hpos, hnorm, heig⟩

/-- Shared-carrier necessity witness on the zero $C^*$-algebra `Fin 0 → ℂ`: without
`[Nontrivial A]`, both conclusions of Theorem 2.2 fail (`spectrum ℂ T = ∅` and no $\phi \in A^*$
has $\|\phi\| = 1$). -/
theorem not_theorem_2_2_subsingleton :
    IsPositiveOperator (0 : (Fin 0 → ℂ) →L[ℂ] (Fin 0 → ℂ)) ∧
      ((spectralRadius ℂ (0 : (Fin 0 → ℂ) →L[ℂ] (Fin 0 → ℂ))).toReal : ℂ) ∉
        spectrum ℂ (0 : (Fin 0 → ℂ) →L[ℂ] (Fin 0 → ℂ)) ∧
      ¬ ∃ φ : StrongDual ℂ (Fin 0 → ℂ), ‖φ‖ = 1 := by
  refine ⟨fun _ _ ↦ le_rfl, ?_, ?_⟩
  · intro hmem
    exact hmem ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  · rintro ⟨φ, hφ⟩
    have h0 : φ = 0 := Subsingleton.elim φ 0
    rw [h0, norm_zero] at hφ
    exact zero_ne_one hφ

end Theorem22

/-! ### Corollary 2.3: Maximality of Pole Order at $r(T)$ (`ams-sec2.tex:134-150`) -/

section Corollary23

/-- **Corollary 2.3 (`ams-sec2.tex:134-137`)**: if $T$ is a positive operator on a (possibly
non-unital) $C^*$-algebra $\mathfrak{A}$ and $r(T)$ is a pole of the resolvent
$\mathcal{R}(\cdot, T)$ of order $k_r$, then any pole $\alpha$ in the peripheral spectrum
$\{\alpha \in \sigma(T) \colon |\alpha| = r(T)\}$ of order $k_\alpha$ satisfies
$k_\alpha \le k_r$. -/
theorem corollary_2_3_pole_order_le
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {T : A →L[ℂ] A} (hT : IsPositiveOperator T) {k_r k_α : ℕ} {α : ℂ}
    (hα : α ∈ peripheralSpectrum T)
    (hpole_r : IsPoleOfOrder (resolvent T) ((spectralRadius ℂ T).toReal : ℂ) k_r)
    (hpole_α : IsPoleOfOrder (resolvent T) α k_α) :
    k_α ≤ k_r := by
  set r : ℝ := (spectralRadius ℂ T).toReal
  have hα_norm : ‖α‖ = r := hα.2
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ r) with hr0 | hr_pos
  · have hα0 : α = 0 := norm_eq_zero.mp (hα_norm.trans hr0.symm)
    have hr_eq : (r : ℂ) = α := by rw [show r = 0 from hr0.symm, hα0, Complex.ofReal_zero]
    rw [hr_eq] at hpole_r
    have hord : (-k_α : ℤ) = (-k_r : ℤ) := WithTop.coe_inj.mp (hpole_α.2.2.symm.trans hpole_r.2.2)
    omega
  · set m : ℕ := k_r + 1
    have hkr_lt : k_r < m := Nat.lt_succ_self k_r
    have htend_r : Tendsto (fun z : ℂ ↦ (z - (r : ℂ)) ^ m • resolvent T z)
        (𝓝[≠] (r : ℂ)) (𝓝 0) :=
      hpole_r.tendsto_pow_smul_zero_of_gt hkr_lt
    let μ : ℕ → ℝ := fun n ↦ r + ((n : ℝ) + 1)⁻¹
    let z : ℕ → ℂ := fun n ↦ ((μ n / r : ℝ) : ℂ) * α
    have hμ_gt (n : ℕ) : r < μ n := lt_add_of_pos_right r (by positivity)
    have hμ_real_tend : Tendsto μ atTop (𝓝 r) := by
      simpa only [μ, Function.comp_def, add_zero] using
        (tendsto_const_nhds (x := r)).add tendsto_inv_nat_add_one
    have hμ_tend : Tendsto (fun n : ℕ ↦ (μ n : ℂ)) atTop (𝓝[≠] (r : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · exact (Complex.continuous_ofReal.tendsto r).comp hμ_real_tend
      · exact Complex.ofReal_inj.not.mpr (hμ_gt n).ne'
    have hz_tend : Tendsto z atTop (𝓝[≠] α) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have hquot : Tendsto (fun n : ℕ ↦ ((μ n / r : ℝ) : ℂ)) atTop (𝓝 1) := by
          have hreal : Tendsto (fun n : ℕ ↦ μ n / r) atTop (𝓝 (r / r)) :=
            hμ_real_tend.div_const r
          rw [div_self hr_pos.ne'] at hreal
          simpa only [Function.comp_def, Complex.ofReal_one] using
            (Complex.continuous_ofReal.tendsto 1).comp hreal
        simpa only [z, one_mul] using hquot.mul_const α
      · intro heq
        have hα_ne : α ≠ 0 := norm_pos_iff.mp (hα_norm.symm ▸ hr_pos)
        have h1 : ((μ n / r : ℝ) : ℂ) = 1 := mul_right_cancel₀ hα_ne (heq.trans (one_mul α).symm)
        have h2 : μ n / r = 1 := Complex.ofReal_inj.mp h1
        have h3 : μ n = r := (div_eq_one_iff_eq hr_pos.ne').mp h2
        exact (hμ_gt n).ne' h3
    have hz_norm (n : ℕ) : ‖z n‖ = μ n := by
      dsimp only [z]
      have hpos_q : 0 ≤ μ n / r := div_nonneg (hr_pos.trans (hμ_gt n)).le hr_pos.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos_q, hα_norm,
        div_mul_cancel₀ _ hr_pos.ne']
    have hz_sub_norm (n : ℕ) : ‖z n - α‖ = μ n - r := by
      have hsub : z n - α = (((μ n - r) / r : ℝ) : ℂ) * α := by
        dsimp only [z]
        rw [sub_div, div_self hr_pos.ne']
        push_cast
        ring
      have hpos_d : 0 ≤ (μ n - r) / r := div_nonneg (sub_nonneg.mpr (hμ_gt n).le) hr_pos.le
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos_d, hα_norm,
        div_mul_cancel₀ _ hr_pos.ne']
    have hnorm_le (n : ℕ) :
        ‖(z n - α) ^ m • resolvent T (z n)‖ ≤
          16 * ‖((μ n : ℂ) - (r : ℂ)) ^ m • resolvent T (μ n : ℂ)‖ := by
      refine cstarIsJordanOrderedSpace.opNorm_le_sixteen_mul_of_forall_nonneg
        CStarAlgebra.exists_sum_four_nonneg _
        (norm_nonneg _) fun φ x hφ hφ_norm hx hx_norm ↦ ?_
      have hgt_z : r < ‖z n‖ := (hz_norm n).symm ▸ hμ_gt n
      have hineq := (lemma_2_1_resolvent_inequality_norm_le_re hT hgt_z hφ hx).2
      rw [hz_norm n] at hineq
      calc ‖φ (((z n - α) ^ m • resolvent T (z n)) x)‖
          = ‖z n - α‖ ^ m * ‖φ (resolvent T (z n) x)‖ := by
            rw [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, norm_mul,
              norm_pow]
        _ ≤ (μ n - r) ^ m * ‖φ (resolvent T (μ n : ℂ) x)‖ := by
            rw [hz_sub_norm n]
            exact mul_le_mul_of_nonneg_left hineq (pow_nonneg (sub_nonneg.mpr (hμ_gt n).le) m)
        _ ≤ (μ n - r) ^ m * (‖φ‖ * (‖resolvent T (μ n : ℂ)‖ * ‖x‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr (hμ_gt n).le) m)
            exact (φ.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((resolvent T (μ n : ℂ)).le_opNorm x) (norm_nonneg φ))
        _ ≤ (μ n - r) ^ m * ‖resolvent T (μ n : ℂ)‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr (hμ_gt n).le) m)
            calc ‖φ‖ * (‖resolvent T (μ n : ℂ)‖ * ‖x‖)
                ≤ 1 * (‖resolvent T (μ n : ℂ)‖ * 1) :=
                  mul_le_mul hφ_norm
                    (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _))
                    (by positivity) zero_le_one
              _ = ‖resolvent T (μ n : ℂ)‖ := by ring
        _ = ‖((μ n : ℂ) - (r : ℂ)) ^ m • resolvent T (μ n : ℂ)‖ := by
            rw [norm_smul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr (hμ_gt n).le)]
    have hlim_r : Tendsto
        (fun n : ℕ ↦ 16 * ‖((μ n : ℂ) - (r : ℂ)) ^ m • resolvent T (μ n : ℂ)‖)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero, mul_zero] using
        (((htend_r.comp hμ_tend).norm).const_mul (16 : ℝ))
    have hlim_z : Tendsto (fun n : ℕ ↦ ‖(z n - α) ^ m • resolvent T (z n)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hlim_r
    have hlt := hpole_α.lt_of_tendsto_norm_pow_smul_zero hz_tend hlim_z
    omega

end Corollary23

/-! ### Concrete Non-Vacuity Witness on $\mathbb{C}^2$ (`Fin 2 → ℂ`) -/

section WitnessFinTwo

/-- The coordinate-swap positive operator $T(z_0, z_1) = (z_1, z_0)$ on the finite-dimensional
commutative unital $C^*$-algebra `Fin 2 → ℂ`. -/
def swapOp : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.mkContinuous
    { toFun x i := x (1 - i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun x ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro i
      exact norm_le_pi_norm x (1 - i)

@[simp]
theorem swapOp_apply (x : Fin 2 → ℂ) (i : Fin 2) : swapOp x i = x (1 - i) := by
  rfl

theorem isPositiveOperator_swapOp : IsPositiveOperator swapOp :=
  fun _ hx i ↦ hx (1 - i)

theorem swapOp_mul_self : swapOp * swapOp = 1 := by
  ext x i
  change x (1 - (1 - i)) = x i
  fin_cases i <;> rfl

theorem norm_swapOp_le_one : ‖swapOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem one_mem_spectrum_swapOp : (1 : ℂ) ∈ spectrum ℂ swapOp := by
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  have hzero : (algebraMap ℂ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) 1 - swapOp) (fun _ ↦ 1) = 0 := by
    ext i
    simp [Algebra.algebraMap_eq_smul_one]
  have hu_app : (u : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (fun _ ↦ 1) = 0 := by
    rw [hu_eq]
    exact hzero
  have hinv := DFunLike.congr_fun u.inv_val (fun _ ↦ 1)
  change (↑u⁻¹ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
    ((u : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (fun _ ↦ 1)) = (fun _ ↦ 1) at hinv
  rw [hu_app, map_zero] at hinv
  exact one_ne_zero (congrFun hinv.symm 0)

theorem neg_one_mem_spectrum_swapOp : (-1 : ℂ) ∈ spectrum ℂ swapOp := by
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  let w : Fin 2 → ℂ := ![1, -1]
  have hzero : (algebraMap ℂ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (-1) - swapOp) w = 0 := by
    ext i
    fin_cases i <;> simp [w, Algebra.algebraMap_eq_smul_one]
  have hu_app : (u : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) w = 0 := by
    rw [hu_eq]
    exact hzero
  have hinv := DFunLike.congr_fun u.inv_val w
  change (↑u⁻¹ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
    ((u : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) w) = w at hinv
  rw [hu_app, map_zero] at hinv
  have h0 := congrFun hinv.symm 0
  simp [w] at h0

theorem resolvent_swapOp_eq {z : ℂ} (hz1 : z ≠ 1) (hzn1 : z ≠ -1) :
    resolvent swapOp z = (z ^ 2 - 1)⁻¹ • (z • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) + swapOp) := by
  have hsq_ne : z ^ 2 - 1 ≠ 0 := by
    have hfac : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) (add_eq_zero_iff_eq_neg.not.mpr hzn1)
  let B : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    algebraMap ℂ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) z - swapOp
  let R : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    (z ^ 2 - 1)⁻¹ • (z • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) + swapOp)
  have hBR : B * R = 1 := by
    ext x i
    fin_cases i
    · change z * ((z ^ 2 - 1)⁻¹ * (z * x 0 + x 1)) - (z ^ 2 - 1)⁻¹ * (z * x 1 + x 0) = x 0
      field_simp [hsq_ne]
      ring
    · change z * ((z ^ 2 - 1)⁻¹ * (z * x 1 + x 0)) - (z ^ 2 - 1)⁻¹ * (z * x 0 + x 1) = x 1
      field_simp [hsq_ne]
      ring
  have hRB : R * B = 1 := by
    ext x i
    fin_cases i
    · change (z ^ 2 - 1)⁻¹ * (z * (z * x 0 - x 1) + (z * x 1 - x 0)) = x 0
      field_simp [hsq_ne]
      ring
    · change (z ^ 2 - 1)⁻¹ * (z * (z * x 1 - x 0) + (z * x 0 - x 1)) = x 1
      field_simp [hsq_ne]
      ring
  let u : ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))ˣ := ⟨B, R, hBR, hRB⟩
  change Ring.inverse B = R
  exact Ring.inverse_unit u

theorem spectralRadius_swapOp_toReal : (spectralRadius ℂ swapOp).toReal = 1 := by
  have hmem_iff {z : ℂ} (hz : z ∈ spectrum ℂ swapOp) : z = 1 ∨ z = -1 := by
    by_contra! hne
    rcases hne with ⟨hz1, hzn1⟩
    have hsq_ne : z ^ 2 - 1 ≠ 0 := by
      rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hz1) (add_eq_zero_iff_eq_neg.not.mpr hzn1)
    let B : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      algebraMap ℂ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) z - swapOp
    let R : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      (z ^ 2 - 1)⁻¹ • (z • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) + swapOp)
    have hBR : B * R = 1 := by
      ext x i
      fin_cases i
      · change z * ((z ^ 2 - 1)⁻¹ * (z * x 0 + x 1)) - (z ^ 2 - 1)⁻¹ * (z * x 1 + x 0) = x 0
        field_simp [hsq_ne]
        ring
      · change z * ((z ^ 2 - 1)⁻¹ * (z * x 1 + x 0)) - (z ^ 2 - 1)⁻¹ * (z * x 0 + x 1) = x 1
        field_simp [hsq_ne]
        ring
    have hRB : R * B = 1 := by
      ext x i
      fin_cases i
      · change (z ^ 2 - 1)⁻¹ * (z * (z * x 0 - x 1) + (z * x 1 - x 0)) = x 0
        field_simp [hsq_ne]
        ring
      · change (z ^ 2 - 1)⁻¹ * (z * (z * x 1 - x 0) + (z * x 0 - x 1)) = x 1
        field_simp [hsq_ne]
        ring
    exact hz ⟨⟨B, R, hBR, hRB⟩, rfl⟩
  have hle1 : spectralRadius ℂ swapOp ≤ 1 := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    rcases hmem_iff hz with rfl | rfl <;> simp
  have hge1 : (1 : ℝ≥0∞) ≤ spectralRadius ℂ swapOp := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (1 : ℂ) one_mem_spectrum_swapOp (by simp)
  rw [le_antisymm hle1 hge1, ENNReal.toReal_one]

/-- Concrete witness that `swapOp` on the commutative unital $C^*$-algebra `Fin 2 → ℂ` satisfies
all hypotheses of Section 2 (`Lemma 2.1`, `Theorem 2.2`, `Corollary 2.3`) with $r(T) = 1$,
distinct peripheral spectral value $-1 \in \mathrm{peripheralSpectrum}(T)$, and simple poles at both
$1$ and $-1$. -/
theorem section2_swapOp_nonvacuity_witness :
    IsPositiveOperator swapOp ∧
      (-1 : ℂ) ∈ peripheralSpectrum swapOp ∧
      IsPoleOfOrder (resolvent swapOp) ((spectralRadius ℂ swapOp).toReal : ℂ) 1 ∧
      IsPoleOfOrder (resolvent swapOp) (-1) 1 := by
  refine ⟨isPositiveOperator_swapOp, ?_, ?_, ?_⟩
  · rw [mem_peripheralSpectrum_iff, spectralRadius_swapOp_toReal]
    exact ⟨neg_one_mem_spectrum_swapOp, by simp⟩
  · rw [spectralRadius_swapOp_toReal, Complex.ofReal_one]
    let g : ℂ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      fun z ↦ (z + 1)⁻¹ • (z • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) + swapOp)
    have hg_an : AnalyticAt ℂ g 1 := by
      refine ((analyticAt_id.add analyticAt_const).inv (by norm_num)).smul ?_
      exact (analyticAt_id.smul analyticAt_const).add analyticAt_const
    have hg_ne : g 1 ≠ 0 := by
      intro h0
      have happ := congrFun (DFunLike.congr_fun h0 (fun _ ↦ 1)) 0
      change ((1 + 1 : ℂ)⁻¹ * (1 * 1 + 1) : ℂ) = 0 at happ
      norm_num at happ
    refine IsPoleOfOrder.of_eventuallyEq_zpow_smul le_rfl hg_an hg_ne ?_
    have hopen : {z : ℂ | z ≠ -1} ∈ 𝓝 (1 : ℂ) := isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hopen, self_mem_nhdsWithin]
      with z hzn1 hz1
    rw [resolvent_swapOp_eq hz1 hzn1]
    dsimp only [g]
    simp only [Nat.cast_one, zpow_neg_one, smul_smul, ← mul_inv]
    congr 2
    ring
  · let h : ℂ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      fun z ↦ (z - 1)⁻¹ • (z • (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) + swapOp)
    have hh_an : AnalyticAt ℂ h (-1) := by
      refine ((analyticAt_id.sub analyticAt_const).inv (by norm_num)).smul ?_
      exact (analyticAt_id.smul analyticAt_const).add analyticAt_const
    have hh_ne : h (-1) ≠ 0 := by
      intro h0
      have happ := congrFun (DFunLike.congr_fun h0 ![1, -1]) 0
      change ((-1 - 1 : ℂ)⁻¹ * (-1 * 1 + -1) : ℂ) = 0 at happ
      norm_num at happ
    refine IsPoleOfOrder.of_eventuallyEq_zpow_smul le_rfl hh_an hh_ne ?_
    have hopen : {z : ℂ | z ≠ 1} ∈ 𝓝 (-1 : ℂ) := isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hopen, self_mem_nhdsWithin]
      with z hz1 hzn1
    rw [resolvent_swapOp_eq hz1 hzn1]
    dsimp only [h]
    simp only [sub_neg_eq_add, Nat.cast_one, zpow_neg_one, smul_smul, ← mul_inv]
    congr 2
    ring

end WitnessFinTwo

end Papers.arxiv_2601_05025
