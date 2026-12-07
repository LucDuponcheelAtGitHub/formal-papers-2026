module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_23489.SingularOrbitK12

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Chart $K_3$ Singular Orbit Segments and Singular Heteroclinic Chain (Proposition 11)

Construction of the singular orbit segments $\Gamma_3^-(\delta)$ and $\Gamma_3^+$ in chart
$K_3$, entry section $\Sigma_3^{\rm in}$ and transition matching $\kappa_{23}(P_2^{\rm out}) =
P_3^{\rm in}$, and the complete matched singular heteroclinic orbit $\overline{\Gamma}$
connecting $Q_1^-$ to $Q_3^+$ (Proposition 11) from Zak Sattar, *Geometric desingularisation of
the sharp-to-smooth travelling wave transition* (`arXiv:2608.23489v2`, Sections 2.4–2.5).

## Main declarations

- **Chart $K_3$ singular subsystems and $\Gamma_3 = \Gamma_3^- \cup \Gamma_3^+$**:
  `Papers.arxiv_2608_23489.chartK3LimRZero`, `Papers.arxiv_2608_23489.chartK3LimEpsZero`,
  `Papers.arxiv_2608_23489.sectionK3In`, `Papers.arxiv_2608_23489.entryPointK3In`,
  `Papers.arxiv_2608_23489.transitionK23_exitPointK2Out`,
  `Papers.arxiv_2608_23489.singularOrbitK3Minus`,
  `Papers.arxiv_2608_23489.singularOrbitK3Minus_zero`,
  `Papers.arxiv_2608_23489.isIntegralCurve_singularOrbitK3Minus`,
  `Papers.arxiv_2608_23489.tendsto_singularOrbitK3Minus_atTop`,
  `Papers.arxiv_2608_23489.singularOrbitK3Plus`,
  `Papers.arxiv_2608_23489.isIntegralCurve_singularOrbitK3Plus`,
  `Papers.arxiv_2608_23489.tendsto_singularOrbitK3Plus_atBot`,
  `Papers.arxiv_2608_23489.tendsto_singularOrbitK3Plus_atTop`.
- **Proposition 11 (singular heteroclinic orbit)**:
  `Papers.arxiv_2608_23489.exists_singularHeteroclinicOrbit`.

## Source correspondence

- Section 2.4 (`\eqref{K_3 r_3=0}`, `\eqref{K_3 eps_3=0}`, lines 410–445): `chartK3LimRZero`,
  `chartK3LimEpsZero`, `sectionK3In`, `entryPointK3In`, `singularOrbitK3Minus`,
  `singularOrbitK3Plus`.
- Section 2.5 (Proposition 11, lines 449–456): `exists_singularHeteroclinicOrbit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_23489

open Filter Set
open scoped Topology

/-! ### Private Algebraic and Calculus Helpers -/

private lemma one_add_natCast_pos_k3 (n : ℕ) : (0 : ℝ) < 1 + (n : ℝ) := by positivity

private lemma rpow_inv_nat_pow_k3 {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hnr, Real.rpow_one]

private lemma rpow_neg_inv_nat_pow_k3 {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ (-1 / (n : ℝ))) ^ n = x⁻¹ := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, neg_div, neg_mul, one_div_mul_cancel hnr,
    Real.rpow_neg hx.le, Real.rpow_one]

private lemma hasDerivAt_rpow_of_pos_k3 {g : ℝ → ℝ} {g' p ξ : ℝ} (hg : 0 < g ξ)
    (hderiv : HasDerivAt g g' ξ) :
    HasDerivAt (fun t ↦ g t ^ p) (p * g ξ ^ (p - 1) * g') ξ := by
  convert hderiv.rpow_const (Or.inl hg.ne') using 1; ring

private lemma tendsto_rpow_neg_atTop_k3 {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ (-p)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_atTop hp).inv_tendsto_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [Real.rpow_neg hx.le]

/-! ### 1. Chart $K_3$ Singular Subsystems and Entry Matching -/

/-- First singular-limit subsystem of `chartK3Field n` on $\{r_3 = 0\}$. -/
noncomputable def chartK3LimRZero (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 / (n : ℝ)) * (p.1 ^ n - √(1 + (n : ℝ))),
    -((1 + (n : ℝ)) / (n : ℝ)) * p.2 * (minWaveSpeed n - p.1 ^ n))

/-- Definitional unfolding of `chartK3LimRZero`. -/
theorem chartK3LimRZero_def (n : ℕ) (p : ℝ × ℝ) :
    chartK3LimRZero n p = ((p.1 / (n : ℝ)) * (p.1 ^ n - √(1 + (n : ℝ))),
      -((1 + (n : ℝ)) / (n : ℝ)) * p.2 * (minWaveSpeed n - p.1 ^ n)) := rfl

@[simp, grind =] theorem chartK3LimRZero_apply (n : ℕ) (p : ℝ × ℝ) :
    chartK3LimRZero n p = ((p.1 / (n : ℝ)) * (p.1 ^ n - √(1 + (n : ℝ))),
      -((1 + (n : ℝ)) / (n : ℝ)) * p.2 * (minWaveSpeed n - p.1 ^ n)) := rfl

/-- Projection of `chartK3Field n` onto $\{r_3 = 0\}$ for $n \ge 1$. -/
theorem chartK3Field_r_zero {n : ℕ} (hn : 1 ≤ n) (u₃ ε₃ : ℝ) :
    chartK3Field n (u₃, 0, ε₃) =
      ((chartK3LimRZero n (u₃, ε₃)).1, 0, (chartK3LimRZero n (u₃, ε₃)).2) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  have h01n : (0 : ℝ) ^ (1 + n) = 0 := zero_pow (by omega)
  have h1n := one_add_mul_minWaveSpeed n
  ext
  · simp only [chartK3Field_def, chartK3AuxF_def, chartK3LimRZero_def, h0n, h01n]
    have hcalc : u₃ * (0 - minWaveSpeed n - 1 / (n : ℝ) *
        (minWaveSpeed n - 0 + minWaveSpeed n * 0 * ε₃ - 0 * ε₃ - u₃ ^ n * (1 - 0 * u₃ ^ n))) -
        u₃ / (n : ℝ) * (u₃ ^ n - √(1 + (n : ℝ))) =
        (u₃ / (n : ℝ)) * (√(1 + (n : ℝ)) - (1 + (n : ℝ)) * minWaveSpeed n) := by
      field_simp [hnr]; ring
    apply sub_eq_zero.mp
    linear_combination hcalc - (u₃ / (n : ℝ)) * h1n
  · simp only [chartK3Field_def]; ring
  · simp only [chartK3Field_def, chartK3AuxF_def, chartK3LimRZero_def, h0n, h01n]; ring

/-- Second singular-limit subsystem of `chartK3Field n` on $\{\varepsilon_3 = 0\}$. -/
noncomputable def chartK3LimEpsZero (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 / (n : ℝ)) *
      ((1 + (n : ℝ)) * p.2 ^ n - √(1 + (n : ℝ)) + p.1 ^ n * (1 - p.2 ^ n * p.1 ^ n)),
    (p.2 / (n : ℝ)) * (minWaveSpeed n - p.2 ^ n - p.1 ^ n * (1 - p.2 ^ n * p.1 ^ n)))

/-- Definitional unfolding of `chartK3LimEpsZero`. -/
theorem chartK3LimEpsZero_def (n : ℕ) (p : ℝ × ℝ) :
    chartK3LimEpsZero n p =
      ((p.1 / (n : ℝ)) *
          ((1 + (n : ℝ)) * p.2 ^ n - √(1 + (n : ℝ)) + p.1 ^ n * (1 - p.2 ^ n * p.1 ^ n)),
        (p.2 / (n : ℝ)) * (minWaveSpeed n - p.2 ^ n - p.1 ^ n * (1 - p.2 ^ n * p.1 ^ n))) := rfl

@[simp, grind =] theorem chartK3LimEpsZero_apply (n : ℕ) (p : ℝ × ℝ) :
    chartK3LimEpsZero n p =
      ((p.1 / (n : ℝ)) *
          ((1 + (n : ℝ)) * p.2 ^ n - √(1 + (n : ℝ)) + p.1 ^ n * (1 - p.2 ^ n * p.1 ^ n)),
        (p.2 / (n : ℝ)) * (minWaveSpeed n - p.2 ^ n - p.1 ^ n * (1 - p.2 ^ n * p.1 ^ n))) := rfl

/-- Projection of `chartK3Field n` onto $\{\varepsilon_3 = 0\}$ for $n \ge 1$. -/
theorem chartK3Field_eps_zero {n : ℕ} (hn : 1 ≤ n) (u₃ r₃ : ℝ) :
    chartK3Field n (u₃, r₃, 0) =
      ((chartK3LimEpsZero n (u₃, r₃)).1, (chartK3LimEpsZero n (u₃, r₃)).2, 0) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1n := one_add_mul_minWaveSpeed n
  ext
  · simp only [chartK3Field_def, chartK3AuxF_def, chartK3LimEpsZero_def]
    have hcalc : u₃ * (r₃ ^ n - minWaveSpeed n - 1 / (n : ℝ) *
        (minWaveSpeed n - r₃ ^ n + minWaveSpeed n * r₃ * 0 -
          r₃ ^ (1 + n) * 0 - u₃ ^ n * (1 - r₃ ^ n * u₃ ^ n))) -
        u₃ / (n : ℝ) *
          ((1 + (n : ℝ)) * r₃ ^ n - √(1 + (n : ℝ)) + u₃ ^ n * (1 - r₃ ^ n * u₃ ^ n)) =
        (u₃ / (n : ℝ)) * (√(1 + (n : ℝ)) - (1 + (n : ℝ)) * minWaveSpeed n) := by
      field_simp [hnr]; ring
    apply sub_eq_zero.mp
    linear_combination hcalc - (u₃ / (n : ℝ)) * h1n
  · simp only [chartK3Field_def, chartK3AuxF_def, chartK3LimEpsZero_def]; ring
  · simp only [chartK3Field_def]; ring

/-- Entry section $\Sigma_3^{\rm in} = \{(u_3, r_3, \delta^{(1+n)/n}) \mid u_3 \in [0, u_0],\,
r_3 \in [0, r_0]\}$ in chart $K_3$. -/
def sectionK3In (u₀ r₀ δ : ℝ) (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 u₀ ∧ p.2.1 ∈ Icc 0 r₀ ∧ p.2.2 = δ ^ ((1 + (n : ℝ)) / (n : ℝ))}

/-- Definitional unfolding of `sectionK3In`. -/
theorem sectionK3In_def (u₀ r₀ δ : ℝ) (n : ℕ) :
    sectionK3In u₀ r₀ δ n =
      {p | p.1 ∈ Icc 0 u₀ ∧ p.2.1 ∈ Icc 0 r₀ ∧ p.2.2 = δ ^ ((1 + (n : ℝ)) / (n : ℝ))} := rfl

@[simp, grind =] theorem mem_sectionK3In_iff {u₀ r₀ δ : ℝ} {n : ℕ} {p : ℝ × ℝ × ℝ} :
    p ∈ sectionK3In u₀ r₀ δ n ↔
      p.1 ∈ Icc 0 u₀ ∧ p.2.1 ∈ Icc 0 r₀ ∧ p.2.2 = δ ^ ((1 + (n : ℝ)) / (n : ℝ)) := Iff.rfl

/-- Entry point $P_3^{\rm in} = (\delta^{1/n} u_2^{\rm out}(\delta), 0, \delta^{(1+n)/n})$
on $\Sigma_3^{\rm in} = \kappa_{23}(\Sigma_2^{\rm out})$. -/
noncomputable def entryPointK3In (n : ℕ) (δ : ℝ) : ℝ × ℝ × ℝ :=
  (δ ^ (1 / (n : ℝ)) * exitU2Out n δ, 0, δ ^ ((1 + (n : ℝ)) / (n : ℝ)))

/-- Definitional unfolding of `entryPointK3In`. -/
theorem entryPointK3In_def (n : ℕ) (δ : ℝ) :
    entryPointK3In n δ =
      (δ ^ (1 / (n : ℝ)) * exitU2Out n δ, 0, δ ^ ((1 + (n : ℝ)) / (n : ℝ))) := rfl

@[simp, grind =] theorem entryPointK3In_apply (n : ℕ) (δ : ℝ) :
    entryPointK3In n δ =
      (δ ^ (1 / (n : ℝ)) * exitU2Out n δ, 0, δ ^ ((1 + (n : ℝ)) / (n : ℝ))) := rfl

/-- Transition compatibility $\kappa_{23}(P_2^{\rm out}) = P_3^{\rm in}$ for $n \ge 1$,
$\delta > 0$. -/
theorem transitionK23_exitPointK2Out {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    transitionK23 n (exitPointK2Out n δ) = entryPointK3In n δ := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_ne : δ ^ (1 / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  have hp_ne : δ ^ ((1 + (n : ℝ)) / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  have hbase : (1 / δ) ^ (1 / (n : ℝ)) = 1 / δ ^ (1 / (n : ℝ)) := by
    rw [one_div, Real.inv_rpow hδ.le, inv_eq_one_div]
  have hpow : ((1 / δ) ^ (1 / (n : ℝ))) ^ (1 + n) = 1 / δ ^ ((1 + (n : ℝ)) / (n : ℝ)) := by
    rw [hbase, one_div_pow, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
      ← Real.rpow_mul hδ.le, one_div_mul_eq_div]
  ext
  · simp only [transitionK23_def, exitPointK2Out_def, entryPointK3In_def, hbase]
    field_simp [hr_ne]
  · simp only [transitionK23_def, exitPointK2Out_def, entryPointK3In_def]; ring
  · simp only [transitionK23_def, exitPointK2Out_def, entryPointK3In_def, hpow]
    field_simp [hp_ne]

/-! ### 2. Singular Orbit Segments $\Gamma_3^-(\delta)$ and $\Gamma_3^+$ in Chart $K_3$ -/

/-- First singular orbit segment $\Gamma_3^-(\delta; \xi)$ in chart $K_3$ starting at
$P_3^{\rm in}$ ($\xi = 0$) and converging to $P_3 = (0, 0, 0)$ as $\xi \to +\infty$. -/
noncomputable def singularOrbitK3Minus (n : ℕ) (δ ξ : ℝ) : ℝ × ℝ × ℝ :=
  let u₀ := δ ^ (1 / (n : ℝ)) * exitU2Out n δ
  let amp := u₀ ^ (-(n : ℝ)) - minWaveSpeed n
  let u₃ := (minWaveSpeed n + amp * Real.exp (√(1 + (n : ℝ)) * ξ)) ^ (-1 / (n : ℝ))
  (u₃, 0, (u₃ / pertAlpha n) * (1 - minWaveSpeed n * u₃ ^ n))

/-- Definitional unfolding of `singularOrbitK3Minus`. -/
theorem singularOrbitK3Minus_def (n : ℕ) (δ ξ : ℝ) :
    singularOrbitK3Minus n δ ξ =
      let u₀ := δ ^ (1 / (n : ℝ)) * exitU2Out n δ
      let amp := u₀ ^ (-(n : ℝ)) - minWaveSpeed n
      let u₃ := (minWaveSpeed n + amp * Real.exp (√(1 + (n : ℝ)) * ξ)) ^ (-1 / (n : ℝ))
      (u₃, 0, (u₃ / pertAlpha n) * (1 - minWaveSpeed n * u₃ ^ n)) := rfl

private lemma entryU3_pos {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    0 < δ ^ (1 / (n : ℝ)) * exitU2Out n δ :=
  mul_pos (Real.rpow_pos_of_pos hδ _) (exitU2Out_pos hn hδ hδ_le)

private lemma entryU3_pow_lt_sqrt {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    (δ ^ (1 / (n : ℝ)) * exitU2Out n δ) ^ n < √(1 + (n : ℝ)) := by
  have hc_pos : 0 < minWaveSpeed n := minWaveSpeed_pos n
  have hα : 0 < pertAlpha n := pertAlpha_pos hn
  have hsmall := smallExitThreshold_bound hn hδ hδ_le
  have hu_mem := (exitU2Out_spec hn hδ hδ_le).1
  have hu₀_pow : (δ ^ (1 / (n : ℝ)) * exitU2Out n δ) ^ n = δ * exitU2Out n δ ^ n := by
    rw [mul_pow, rpow_inv_nat_pow_k3 hδ.le hn]
  have h1 : minWaveSpeed n * (δ * exitU2Out n δ ^ n) < 1 := by
    have hpow_le : exitU2Out n δ ^ n ≤ (2 * pertAlpha n * δ) ^ n :=
      pow_le_pow_left₀ hu_mem.1.le hu_mem.2 n
    have hstrict : 2 ^ n * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) <
        (n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) := by
      have hpos : 0 < 2 ^ n * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) := by positivity
      have hlt_fac : (1 : ℝ) < (n : ℝ) * 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc
        2 ^ n * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n)
            = 1 * (2 ^ n * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n)) := (one_mul _).symm
        _ < ((n : ℝ) * 2) * (2 ^ n * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n)) :=
              mul_lt_mul_of_pos_right hlt_fac hpos
        _ = (n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) := by
              rw [pow_succ]; ring
    calc
      minWaveSpeed n * (δ * exitU2Out n δ ^ n)
          ≤ minWaveSpeed n * (δ * (2 * pertAlpha n * δ) ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hδ.le) hc_pos.le
      _ = 2 ^ n * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) := by
            rw [pow_add, pow_one]; ring
      _ < (n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) := hstrict
      _ ≤ 1 := hsmall
  rw [← hu₀_pow, minWaveSpeed_def, one_div_mul_eq_div,
    div_lt_one (Real.sqrt_pos.mpr (one_add_natCast_pos_k3 n))] at h1
  exact h1

private lemma entryU3_amp_pos {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    0 < (δ ^ (1 / (n : ℝ)) * exitU2Out n δ) ^ (-(n : ℝ)) - minWaveSpeed n := by
  have hu₀_pos := entryU3_pos hn hδ hδ_le
  have hlt := entryU3_pow_lt_sqrt hn hδ hδ_le
  have hrpow_inv : (δ ^ (1 / (n : ℝ)) * exitU2Out n δ) ^ (-(n : ℝ)) =
      1 / (δ ^ (1 / (n : ℝ)) * exitU2Out n δ) ^ n := by
    rw [Real.rpow_neg hu₀_pos.le, Real.rpow_natCast, ← one_div]
  rw [hrpow_inv, sub_pos, minWaveSpeed_def]
  exact div_lt_div_of_pos_left zero_lt_one (pow_pos hu₀_pos n) hlt

/-- Initial-value matching $\Gamma_3^-(\delta; 0) = P_3^{\rm in}$ for $n \ge 1$ and
$0 < \delta \le \delta_0(n)$. -/
theorem singularOrbitK3Minus_zero {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    singularOrbitK3Minus n δ 0 = entryPointK3In n δ := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα_ne : (pertAlpha n) ≠ 0 := (pertAlpha_pos hn).ne'
  have hu_pos : 0 < exitU2Out n δ := exitU2Out_pos hn hδ hδ_le
  have hu₀_pos := entryU3_pos hn hδ hδ_le
  have hu_eq : 1 / δ = minWaveSpeed n * exitU2Out n δ ^ n + pertAlpha n / exitU2Out n δ :=
    (exitU2Out_spec hn hδ hδ_le).2
  let u₀ : ℝ := δ ^ (1 / (n : ℝ)) * exitU2Out n δ
  have hu₃_zero : (minWaveSpeed n + (u₀ ^ (-(n : ℝ)) - minWaveSpeed n) *
      Real.exp (√(1 + (n : ℝ)) * 0)) ^ (-1 / (n : ℝ)) = u₀ := by
    simp only [mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
    rw [← Real.rpow_mul hu₀_pos.le]
    have hexp1 : -(n : ℝ) * (-1 / (n : ℝ)) = 1 := by field_simp [hnr]
    rw [hexp1, Real.rpow_one]
  have hu₀_pow : u₀ ^ n = δ * exitU2Out n δ ^ n := by
    dsimp only [u₀]; rw [mul_pow, rpow_inv_nat_pow_k3 hδ.le hn]
  have hrel : 1 - minWaveSpeed n * u₀ ^ n = pertAlpha n * δ / exitU2Out n δ := by
    rw [hu₀_pow]
    have h1 : pertAlpha n / exitU2Out n δ = 1 / δ - minWaveSpeed n * exitU2Out n δ ^ n := by
      linarith
    have h2 : pertAlpha n * δ / exitU2Out n δ = δ * (pertAlpha n / exitU2Out n δ) := by ring
    rw [h2, h1]; field_simp [hδ.ne']
  have hε₃ : (u₀ / pertAlpha n) * (1 - minWaveSpeed n * u₀ ^ n) =
      δ ^ ((1 + (n : ℝ)) / (n : ℝ)) := by
    rw [hrel]
    have hcancel : (u₀ / pertAlpha n) * (pertAlpha n * δ / exitU2Out n δ) =
        δ ^ (1 / (n : ℝ)) * δ := by
      dsimp only [u₀]; field_simp [hα_ne, hu_pos.ne']
    rw [hcancel, ← Real.rpow_add_one hδ.ne', add_comm (1 / (n : ℝ)) 1]
    congr 1; field_simp [hnr]; ring
  simp only [singularOrbitK3Minus_def, entryPointK3In_def]
  dsimp only [u₀] at hu₃_zero hε₃ ⊢
  rw [hu₃_zero, hε₃]

/-- For $n \ge 1$ and $0 < \delta \le \delta_0(n)$, `singularOrbitK3Minus n δ` is a global integral
curve of `chartK3Field n`. -/
theorem isIntegralCurve_singularOrbitK3Minus {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    IsIntegralCurve (singularOrbitK3Minus n δ) (fun _ ↦ chartK3Field n) := by
  intro ξ
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα_ne : (pertAlpha n) ≠ 0 := (pertAlpha_pos hn).ne'
  have hamp_pos := entryU3_amp_pos hn hδ hδ_le
  have hc_pos : 0 < minWaveSpeed n := minWaveSpeed_pos n
  let u₀ : ℝ := δ ^ (1 / (n : ℝ)) * exitU2Out n δ
  let amp : ℝ := u₀ ^ (-(n : ℝ)) - minWaveSpeed n
  let B : ℝ → ℝ := fun t ↦ minWaveSpeed n + amp * Real.exp (√(1 + (n : ℝ)) * t)
  have hB_pos : ∀ t : ℝ, 0 < B t := fun t ↦ by dsimp only [B]; positivity
  let u₃ : ℝ → ℝ := fun t ↦ B t ^ (-1 / (n : ℝ))
  have hu₃_pow : ∀ t : ℝ, u₃ t ^ n = (B t)⁻¹ := fun t ↦
    rpow_neg_inv_nat_pow_k3 (hB_pos t) hn
  have hB_deriv : HasDerivAt B (amp * (√(1 + (n : ℝ)) * Real.exp (√(1 + (n : ℝ)) * ξ))) ξ := by
    have hlin : HasDerivAt (fun t ↦ √(1 + (n : ℝ)) * t) (√(1 + (n : ℝ))) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (√(1 + (n : ℝ)))
    simpa [B, mul_comm] using (hlin.exp.const_mul amp).const_add (minWaveSpeed n)
  have hu₃_deriv : HasDerivAt u₃ ((u₃ ξ / (n : ℝ)) * (u₃ ξ ^ n - √(1 + (n : ℝ)))) ξ := by
    refine (hasDerivAt_rpow_of_pos_k3 (hB_pos ξ) hB_deriv).congr_deriv ?_
    have hB_split : B ξ ^ (-1 / (n : ℝ) - 1) = u₃ ξ * (B ξ)⁻¹ := by
      dsimp only [u₃]; rw [Real.rpow_sub (hB_pos ξ), Real.rpow_one, div_eq_mul_inv]
    have hamp_eq : amp * Real.exp (√(1 + (n : ℝ)) * ξ) = B ξ - minWaveSpeed n := by
      dsimp only [B]; ring
    rw [hB_split, hu₃_pow ξ]
    have hB_ne : B ξ ≠ 0 := (hB_pos ξ).ne'
    have hsc : √(1 + (n : ℝ)) * minWaveSpeed n = 1 := sqrt_mul_minWaveSpeed n
    calc
      -1 / (n : ℝ) * (u₃ ξ * (B ξ)⁻¹) * (amp * (√(1 + (n : ℝ)) * Real.exp (√(1 + (n : ℝ)) * ξ)))
          = -(√(1 + (n : ℝ)) / (n : ℝ)) * u₃ ξ * (B ξ)⁻¹ *
              (amp * Real.exp (√(1 + (n : ℝ)) * ξ)) := by ring
      _ = -(√(1 + (n : ℝ)) / (n : ℝ)) * u₃ ξ * (B ξ)⁻¹ * (B ξ - minWaveSpeed n) := by
            rw [hamp_eq]
      _ = (u₃ ξ / (n : ℝ)) * ((√(1 + (n : ℝ)) * minWaveSpeed n) * (B ξ)⁻¹ -
            √(1 + (n : ℝ)) * ((B ξ)⁻¹ * B ξ)) := by ring
      _ = (u₃ ξ / (n : ℝ)) * ((B ξ)⁻¹ - √(1 + (n : ℝ))) := by
            rw [hsc, inv_mul_cancel₀ hB_ne]; ring
  have hε₃_deriv : HasDerivAt (fun t ↦ (u₃ t / pertAlpha n) * (1 - minWaveSpeed n * u₃ t ^ n))
      (-((1 + (n : ℝ)) / (n : ℝ)) * ((u₃ ξ / pertAlpha n) * (1 - minWaveSpeed n * u₃ ξ ^ n)) *
        (minWaveSpeed n - u₃ ξ ^ n)) ξ := by
    have hpow_d : HasDerivAt (fun t ↦ u₃ t ^ n)
        ((n : ℝ) * u₃ ξ ^ (n - 1) * ((u₃ ξ / (n : ℝ)) * (u₃ ξ ^ n - √(1 + (n : ℝ))))) ξ :=
      hu₃_deriv.fun_pow n
    refine ((hu₃_deriv.div_const (pertAlpha n)).mul
      ((hpow_d.const_mul (minWaveSpeed n)).const_sub 1)).congr_deriv ?_
    have hpow_simpl : (n : ℝ) * u₃ ξ ^ (n - 1) * u₃ ξ = (n : ℝ) * u₃ ξ ^ n := by
      calc
        (n : ℝ) * u₃ ξ ^ (n - 1) * u₃ ξ = (n : ℝ) * (u₃ ξ ^ (n - 1) * u₃ ξ) := by ring
        _ = (n : ℝ) * u₃ ξ ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hsc : √(1 + (n : ℝ)) * minWaveSpeed n = 1 := sqrt_mul_minWaveSpeed n
    have hsq : (1 + (n : ℝ)) * minWaveSpeed n ^ 2 = 1 := one_add_mul_minWaveSpeed_sq n
    have hfactor_p : (n : ℝ) * u₃ ξ ^ (n - 1) * (u₃ ξ / (n : ℝ) * (u₃ ξ ^ n - √(1 + (n : ℝ)))) =
        u₃ ξ ^ n * (u₃ ξ ^ n - √(1 + (n : ℝ))) := by
      calc
        (n : ℝ) * u₃ ξ ^ (n - 1) * (u₃ ξ / (n : ℝ) * (u₃ ξ ^ n - √(1 + (n : ℝ))))
            = ((n : ℝ) * u₃ ξ ^ (n - 1) * u₃ ξ) / (n : ℝ) * (u₃ ξ ^ n - √(1 + (n : ℝ))) := by ring
        _ = ((n : ℝ) * u₃ ξ ^ n / (n : ℝ)) * (u₃ ξ ^ n - √(1 + (n : ℝ))) := by rw [hpow_simpl]
        _ = u₃ ξ ^ n * (u₃ ξ ^ n - √(1 + (n : ℝ))) := by rw [mul_div_cancel_left₀ _ hnr]
    have hstep :
        (u₃ ξ / (n : ℝ) * (u₃ ξ ^ n - √(1 + (n : ℝ)))) / pertAlpha n *
          (1 - minWaveSpeed n * u₃ ξ ^ n) +
        u₃ ξ / pertAlpha n *
          -(minWaveSpeed n *
            ((n : ℝ) * u₃ ξ ^ (n - 1) * (u₃ ξ / (n : ℝ) * (u₃ ξ ^ n - √(1 + (n : ℝ)))))) =
        u₃ ξ / ((n : ℝ) * pertAlpha n) * (u₃ ξ ^ n - √(1 + (n : ℝ))) *
          (1 - (1 + (n : ℝ)) * minWaveSpeed n * u₃ ξ ^ n) := by
      rw [hfactor_p]; field_simp [hnr, hα_ne]; ring
    have hfac1 : u₃ ξ ^ n - √(1 + (n : ℝ)) =
        -√(1 + (n : ℝ)) * (1 - minWaveSpeed n * u₃ ξ ^ n) := by
      linear_combination -u₃ ξ ^ n * hsc
    have hfac2 : 1 - (1 + (n : ℝ)) * minWaveSpeed n * u₃ ξ ^ n =
        (1 + (n : ℝ)) * minWaveSpeed n * (minWaveSpeed n - u₃ ξ ^ n) := by
      linear_combination -hsq
    rw [hstep, hfac1, hfac2]
    calc
      u₃ ξ / ((n : ℝ) * pertAlpha n) * (-√(1 + (n : ℝ)) * (1 - minWaveSpeed n * u₃ ξ ^ n)) *
          ((1 + (n : ℝ)) * minWaveSpeed n * (minWaveSpeed n - u₃ ξ ^ n))
          = -((1 + (n : ℝ)) / (n : ℝ)) *
              ((u₃ ξ / pertAlpha n) * (1 - minWaveSpeed n * u₃ ξ ^ n)) *
              (minWaveSpeed n - u₃ ξ ^ n) * (√(1 + (n : ℝ)) * minWaveSpeed n) := by ring
      _ = -((1 + (n : ℝ)) / (n : ℝ)) *
            ((u₃ ξ / pertAlpha n) * (1 - minWaveSpeed n * u₃ ξ ^ n)) *
            (minWaveSpeed n - u₃ ξ ^ n) := by rw [hsc, mul_one]
  refine (hu₃_deriv.prodMk ((hasDerivAt_const ξ (0 : ℝ)).prodMk hε₃_deriv)).congr_deriv ?_
  dsimp only
  rw [singularOrbitK3Minus_def, chartK3Field_r_zero hn]
  ext
  · simp [u₃, B, amp, u₀]
  · simp
  · simp [u₃, B, amp, u₀]

/-- Forward limit $\lim_{\xi \to +\infty} \Gamma_3^-(\delta; \xi) = P_3 = (0, 0, 0)$ for
$n \ge 1$ and $0 < \delta \le \delta_0(n)$. -/
theorem tendsto_singularOrbitK3Minus_atTop {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    Tendsto (singularOrbitK3Minus n δ) atTop (𝓝 equilP3) := by
  have hamp_pos := entryU3_amp_pos hn hδ hδ_le
  have hs_pos : (0 : ℝ) < √(1 + (n : ℝ)) := Real.sqrt_pos.mpr (one_add_natCast_pos_k3 n)
  have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  let u₀ : ℝ := δ ^ (1 / (n : ℝ)) * exitU2Out n δ
  let amp : ℝ := u₀ ^ (-(n : ℝ)) - minWaveSpeed n
  let B : ℝ → ℝ := fun t ↦ minWaveSpeed n + amp * Real.exp (√(1 + (n : ℝ)) * t)
  have hB_top : Tendsto B atTop atTop :=
    tendsto_atTop_add_const_left atTop (minWaveSpeed n)
      (Tendsto.const_mul_atTop hamp_pos
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hs_pos tendsto_id)))
  have hu₃_lim : Tendsto (fun ξ ↦ (singularOrbitK3Minus n δ ξ).1) atTop (𝓝 0) := by
    simpa [Function.comp_def, singularOrbitK3Minus_def, B, amp, u₀, neg_div] using
      (tendsto_rpow_neg_atTop_k3 h1n_pos).comp hB_top
  have hε₃_lim : Tendsto (fun ξ ↦ (singularOrbitK3Minus n δ ξ).2.2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ξ ↦
        ((singularOrbitK3Minus n δ ξ).1 / pertAlpha n) *
          (1 - minWaveSpeed n * (singularOrbitK3Minus n δ ξ).1 ^ n)) atTop
        (𝓝 ((0 / pertAlpha n) * (1 - minWaveSpeed n * (0 : ℝ) ^ n))) :=
      (hu₃_lim.div_const _).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hu₃_lim.pow n)))
    simp only [zero_div, zero_mul] at h1
    simpa [singularOrbitK3Minus_def] using h1
  rw [equilP3_def]
  exact hu₃_lim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hε₃_lim)

/-- Second singular orbit segment $\Gamma_3^+(\xi) = (0, (c_{\min} / (1 + e^{-c_{\min}\xi}))^{1/n},
0)$ connecting $P_3 = (0, 0, 0)$ to $Q_3^+ = (0, (1 + n)^{-1/(2n)}, 0)$ in chart $K_3$. -/
noncomputable def singularOrbitK3Plus (n : ℕ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (0, (minWaveSpeed n / (1 + Real.exp (-minWaveSpeed n * ξ))) ^ (1 / (n : ℝ)), 0)

/-- Definitional unfolding of `singularOrbitK3Plus`. -/
theorem singularOrbitK3Plus_def (n : ℕ) (ξ : ℝ) :
    singularOrbitK3Plus n ξ =
      (0, (minWaveSpeed n / (1 + Real.exp (-minWaveSpeed n * ξ))) ^ (1 / (n : ℝ)), 0) := rfl

@[simp, grind =] theorem singularOrbitK3Plus_apply (n : ℕ) (ξ : ℝ) :
    singularOrbitK3Plus n ξ =
      (0, (minWaveSpeed n / (1 + Real.exp (-minWaveSpeed n * ξ))) ^ (1 / (n : ℝ)), 0) := rfl

/-- For $n \ge 1$, `singularOrbitK3Plus n` is a global integral curve of `chartK3Field n`. -/
theorem isIntegralCurve_singularOrbitK3Plus {n : ℕ} (hn : 1 ≤ n) :
    IsIntegralCurve (singularOrbitK3Plus n) (fun _ ↦ chartK3Field n) := by
  intro ξ
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_pos : 0 < minWaveSpeed n := minWaveSpeed_pos n
  let D : ℝ → ℝ := fun t ↦ 1 + Real.exp (-minWaveSpeed n * t)
  have hD_pos : ∀ t : ℝ, 0 < D t := fun t ↦ by dsimp only [D]; positivity
  let g : ℝ → ℝ := fun t ↦ minWaveSpeed n / D t
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t ↦ div_pos hc_pos (hD_pos t)
  have hD_deriv : HasDerivAt D (-minWaveSpeed n * Real.exp (-minWaveSpeed n * ξ)) ξ := by
    have hlin : HasDerivAt (fun t ↦ -minWaveSpeed n * t) (-minWaveSpeed n) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (-minWaveSpeed n)
    simpa [D, mul_comm] using hlin.exp.const_add (1 : ℝ)
  have hg_deriv : HasDerivAt g
      (minWaveSpeed n ^ 2 * Real.exp (-minWaveSpeed n * ξ) / D ξ ^ 2) ξ := by
    refine ((hasDerivAt_const ξ (minWaveSpeed n)).div hD_deriv (hD_pos ξ).ne').congr_deriv ?_
    ring
  have hr_deriv : HasDerivAt (fun t ↦ (singularOrbitK3Plus n t).2.1)
      (((singularOrbitK3Plus n ξ).2.1 / (n : ℝ)) *
        (minWaveSpeed n - (singularOrbitK3Plus n ξ).2.1 ^ n)) ξ := by
    refine (hasDerivAt_rpow_of_pos_k3 (hg_pos ξ) hg_deriv).congr_deriv ?_
    have hr_pow : (singularOrbitK3Plus n ξ).2.1 ^ n = g ξ := by
      rw [singularOrbitK3Plus_def]; exact rpow_inv_nat_pow_k3 (hg_pos ξ).le hn
    have hg_split : g ξ ^ (1 / (n : ℝ) - 1) = (singularOrbitK3Plus n ξ).2.1 * (g ξ)⁻¹ := by
      rw [singularOrbitK3Plus_def, Real.rpow_sub (hg_pos ξ), Real.rpow_one, div_eq_mul_inv]
    rw [hg_split, hr_pow]
    have hD_ne : D ξ ≠ 0 := (hD_pos ξ).ne'
    have hexp_eq : Real.exp (-minWaveSpeed n * ξ) = D ξ - 1 := by dsimp only [D]; ring
    dsimp only [g]
    rw [hexp_eq]; field_simp [hnr, hc_pos.ne', hD_ne]
  refine ((hasDerivAt_const ξ (0 : ℝ)).prodMk
    (hr_deriv.prodMk (hasDerivAt_const ξ (0 : ℝ)))).congr_deriv ?_
  have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  dsimp only
  rw [singularOrbitK3Plus_def, chartK3Field_eps_zero hn]
  ext
  · simp
  · simp [h0n]
  · simp

/-- Backward limit $\lim_{\xi \to -\infty} \Gamma_3^+(\xi) = P_3 = (0, 0, 0)$ ($n \ge 1$). -/
theorem tendsto_singularOrbitK3Plus_atBot {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (singularOrbitK3Plus n) atBot (𝓝 equilP3) := by
  have hc_neg : -minWaveSpeed n < 0 := neg_lt_zero.mpr (minWaveSpeed_pos n)
  have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hD_top : Tendsto (fun ξ : ℝ ↦ 1 + Real.exp (-minWaveSpeed n * ξ)) atBot atTop :=
    tendsto_atTop_add_const_left atBot 1
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atBot_of_neg hc_neg tendsto_id))
  have hg_lim : Tendsto
      (fun ξ : ℝ ↦ minWaveSpeed n / (1 + Real.exp (-minWaveSpeed n * ξ))) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD_top
  have hr_lim : Tendsto (fun ξ ↦ (singularOrbitK3Plus n ξ).2.1) atBot (𝓝 0) := by
    have hc0 : ContinuousAt (fun x : ℝ ↦ x ^ (1 / (n : ℝ))) 0 :=
      Real.continuousAt_rpow_const 0 (1 / (n : ℝ)) (Or.inr h1n_pos.le)
    have hcomp := hc0.tendsto.comp hg_lim
    rw [Real.zero_rpow h1n_pos.ne'] at hcomp
    exact hcomp
  rw [equilP3_def]
  exact tendsto_const_nhds.prodMk_nhds (hr_lim.prodMk_nhds tendsto_const_nhds)

/-- Forward limit $\lim_{\xi \to +\infty} \Gamma_3^+(\xi) = Q_3^+ = (0, (1 + n)^{-1/(2n)}, 0)$
($n \ge 1$). -/
theorem tendsto_singularOrbitK3Plus_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (singularOrbitK3Plus n) atTop (𝓝 (equilQ3Plus n)) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_neg : -minWaveSpeed n < 0 := neg_lt_zero.mpr (minWaveSpeed_pos n)
  have hc_pos : 0 < minWaveSpeed n := minWaveSpeed_pos n
  have hD_lim : Tendsto (fun ξ : ℝ ↦ 1 + Real.exp (-minWaveSpeed n * ξ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hc_neg tendsto_id))
  have hg_lim : Tendsto (fun ξ : ℝ ↦ minWaveSpeed n / (1 + Real.exp (-minWaveSpeed n * ξ)))
      atTop (𝓝 (minWaveSpeed n)) := by
    have hdiv := tendsto_const_nhds (x := minWaveSpeed n).div hD_lim one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hval : minWaveSpeed n ^ (1 / (n : ℝ)) = 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))) := by
    rw [minWaveSpeed_def, Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by positivity),
      ← Real.rpow_mul (one_add_natCast_pos_k3 n).le, one_div]
    field_simp [hnr]
  have hr_lim : Tendsto (fun ξ ↦ (singularOrbitK3Plus n ξ).2.1) atTop
      (𝓝 (1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))))) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 / (n : ℝ))) (minWaveSpeed n) :=
      Real.continuousAt_rpow_const (minWaveSpeed n) (1 / (n : ℝ)) (Or.inl hc_pos.ne')
    rw [← hval]
    exact hc.tendsto.comp hg_lim
  rw [equilQ3Plus_def]
  exact tendsto_const_nhds.prodMk_nhds (hr_lim.prodMk_nhds tendsto_const_nhds)

/-! ### 3. Proposition 11: Matched Singular Heteroclinic Orbit $\overline{\Gamma}$ -/

/-- For every $n \ge 1$, there exists $\delta_0 > 0$ such that for all $\rho > 0$ and
$\delta \in (0, \delta_0)$, the five singular orbit segments
$(\Gamma_1^-, \Gamma_1^+, \Gamma_2, \Gamma_3^-, \Gamma_3^+)$ form a continuous matched singular
heteroclinic chain connecting $Q_1^-$ in chart $K_1$ to $Q_3^+$ in chart $K_3$ across the
transition maps $\kappa_{12}$ and $\kappa_{23}$, with $\Gamma_2$ lying strictly above the stable
separatrix $W_2^{\rm s}(Q_2^0)$. -/
theorem exists_singularHeteroclinicOrbit {n : ℕ} (hn : 1 ≤ n) :
    ∃ δ₀ > 0, ∀ {ρ δ : ℝ}, 0 < ρ → 0 < δ → δ < δ₀ →
      IsIntegralCurve (singularOrbitK1Minus n) (fun _ ↦ chartK1Field n) ∧
      Tendsto (singularOrbitK1Minus n) atBot (𝓝 (equilQ1Minus n)) ∧
      Tendsto (singularOrbitK1Minus n) atTop (𝓝 (equilP1 n)) ∧
      IsIntegralCurve (singularOrbitK1Plus n) (fun _ ↦ chartK1Field n) ∧
      Tendsto (singularOrbitK1Plus n) atBot (𝓝 (equilP1 n)) ∧
      (∃ ξ₁ : ℝ, singularOrbitK1Plus n ξ₁ = exitPointK1Out n ρ) ∧
      transitionK12 n (exitPointK1Out n ρ) = entryPointK2In n ρ ∧
      IsIntegralCurve (singularOrbitK2 n) (fun _ ↦ chartK2Field n) ∧
      (∃ ξ₂_in ξ₂_out : ℝ,
        singularOrbitK2 n ξ₂_in = entryPointK2In n ρ ∧
        singularOrbitK2 n ξ₂_out = exitPointK2Out n δ) ∧
      (∀ ξ : ℝ, minWaveSpeed n * (singularOrbitK2 n ξ).1 ^ n < (singularOrbitK2 n ξ).2.1) ∧
      transitionK23 n (exitPointK2Out n δ) = entryPointK3In n δ ∧
      IsIntegralCurve (singularOrbitK3Minus n δ) (fun _ ↦ chartK3Field n) ∧
      singularOrbitK3Minus n δ 0 = entryPointK3In n δ ∧
      Tendsto (singularOrbitK3Minus n δ) atTop (𝓝 equilP3) ∧
      IsIntegralCurve (singularOrbitK3Plus n) (fun _ ↦ chartK3Field n) ∧
      Tendsto (singularOrbitK3Plus n) atBot (𝓝 equilP3) ∧
      Tendsto (singularOrbitK3Plus n) atTop (𝓝 (equilQ3Plus n)) := by
  refine ⟨smallExitThreshold n, smallExitThreshold_pos hn, ?_⟩
  intro ρ δ hρ hδ hδ_lt
  have hδ_le : δ ≤ smallExitThreshold n := hδ_lt.le
  refine ⟨isIntegralCurve_singularOrbitK1Minus hn,
    tendsto_singularOrbitK1Minus_atBot hn,
    tendsto_singularOrbitK1Minus_atTop hn,
    isIntegralCurve_singularOrbitK1Plus hn,
    tendsto_singularOrbitK1Plus_atBot n,
    ⟨Real.log ρ / √(1 + (n : ℝ)), singularOrbitK1Plus_hits_exitPointK1Out n hρ⟩,
    transitionK12_exitPointK1Out n ρ,
    isIntegralCurve_singularOrbitK2 hn,
    ⟨Real.log ρ / ((1 + (n : ℝ)) * minWaveSpeed n),
      -Real.log (exitU2Out n δ) / minWaveSpeed n,
      singularOrbitK2_passes_entryPointK2In n hρ,
      singularOrbitK2_hits_exitPointK2Out hn hδ hδ_le⟩,
    stableSeparatrixK2_lt_singularOrbitK2 hn,
    transitionK23_exitPointK2Out hn hδ,
    isIntegralCurve_singularOrbitK3Minus hn hδ hδ_le,
    singularOrbitK3Minus_zero hn hδ hδ_le,
    tendsto_singularOrbitK3Minus_atTop hn hδ hδ_le,
    isIntegralCurve_singularOrbitK3Plus hn,
    tendsto_singularOrbitK3Plus_atBot hn,
    tendsto_singularOrbitK3Plus_atTop hn⟩

end Papers.arxiv_2608_23489
