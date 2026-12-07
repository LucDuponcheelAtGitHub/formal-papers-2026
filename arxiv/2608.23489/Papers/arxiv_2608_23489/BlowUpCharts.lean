module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_23489.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted Blow-Up Transformation, Charts $K_1, K_2, K_3$, and Transition Conjugacies

Weighted geometric desingularisation $(\bar{r}, (\bar{u}, \bar{w}, \bar{\varepsilon})) \mapsto
(\bar{r}\bar{u}, \bar{r}^n \bar{w}, \bar{r}^{1+n} \bar{\varepsilon})$, directional and
rescaling charts $K_1, K_2, K_3$, transition homeomorphisms $\kappa_{12}, \kappa_{23}$,
chart vector fields, equilibria, and integral-curve pushforward conjugacies from Zak Sattar,
*Geometric desingularisation of the sharp-to-smooth travelling wave transition*
(`arXiv:2608.23489v2`, Sections 2.1–2.4).

## Main declarations

- **Weighted blow-up and blow-down maps**: `Papers.arxiv_2608_23489.blowUpHemisphere`,
  `Papers.arxiv_2608_23489.blowUpMap`, `Papers.arxiv_2608_23489.blowDownK1`,
  `Papers.arxiv_2608_23489.blowDownK2`, `Papers.arxiv_2608_23489.blowDownK3`.
- **Transition maps and homeomorphisms**: `Papers.arxiv_2608_23489.transitionK12`,
  `Papers.arxiv_2608_23489.transitionK21`, `Papers.arxiv_2608_23489.transitionK12Homeomorph`,
  `Papers.arxiv_2608_23489.transitionK23`, `Papers.arxiv_2608_23489.transitionK32`,
  `Papers.arxiv_2608_23489.transitionK23Homeomorph`.
- **Chart vector fields and equilibria**: `Papers.arxiv_2608_23489.chartK1Field`,
  `Papers.arxiv_2608_23489.chartK2Field`, `Papers.arxiv_2608_23489.chartK3AuxF`,
  `Papers.arxiv_2608_23489.chartK3Field`, `Papers.arxiv_2608_23489.equilLineK1Minus`,
  `Papers.arxiv_2608_23489.equilQ1Minus`, `Papers.arxiv_2608_23489.equilP1`,
  `Papers.arxiv_2608_23489.equilLineK2Zero`, `Papers.arxiv_2608_23489.equilQ2Zero`,
  `Papers.arxiv_2608_23489.equilLineK3Plus`, `Papers.arxiv_2608_23489.equilQ3Plus`,
  `Papers.arxiv_2608_23489.equilP3`.
- **Trajectory pushforwards and chart transition conjugacies**:
  `Papers.arxiv_2608_23489.blowDownK1_isIntegralCurveOn`,
  `Papers.arxiv_2608_23489.blowDownK2_isIntegralCurveOn`,
  `Papers.arxiv_2608_23489.blowDownK3_isIntegralCurveOn`,
  `Papers.arxiv_2608_23489.transitionK12_isIntegralCurveOn`,
  `Papers.arxiv_2608_23489.transitionK23_isIntegralCurveOn`, and global versions.

## Source correspondence

- Section 2.1 (`\eqref{blow-up}`–`\eqref{transion map kappa_{23}}`): `blowUpHemisphere`,
  `blowUpMap`, `blowDownK1`, `blowDownK2`, `blowDownK3`, `transitionK12`, `transitionK21`,
  `transitionK12Homeomorph`, `transitionK23`, `transitionK32`, `transitionK23Homeomorph`.
- Sections 2.2–2.4 (`\eqref{K_1}`, `\eqref{K_2}`, `\eqref{K_3}`): `chartK1Field`,
  `equilLineK1Minus`, `equilQ1Minus`, `equilP1`, `chartK2Field`, `equilLineK2Zero`, `equilQ2Zero`,
  `chartK3AuxF`, `chartK3Field`, `equilLineK3Plus`, `equilQ3Plus`, `equilP3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_23489

open Filter Set
open scoped Topology

/-! ### 1. Weighted Blow-Up and Chart Blow-Down Maps -/

/-- Upper hemisphere $\mathbb{S}^2_+ = \{(\bar{u}, \bar{w}, \bar{\varepsilon}) \in \mathbb{R}^3
\mid \bar{u}^2 + \bar{w}^2 + \bar{\varepsilon}^2 = 1 \text{ and } 0 \le \bar{\varepsilon}\}$. -/
def blowUpHemisphere : Set (ℝ × ℝ × ℝ) := {q | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 ∧ 0 ≤ q.2.2}

/-- Definitional unfolding of `blowUpHemisphere`. -/
theorem blowUpHemisphere_def :
    blowUpHemisphere = {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 ∧ 0 ≤ q.2.2} := rfl

@[simp, grind =] theorem mem_blowUpHemisphere_iff {q : ℝ × ℝ × ℝ} :
    q ∈ blowUpHemisphere ↔ q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 ∧ 0 ≤ q.2.2 := Iff.rfl

/-- Weighted blow-up map $(\bar{r}, (\bar{u}, \bar{w}, \bar{\varepsilon})) \mapsto
(\bar{r} \bar{u}, \bar{r}^n \bar{w}, \bar{r}^{1+n} \bar{\varepsilon})$. -/
def blowUpMap (n : ℕ) (r : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r * q.1, r ^ n * q.2.1, r ^ (1 + n) * q.2.2)

/-- Definitional unfolding of `blowUpMap`. -/
theorem blowUpMap_def (n : ℕ) (r : ℝ) (q : ℝ × ℝ × ℝ) :
    blowUpMap n r q = (r * q.1, r ^ n * q.2.1, r ^ (1 + n) * q.2.2) := rfl

@[simp, grind =] theorem blowUpMap_apply (n : ℕ) (r : ℝ) (q : ℝ × ℝ × ℝ) :
    blowUpMap n r q = (r * q.1, r ^ n * q.2.1, r ^ (1 + n) * q.2.2) := rfl

/-- Blow-down map from chart $K_1$: $(r_1, w_1, \varepsilon_1) \mapsto
(r_1, r_1^n w_1, r_1^{1+n} \varepsilon_1)$. -/
def blowDownK1 (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.1 ^ n * p.2.1, p.1 ^ (1 + n) * p.2.2)

/-- Definitional unfolding of `blowDownK1`. -/
theorem blowDownK1_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    blowDownK1 n p = (p.1, p.1 ^ n * p.2.1, p.1 ^ (1 + n) * p.2.2) := rfl

@[simp, grind =] theorem blowDownK1_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    blowDownK1 n p = (p.1, p.1 ^ n * p.2.1, p.1 ^ (1 + n) * p.2.2) := rfl

/-- Blow-down map from chart $K_2$: $(u_2, w_2, r_2) \mapsto (r_2 u_2, r_2^n w_2, r_2^{1+n})$. -/
def blowDownK2 (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.2 * p.1, p.2.2 ^ n * p.2.1, p.2.2 ^ (1 + n))

/-- Definitional unfolding of `blowDownK2`. -/
theorem blowDownK2_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    blowDownK2 n p = (p.2.2 * p.1, p.2.2 ^ n * p.2.1, p.2.2 ^ (1 + n)) := rfl

@[simp, grind =] theorem blowDownK2_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    blowDownK2 n p = (p.2.2 * p.1, p.2.2 ^ n * p.2.1, p.2.2 ^ (1 + n)) := rfl

/-- Blow-down map from chart $K_3$: $(u_3, r_3, \varepsilon_3) \mapsto
(r_3 u_3, r_3^n, r_3^{1+n} \varepsilon_3)$. -/
def blowDownK3 (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.1 * p.1, p.2.1 ^ n, p.2.1 ^ (1 + n) * p.2.2)

/-- Definitional unfolding of `blowDownK3`. -/
theorem blowDownK3_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    blowDownK3 n p = (p.2.1 * p.1, p.2.1 ^ n, p.2.1 ^ (1 + n) * p.2.2) := rfl

@[simp, grind =] theorem blowDownK3_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    blowDownK3 n p = (p.2.1 * p.1, p.2.1 ^ n, p.2.1 ^ (1 + n) * p.2.2) := rfl

/-! ### 2. Chart Transition Maps $\kappa_{12}, \kappa_{23}$ and Homeomorphisms -/

/-- Transition map $\kappa_{12} : K_1 \to K_2$ sending $(r_1, w_1, \varepsilon_1)$ to
$(\varepsilon_1^{-1/(1+n)}, w_1 \varepsilon_1^{-n/(1+n)}, r_1 \varepsilon_1^{1/(1+n)})$. -/
noncomputable def transitionK12 (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / p.2.2 ^ (1 / (1 + (n : ℝ))), p.2.1 / p.2.2 ^ ((n : ℝ) / (1 + (n : ℝ))),
    p.1 * p.2.2 ^ (1 / (1 + (n : ℝ))))

/-- Definitional unfolding of `transitionK12`. -/
theorem transitionK12_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    transitionK12 n p = (1 / p.2.2 ^ (1 / (1 + (n : ℝ))),
      p.2.1 / p.2.2 ^ ((n : ℝ) / (1 + (n : ℝ))), p.1 * p.2.2 ^ (1 / (1 + (n : ℝ)))) := rfl

@[simp, grind =] theorem transitionK12_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    transitionK12 n p = (1 / p.2.2 ^ (1 / (1 + (n : ℝ))),
      p.2.1 / p.2.2 ^ ((n : ℝ) / (1 + (n : ℝ))), p.1 * p.2.2 ^ (1 / (1 + (n : ℝ)))) := rfl

/-- Inverse transition map $\kappa_{21} : K_2 \to K_1$ sending $(u_2, w_2, r_2)$ to
$(r_2 u_2, w_2 / u_2^n, 1 / u_2^{1+n})$. -/
noncomputable def transitionK21 (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.2 * p.1, p.2.1 / p.1 ^ n, 1 / p.1 ^ (1 + n))

/-- Definitional unfolding of `transitionK21`. -/
theorem transitionK21_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    transitionK21 n p = (p.2.2 * p.1, p.2.1 / p.1 ^ n, 1 / p.1 ^ (1 + n)) := rfl

@[simp, grind =] theorem transitionK21_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    transitionK21 n p = (p.2.2 * p.1, p.2.1 / p.1 ^ n, 1 / p.1 ^ (1 + n)) := rfl

private lemma one_add_natCast_pos' (n : ℕ) : (0 : ℝ) < 1 + (n : ℝ) := by positivity

private lemma rpow_inv_one_add_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 / (1 + (n : ℝ)))) ^ n = x ^ ((n : ℝ) / (1 + (n : ℝ))) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_eq_div]

private lemma rpow_inv_one_add_pow_one_add {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 / (1 + (n : ℝ)))) ^ (1 + n) = x := by
  rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, ← Real.rpow_mul hx,
    one_div_mul_cancel (one_add_natCast_pos' n).ne', Real.rpow_one]

private lemma inv_pow_one_add_rpow {u : ℝ} (hu : 0 < u) (n : ℕ) :
    (1 / u ^ (1 + n)) ^ (1 / (1 + (n : ℝ))) = 1 / u := by
  have hbase : 1 / u ^ (1 + n) = (1 / u) ^ (1 + (n : ℝ)) := by
    rw [← one_div_pow, ← Real.rpow_natCast (1 / u) (1 + n), Nat.cast_add, Nat.cast_one]
  rw [hbase, ← Real.rpow_mul (by positivity), mul_one_div_cancel (one_add_natCast_pos' n).ne',
    Real.rpow_one]

private lemma inv_pow_one_add_rpow_nat {u : ℝ} (hu : 0 < u) (n : ℕ) :
    (1 / u ^ (1 + n)) ^ ((n : ℝ) / (1 + (n : ℝ))) = 1 / u ^ n := by
  have hbase : 1 / u ^ (1 + n) = (1 / u) ^ (1 + (n : ℝ)) := by
    rw [← one_div_pow, ← Real.rpow_natCast (1 / u) (1 + n), Nat.cast_add, Nat.cast_one]
  rw [hbase, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (one_add_natCast_pos' n).ne',
    Real.rpow_natCast, one_div_pow]

/-- Left-inverse identity $\kappa_{21}(\kappa_{12}(p)) = p$ on $\{\varepsilon_1 > 0\}$. -/
theorem transitionK21_transitionK12 (n : ℕ) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) :
    transitionK21 n (transitionK12 n p) = p := by
  have hc : p.2.2 ^ (1 / (1 + (n : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hcn : p.2.2 ^ ((n : ℝ) / (1 + (n : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  ext; · simp only [transitionK21_def, transitionK12_def]; field_simp [hc]
  · simp only [transitionK21_def, transitionK12_def, one_div_pow, rpow_inv_one_add_pow hp.le n]
    field_simp [hcn]
  · simp only [transitionK21_def, transitionK12_def, one_div_pow,
      rpow_inv_one_add_pow_one_add hp.le n, one_div_one_div]

/-- Right-inverse identity $\kappa_{12}(\kappa_{21}(q)) = q$ on $\{u_2 > 0\}$. -/
theorem transitionK12_transitionK21 (n : ℕ) {q : ℝ × ℝ × ℝ} (hq : 0 < q.1) :
    transitionK12 n (transitionK21 n q) = q := by
  have hqn : q.1 ^ n ≠ 0 := pow_ne_zero n hq.ne'
  ext
  · simp only [transitionK12_def, transitionK21_def, inv_pow_one_add_rpow hq n, one_div_one_div]
  · simp only [transitionK12_def, transitionK21_def, inv_pow_one_add_rpow_nat hq n]
    field_simp [hqn]
  · simp only [transitionK12_def, transitionK21_def, inv_pow_one_add_rpow hq n]; field_simp [hq.ne']

/-- Blow-down compatibility $\Phi_2(\kappa_{12}(p)) = \Phi_1(p)$ on $\{\varepsilon_1 > 0\}$. -/
theorem blowDownK2_transitionK12 (n : ℕ) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) :
    blowDownK2 n (transitionK12 n p) = blowDownK1 n p := by
  have hc : p.2.2 ^ (1 / (1 + (n : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hcn : p.2.2 ^ ((n : ℝ) / (1 + (n : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  ext; · simp only [blowDownK2_def, transitionK12_def, blowDownK1_def]; field_simp [hc]
  · simp only [blowDownK2_def, transitionK12_def, blowDownK1_def, mul_pow,
      rpow_inv_one_add_pow hp.le n]; field_simp [hcn]
  · simp only [blowDownK2_def, transitionK12_def, blowDownK1_def, mul_pow,
      rpow_inv_one_add_pow_one_add hp.le n]

/-- Homeomorphism between $\{\varepsilon_1 > 0\} \subseteq K_1$ and $\{u_2 > 0\} \subseteq K_2$. -/
noncomputable def transitionK12Homeomorph (n : ℕ) :
    {p : ℝ × ℝ × ℝ | 0 < p.2.2} ≃ₜ {p : ℝ × ℝ × ℝ | 0 < p.1} where
  toFun p := ⟨transitionK12 n p.1, by
    rw [mem_ofPred_eq, transitionK12_def]; exact one_div_pos.mpr (Real.rpow_pos_of_pos p.2 _)⟩
  invFun q := ⟨transitionK21 n q.1, by
    rw [mem_ofPred_eq, transitionK21_def]; exact one_div_pos.mpr (pow_pos q.2 _)⟩
  left_inv p := Subtype.ext (transitionK21_transitionK12 n p.2)
  right_inv q := Subtype.ext (transitionK12_transitionK21 n q.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc1 : Continuous fun p : {p : ℝ × ℝ × ℝ | 0 < p.2.2} ↦ p.1.2.2 ^ (1 / (1 + (n : ℝ))) :=
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).rpow_const
        fun _ ↦ Or.inr (by positivity)
    have hc2 : Continuous fun p : {p : ℝ × ℝ × ℝ | 0 < p.2.2} ↦
        p.1.2.2 ^ ((n : ℝ) / (1 + (n : ℝ))) :=
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).rpow_const
        fun _ ↦ Or.inr (by positivity)
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact continuous_const.div hc1 (fun p ↦ (Real.rpow_pos_of_pos p.2 _).ne')
    · exact (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).div hc2
        (fun p ↦ (Real.rpow_pos_of_pos p.2 _).ne')
    · exact (continuous_fst.comp continuous_subtype_val).mul hc1
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hu : Continuous fun q : {p : ℝ × ℝ × ℝ | 0 < p.1} ↦ q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).mul hu
    · exact (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).div
        (hu.pow n) (fun q ↦ pow_ne_zero n q.2.ne')
    · exact continuous_const.div (hu.pow (1 + n)) (fun q ↦ pow_ne_zero (1 + n) q.2.ne')

@[simp, grind =] theorem transitionK12Homeomorph_apply (n : ℕ)
    (p : {p : ℝ × ℝ × ℝ | 0 < p.2.2}) :
    (transitionK12Homeomorph n p : ℝ × ℝ × ℝ) = transitionK12 n p.1 := rfl

@[simp, grind =] theorem transitionK12Homeomorph_symm_apply (n : ℕ)
    (q : {p : ℝ × ℝ × ℝ | 0 < p.1}) :
    ((transitionK12Homeomorph n).symm q : ℝ × ℝ × ℝ) = transitionK21 n q.1 := rfl

/-- Transition map $\kappa_{23} : K_2 \to K_3$ sending $(u_2, w_2, r_2)$ to
$(u_2 / w_2^{1/n}, r_2 w_2^{1/n}, 1 / (w_2^{1/n})^{1+n})$. -/
noncomputable def transitionK23 (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 / p.2.1 ^ (1 / (n : ℝ)), p.2.2 * p.2.1 ^ (1 / (n : ℝ)),
    1 / (p.2.1 ^ (1 / (n : ℝ))) ^ (1 + n))

/-- Definitional unfolding of `transitionK23`. -/
theorem transitionK23_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    transitionK23 n p = (p.1 / p.2.1 ^ (1 / (n : ℝ)), p.2.2 * p.2.1 ^ (1 / (n : ℝ)),
      1 / (p.2.1 ^ (1 / (n : ℝ))) ^ (1 + n)) := rfl

@[simp, grind =] theorem transitionK23_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    transitionK23 n p = (p.1 / p.2.1 ^ (1 / (n : ℝ)), p.2.2 * p.2.1 ^ (1 / (n : ℝ)),
      1 / (p.2.1 ^ (1 / (n : ℝ))) ^ (1 + n)) := rfl

/-- Inverse transition map $\kappa_{32} : K_3 \to K_2$ sending $(u_3, r_3, \varepsilon_3)$ to
$(u_3 / \varepsilon_3^{1/(1+n)}, 1 / \varepsilon_3^{n/(1+n)}, r_3 \varepsilon_3^{1/(1+n)})$. -/
noncomputable def transitionK32 (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 / p.2.2 ^ (1 / (1 + (n : ℝ))), 1 / p.2.2 ^ ((n : ℝ) / (1 + (n : ℝ))),
    p.2.1 * p.2.2 ^ (1 / (1 + (n : ℝ))))

/-- Definitional unfolding of `transitionK32`. -/
theorem transitionK32_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    transitionK32 n p = (p.1 / p.2.2 ^ (1 / (1 + (n : ℝ))),
      1 / p.2.2 ^ ((n : ℝ) / (1 + (n : ℝ))), p.2.1 * p.2.2 ^ (1 / (1 + (n : ℝ)))) := rfl

@[simp, grind =] theorem transitionK32_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    transitionK32 n p = (p.1 / p.2.2 ^ (1 / (1 + (n : ℝ))),
      1 / p.2.2 ^ ((n : ℝ) / (1 + (n : ℝ))), p.2.1 * p.2.2 ^ (1 / (1 + (n : ℝ)))) := rfl

private lemma rpow_inv_nat_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hnr, Real.rpow_one]

/-- Left-inverse identity $\kappa_{32}(\kappa_{23}(p)) = p$ on $\{w_2 > 0\}$ for $n \ge 1$. -/
theorem transitionK32_transitionK23 {n : ℕ} (hn : 1 ≤ n) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) :
    transitionK32 n (transitionK23 n p) = p := by
  have ha : 0 < p.2.1 ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hp _
  ext
  · simp only [transitionK32_def, transitionK23_def, inv_pow_one_add_rpow ha n]; field_simp [ha.ne']
  · simp only [transitionK32_def, transitionK23_def, inv_pow_one_add_rpow_nat ha n,
      rpow_inv_nat_pow hp.le hn, one_div_one_div]
  · simp only [transitionK32_def, transitionK23_def, inv_pow_one_add_rpow ha n]; field_simp [ha.ne']

/-- Right-inverse identity $\kappa_{23}(\kappa_{32}(q)) = q$ on $\{\varepsilon_3 > 0\}$ for
$n \ge 1$. -/
theorem transitionK23_transitionK32 {n : ℕ} (hn : 1 ≤ n) {q : ℝ × ℝ × ℝ} (hq : 0 < q.2.2) :
    transitionK23 n (transitionK32 n q) = q := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb : 0 < q.2.2 ^ (1 / (1 + (n : ℝ))) := Real.rpow_pos_of_pos hq _
  have hw2_root : (1 / q.2.2 ^ ((n : ℝ) / (1 + (n : ℝ)))) ^ (1 / (n : ℝ)) =
      1 / q.2.2 ^ (1 / (1 + (n : ℝ))) := by
    have hbase : 1 / q.2.2 ^ ((n : ℝ) / (1 + (n : ℝ))) =
        (1 / q.2.2 ^ (1 / (1 + (n : ℝ)))) ^ (n : ℝ) := by
      rw [Real.rpow_natCast, one_div_pow, rpow_inv_one_add_pow hq.le n]
    rw [hbase, ← Real.rpow_mul (by positivity), mul_one_div_cancel hnr, Real.rpow_one]
  ext
  · simp only [transitionK23_def, transitionK32_def, hw2_root]; field_simp [hb.ne']
  · simp only [transitionK23_def, transitionK32_def, hw2_root]; field_simp [hb.ne']
  · simp only [transitionK23_def, transitionK32_def, hw2_root, one_div_pow,
      rpow_inv_one_add_pow_one_add hq.le n, one_div_one_div]

/-- Blow-down compatibility $\Phi_3(\kappa_{23}(p)) = \Phi_2(p)$ on $\{w_2 > 0\}$ for $n \ge 1$. -/
theorem blowDownK3_transitionK23 {n : ℕ} (hn : 1 ≤ n) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) :
    blowDownK3 n (transitionK23 n p) = blowDownK2 n p := by
  have ha : 0 < p.2.1 ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hp _
  have ha1n : (p.2.1 ^ (1 / (n : ℝ))) ^ (1 + n) ≠ 0 := pow_ne_zero (1 + n) ha.ne'
  ext
  · simp only [blowDownK3_def, transitionK23_def, blowDownK2_def]; field_simp [ha.ne']
  · simp only [blowDownK3_def, transitionK23_def, blowDownK2_def, mul_pow,
      rpow_inv_nat_pow hp.le hn]
  · simp only [blowDownK3_def, transitionK23_def, blowDownK2_def, mul_pow]; field_simp [ha1n]

/-- Homeomorphism between $\{w_2 > 0\} \subseteq K_2$ and $\{\varepsilon_3 > 0\} \subseteq K_3$ for
$n \ge 1$. -/
noncomputable def transitionK23Homeomorph {n : ℕ} (hn : 1 ≤ n) :
    {p : ℝ × ℝ × ℝ | 0 < p.2.1} ≃ₜ {p : ℝ × ℝ × ℝ | 0 < p.2.2} where
  toFun p := ⟨transitionK23 n p.1, one_div_pos.mpr (pow_pos (Real.rpow_pos_of_pos p.2 _) _)⟩
  invFun q := ⟨transitionK32 n q.1, one_div_pos.mpr (Real.rpow_pos_of_pos q.2 _)⟩
  left_inv p := Subtype.ext (transitionK32_transitionK23 hn p.2)
  right_inv q := Subtype.ext (transitionK23_transitionK32 hn q.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hw : Continuous fun p : {p : ℝ × ℝ × ℝ | 0 < p.2.1} ↦ p.1.2.1 ^ (1 / (n : ℝ)) :=
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).rpow_const
        (fun _ ↦ Or.inr (by positivity))
    exact ((continuous_fst.comp continuous_subtype_val).div hw
      (fun p ↦ (Real.rpow_pos_of_pos p.2 _).ne')).prodMk
      (((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).mul hw).prodMk
        (continuous_const.div (hw.pow (1 + n))
          (fun p ↦ pow_ne_zero (1 + n) (Real.rpow_pos_of_pos p.2 _).ne')))
  continuous_invFun := by
    apply Continuous.subtype_mk
    have he1 := (continuous_snd.comp (continuous_snd.comp
      (continuous_subtype_val (p := fun p : ℝ × ℝ × ℝ ↦ 0 < p.2.2)))).rpow_const
      (p := 1 / (1 + (n : ℝ))) (fun _ ↦ Or.inr (by positivity))
    have he2 := (continuous_snd.comp (continuous_snd.comp
      (continuous_subtype_val (p := fun p : ℝ × ℝ × ℝ ↦ 0 < p.2.2)))).rpow_const
      (p := (n : ℝ) / (1 + (n : ℝ))) (fun _ ↦ Or.inr (by positivity))
    exact ((continuous_fst.comp continuous_subtype_val).div he1
      (fun q ↦ (Real.rpow_pos_of_pos q.2 _).ne')).prodMk
      ((continuous_const.div he2 (fun q ↦ (Real.rpow_pos_of_pos q.2 _).ne')).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).mul he1))

@[simp, grind =] theorem transitionK23Homeomorph_apply {n : ℕ} (hn : 1 ≤ n)
    (p : {p : ℝ × ℝ × ℝ | 0 < p.2.1}) :
    (transitionK23Homeomorph hn p : ℝ × ℝ × ℝ) = transitionK23 n p.1 := rfl

@[simp, grind =] theorem transitionK23Homeomorph_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (q : {p : ℝ × ℝ × ℝ | 0 < p.2.2}) :
    ((transitionK23Homeomorph hn).symm q : ℝ × ℝ × ℝ) = transitionK32 n q.1 := rfl

/-! ### 3. Chart Vector Fields and Equilibria -/

/-- Autonomous vector field in chart $K_1$ with coordinates $p = (r_1, w_1, \varepsilon_1)$. -/
noncomputable def chartK1Field (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * (p.1 ^ n * p.2.1 - minWaveSpeed n),
    minWaveSpeed n * p.1 * p.2.2 + (minWaveSpeed n - p.1 ^ (1 + n) * p.2.2) * p.2.1 -
      p.1 ^ n * p.2.1 ^ 2 - (1 - p.1 ^ n) - (n : ℝ) * (p.1 ^ n * p.2.1 - minWaveSpeed n) * p.2.1,
    -(1 + (n : ℝ)) * p.2.2 * (p.1 ^ n * p.2.1 - minWaveSpeed n))

/-- Definitional unfolding of `chartK1Field`. -/
theorem chartK1Field_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    chartK1Field n p = (p.1 * (p.1 ^ n * p.2.1 - minWaveSpeed n),
      minWaveSpeed n * p.1 * p.2.2 + (minWaveSpeed n - p.1 ^ (1 + n) * p.2.2) * p.2.1 -
        p.1 ^ n * p.2.1 ^ 2 - (1 - p.1 ^ n) - (n : ℝ) * (p.1 ^ n * p.2.1 - minWaveSpeed n) * p.2.1,
      -(1 + (n : ℝ)) * p.2.2 * (p.1 ^ n * p.2.1 - minWaveSpeed n)) := rfl

@[simp, grind =] theorem chartK1Field_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    chartK1Field n p = (p.1 * (p.1 ^ n * p.2.1 - minWaveSpeed n),
      minWaveSpeed n * p.1 * p.2.2 + (minWaveSpeed n - p.1 ^ (1 + n) * p.2.2) * p.2.1 -
        p.1 ^ n * p.2.1 ^ 2 - (1 - p.1 ^ n) - (n : ℝ) * (p.1 ^ n * p.2.1 - minWaveSpeed n) * p.2.1,
      -(1 + (n : ℝ)) * p.2.2 * (p.1 ^ n * p.2.1 - minWaveSpeed n)) := rfl

/-- Autonomous vector field in chart $K_2$ with coordinates $p = (u_2, w_2, r_2)$. -/
noncomputable def chartK2Field (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * (p.2.2 ^ n * p.2.1 - minWaveSpeed n),
    minWaveSpeed n * p.2.2 + (minWaveSpeed n - p.2.2 ^ (1 + n)) * p.2.1 -
      p.2.2 ^ n * p.2.1 ^ 2 - p.1 ^ n * (1 - p.2.2 ^ n * p.1 ^ n), 0)

/-- Definitional unfolding of `chartK2Field`. -/
theorem chartK2Field_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    chartK2Field n p = (p.1 * (p.2.2 ^ n * p.2.1 - minWaveSpeed n),
      minWaveSpeed n * p.2.2 + (minWaveSpeed n - p.2.2 ^ (1 + n)) * p.2.1 -
        p.2.2 ^ n * p.2.1 ^ 2 - p.1 ^ n * (1 - p.2.2 ^ n * p.1 ^ n), 0) := rfl

@[simp, grind =] theorem chartK2Field_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    chartK2Field n p = (p.1 * (p.2.2 ^ n * p.2.1 - minWaveSpeed n),
      minWaveSpeed n * p.2.2 + (minWaveSpeed n - p.2.2 ^ (1 + n)) * p.2.1 -
        p.2.2 ^ n * p.2.1 ^ 2 - p.1 ^ n * (1 - p.2.2 ^ n * p.1 ^ n), 0) := rfl

/-- Auxiliary polynomial factor $F(u_3, r_3, \varepsilon_3)$ in chart $K_3$. -/
noncomputable def chartK3AuxF (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  minWaveSpeed n - p.2.1 ^ n + minWaveSpeed n * p.2.1 * p.2.2 -
    p.2.1 ^ (1 + n) * p.2.2 - p.1 ^ n * (1 - p.2.1 ^ n * p.1 ^ n)

/-- Definitional unfolding of `chartK3AuxF`. -/
theorem chartK3AuxF_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    chartK3AuxF n p = minWaveSpeed n - p.2.1 ^ n + minWaveSpeed n * p.2.1 * p.2.2 -
      p.2.1 ^ (1 + n) * p.2.2 - p.1 ^ n * (1 - p.2.1 ^ n * p.1 ^ n) := rfl

@[simp, grind =] theorem chartK3AuxF_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    chartK3AuxF n p = minWaveSpeed n - p.2.1 ^ n + minWaveSpeed n * p.2.1 * p.2.2 -
      p.2.1 ^ (1 + n) * p.2.2 - p.1 ^ n * (1 - p.2.1 ^ n * p.1 ^ n) := rfl

/-- Autonomous vector field in chart $K_3$ with coordinates $p = (u_3, r_3, \varepsilon_3)$. -/
noncomputable def chartK3Field (n : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * (p.2.1 ^ n - minWaveSpeed n - (1 / (n : ℝ)) * chartK3AuxF n p),
    (p.2.1 / (n : ℝ)) * chartK3AuxF n p, -((1 + (n : ℝ)) / (n : ℝ)) * p.2.2 * chartK3AuxF n p)

/-- Definitional unfolding of `chartK3Field`. -/
theorem chartK3Field_def (n : ℕ) (p : ℝ × ℝ × ℝ) :
    chartK3Field n p = (p.1 * (p.2.1 ^ n - minWaveSpeed n - (1 / (n : ℝ)) * chartK3AuxF n p),
      (p.2.1 / (n : ℝ)) * chartK3AuxF n p,
      -((1 + (n : ℝ)) / (n : ℝ)) * p.2.2 * chartK3AuxF n p) := rfl

@[simp, grind =] theorem chartK3Field_apply (n : ℕ) (p : ℝ × ℝ × ℝ) :
    chartK3Field n p = (p.1 * (p.2.1 ^ n - minWaveSpeed n - (1 / (n : ℝ)) * chartK3AuxF n p),
      (p.2.1 / (n : ℝ)) * chartK3AuxF n p,
      -((1 + (n : ℝ)) / (n : ℝ)) * p.2.2 * chartK3AuxF n p) := rfl

/-- Line of equilibria $\ell_1^-(\varepsilon_1) = (1, c_{\min}, \varepsilon_1)$ in chart $K_1$. -/
noncomputable def equilLineK1Minus (n : ℕ) (ε₁ : ℝ) : ℝ × ℝ × ℝ := (1, minWaveSpeed n, ε₁)

/-- Definitional unfolding of `equilLineK1Minus`. -/
theorem equilLineK1Minus_def (n : ℕ) (ε₁ : ℝ) :
    equilLineK1Minus n ε₁ = (1, minWaveSpeed n, ε₁) := rfl

@[simp, grind =] theorem equilLineK1Minus_apply (n : ℕ) (ε₁ : ℝ) :
    equilLineK1Minus n ε₁ = (1, minWaveSpeed n, ε₁) := rfl

/-- Singular equilibrium $Q_1^- = (1, c_{\min}, 0)$ in chart $K_1$. -/
noncomputable def equilQ1Minus (n : ℕ) : ℝ × ℝ × ℝ := (1, minWaveSpeed n, 0)

/-- Definitional unfolding of `equilQ1Minus`. -/
theorem equilQ1Minus_def (n : ℕ) : equilQ1Minus n = (1, minWaveSpeed n, 0) := rfl

@[simp, grind =] theorem equilQ1Minus_apply (n : ℕ) : equilQ1Minus n = (1, minWaveSpeed n, 0) := rfl

/-- Resonant saddle equilibrium $P_1 = (0, c_{\min}, 0)$ on the blow-up sphere in chart $K_1$. -/
noncomputable def equilP1 (n : ℕ) : ℝ × ℝ × ℝ := (0, minWaveSpeed n, 0)

/-- Definitional unfolding of `equilP1`. -/
theorem equilP1_def (n : ℕ) : equilP1 n = (0, minWaveSpeed n, 0) := rfl

@[simp, grind =] theorem equilP1_apply (n : ℕ) : equilP1 n = (0, minWaveSpeed n, 0) := rfl

/-- Every point on $\ell_1^-$ is an equilibrium of `chartK1Field n`. -/
theorem chartK1Field_equilLineK1Minus (n : ℕ) (ε₁ : ℝ) :
    chartK1Field n (equilLineK1Minus n ε₁) = 0 := by
  ext
  · simp
  · simp only [chartK1Field_def, equilLineK1Minus_def, Prod.fst_zero, Prod.snd_zero, one_pow,
      one_mul, sub_self, mul_zero, sub_zero]; ring
  · simp

/-- $Q_1^- = (1, c_{\min}, 0)$ is an equilibrium of `chartK1Field n`. -/
theorem chartK1Field_equilQ1Minus (n : ℕ) : chartK1Field n (equilQ1Minus n) = 0 :=
  chartK1Field_equilLineK1Minus n 0

/-- $P_1 = (0, c_{\min}, 0)$ is an equilibrium of `chartK1Field n`. -/
theorem chartK1Field_equilP1 (n : ℕ) : chartK1Field n (equilP1 n) = 0 := by
  rcases n with _ | n
  · ext <;> simp
  · ext
    · simp
    · simp only [chartK1Field_def, equilP1_def, Prod.fst_zero, Prod.snd_zero,
        zero_pow (Nat.succ_ne_zero _), zero_pow (by omega : 1 + (n + 1) ≠ 0)]
      have hsq := one_add_mul_minWaveSpeed_sq (n + 1)
      push_cast at hsq ⊢; linarith
    · simp

/-- Line of equilibria $\ell_2^0(r_2) = (0, -r_2, r_2)$ in chart $K_2$. -/
def equilLineK2Zero (r₂ : ℝ) : ℝ × ℝ × ℝ := (0, -r₂, r₂)

/-- Definitional unfolding of `equilLineK2Zero`. -/
theorem equilLineK2Zero_def (r₂ : ℝ) : equilLineK2Zero r₂ = (0, -r₂, r₂) := rfl

@[simp, grind =] theorem equilLineK2Zero_apply (r₂ : ℝ) : equilLineK2Zero r₂ = (0, -r₂, r₂) := rfl

/-- Origin saddle equilibrium $Q_2^0 = (0, 0, 0)$ in chart $K_2$. -/
def equilQ2Zero : ℝ × ℝ × ℝ := (0, 0, 0)

/-- Definitional unfolding of `equilQ2Zero`. -/
theorem equilQ2Zero_def : equilQ2Zero = (0, 0, 0) := rfl

@[simp, grind =] theorem equilQ2Zero_apply : equilQ2Zero = (0, 0, 0) := rfl

private lemma zero_pow_mul_one_sub_zero_pow' (n : ℕ) : (0 : ℝ) ^ n * (1 - (0 : ℝ) ^ n) = 0 := by
  rcases n with _ | n <;> simp

/-- Every point on $\ell_2^0$ is an equilibrium of `chartK2Field n`. -/
theorem chartK2Field_equilLineK2Zero (n : ℕ) (r₂ : ℝ) :
    chartK2Field n (equilLineK2Zero r₂) = 0 := by
  have hzero : (0 : ℝ) ^ n * (1 - r₂ ^ n * (0 : ℝ) ^ n) = 0 := by rcases n with _ | n <;> simp
  have hpow : r₂ ^ (1 + n) * r₂ = r₂ ^ n * r₂ ^ 2 := by rw [add_comm 1 n, pow_add, pow_one]; ring
  ext
  · simp
  · simp only [chartK2Field_def, equilLineK2Zero_def, Prod.fst_zero, Prod.snd_zero, hzero, sub_zero]
    linarith [hpow]
  · simp

/-- $Q_2^0 = (0, 0, 0)$ is an equilibrium of `chartK2Field n`. -/
theorem chartK2Field_equilQ2Zero (n : ℕ) : chartK2Field n equilQ2Zero = 0 := by
  simpa using chartK2Field_equilLineK2Zero n 0

/-- Line of equilibria $\ell_3^+(\varepsilon_3) = (0, (1 + n)^{-1/(2n)}, \varepsilon_3)$. -/
noncomputable def equilLineK3Plus (n : ℕ) (ε₃ : ℝ) : ℝ × ℝ × ℝ :=
  (0, 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))), ε₃)

/-- Definitional unfolding of `equilLineK3Plus`. -/
theorem equilLineK3Plus_def (n : ℕ) (ε₃ : ℝ) :
    equilLineK3Plus n ε₃ = (0, 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))), ε₃) := rfl

@[simp, grind =] theorem equilLineK3Plus_apply (n : ℕ) (ε₃ : ℝ) :
    equilLineK3Plus n ε₃ = (0, 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))), ε₃) := rfl

/-- Singular leading-edge equilibrium $Q_3^+ = (0, (1 + n)^{-1/(2n)}, 0)$ in chart $K_3$. -/
noncomputable def equilQ3Plus (n : ℕ) : ℝ × ℝ × ℝ := (0, 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))), 0)

/-- Definitional unfolding of `equilQ3Plus`. -/
theorem equilQ3Plus_def (n : ℕ) :
    equilQ3Plus n = (0, 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))), 0) := rfl

@[simp, grind =] theorem equilQ3Plus_apply (n : ℕ) :
    equilQ3Plus n = (0, 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ))), 0) := rfl

/-- Resonant saddle equilibrium $P_3 = (0, 0, 0)$ at the origin of chart $K_3$. -/
def equilP3 : ℝ × ℝ × ℝ := (0, 0, 0)

/-- Definitional unfolding of `equilP3`. -/
theorem equilP3_def : equilP3 = (0, 0, 0) := rfl

@[simp, grind =] theorem equilP3_apply : equilP3 = (0, 0, 0) := rfl

/-- For $n \ge 1$, the $n$-th power of $(1 + n)^{-1/(2n)}$ equals `minWaveSpeed n`. -/
theorem equilK3Plus_r3_pow {n : ℕ} (hn : 1 ≤ n) :
    (1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ)))) ^ n = minWaveSpeed n := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : 1 / (2 * (n : ℝ)) * (n : ℝ) = 1 / 2 := by field_simp [hnr]
  rw [one_div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (one_add_natCast_pos' n).le,
    hexp, ← Real.sqrt_eq_rpow, minWaveSpeed_def]

/-- Every point on $\ell_3^+$ is an equilibrium of `chartK3Field n` for $n \ge 1$. -/
theorem chartK3Field_equilLineK3Plus {n : ℕ} (hn : 1 ≤ n) (ε₃ : ℝ) :
    chartK3Field n (equilLineK3Plus n ε₃) = 0 := by
  have hF : chartK3AuxF n (equilLineK3Plus n ε₃) = 0 := by
    let r₃ : ℝ := 1 / (1 + (n : ℝ)) ^ (1 / (2 * (n : ℝ)))
    have hrn : r₃ ^ n = minWaveSpeed n := equilK3Plus_r3_pow hn
    have hr1n : r₃ ^ (1 + n) = r₃ * minWaveSpeed n := by rw [pow_add, pow_one, hrn]
    have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
    rw [chartK3AuxF_def, equilLineK3Plus_def]
    change minWaveSpeed n - r₃ ^ n + minWaveSpeed n * r₃ * ε₃ -
        r₃ ^ (1 + n) * ε₃ - (0 : ℝ) ^ n * (1 - r₃ ^ n * (0 : ℝ) ^ n) = 0
    rw [hrn, hr1n, h0n]; ring
  rw [chartK3Field_def, hF]; ext <;> simp

/-- $Q_3^+ = (0, (1 + n)^{-1/(2n)}, 0)$ is an equilibrium of `chartK3Field n` for $n \ge 1$. -/
theorem chartK3Field_equilQ3Plus {n : ℕ} (hn : 1 ≤ n) :
    chartK3Field n (equilQ3Plus n) = 0 := chartK3Field_equilLineK3Plus hn 0

/-- $P_3 = (0, 0, 0)$ is an equilibrium of `chartK3Field n`. -/
theorem chartK3Field_equilP3 (n : ℕ) : chartK3Field n equilP3 = 0 := by ext <;> simp

/-! ### 4. Trajectory Pushforwards and Chart Transition Conjugacies -/

private lemma hasDerivWithinAt_fst {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {v : F × G} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f v s x) : HasDerivWithinAt (fun t ↦ (f t).1) v.1 s x := by
  simpa using hf.hasFDerivWithinAt.fst.hasDerivWithinAt

private lemma hasDerivWithinAt_snd {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {v : F × G} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f v s x) : HasDerivWithinAt (fun t ↦ (f t).2) v.2 s x := by
  simpa using hf.hasFDerivWithinAt.snd.hasDerivWithinAt

private lemma hasDerivWithinAt_triple {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {ξ : ℝ}
    (h : HasDerivWithinAt γ v s ξ) :
    HasDerivWithinAt (fun t ↦ (γ t).1) v.1 s ξ ∧
      HasDerivWithinAt (fun t ↦ (γ t).2.1) v.2.1 s ξ ∧
      HasDerivWithinAt (fun t ↦ (γ t).2.2) v.2.2 s ξ :=
  ⟨hasDerivWithinAt_fst h, hasDerivWithinAt_fst (hasDerivWithinAt_snd h),
    hasDerivWithinAt_snd (hasDerivWithinAt_snd h)⟩

private lemma hasDerivWithinAt_pow_of_mul {r : ℝ → ℝ} {A : ℝ} {s : Set ℝ} {ξ : ℝ}
    (hr : HasDerivWithinAt r (r ξ * A) s ξ) (m : ℕ) :
    HasDerivWithinAt (fun t ↦ r t ^ m) ((m : ℝ) * r ξ ^ m * A) s ξ := by
  convert hr.fun_pow m using 1
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

private lemma hasDerivWithinAt_rpow_of_mul {e : ℝ → ℝ} {B p : ℝ} {s : Set ℝ} {ξ : ℝ}
    (he_pos : 0 < e ξ) (he : HasDerivWithinAt e (e ξ * B) s ξ) :
    HasDerivWithinAt (fun t ↦ e t ^ p) (p * e ξ ^ p * B) s ξ := by
  convert he.rpow_const (Or.inl he_pos.ne') using 1
  have hmul : e ξ * e ξ ^ (p - 1) = e ξ ^ p := by
    calc
      e ξ * e ξ ^ (p - 1) = e ξ ^ (1 : ℝ) * e ξ ^ (p - 1) := by rw [Real.rpow_one]
      _ = e ξ ^ (1 + (p - 1)) := (Real.rpow_add he_pos 1 (p - 1)).symm
      _ = e ξ ^ p := by ring_nf
  calc
    p * e ξ ^ p * B = p * (e ξ * e ξ ^ (p - 1)) * B := by rw [hmul]
    _ = e ξ * B * p * e ξ ^ (p - 1) := by ring

private lemma hasDerivWithinAt_div_rpow_of_mul {f e : ℝ → ℝ} {f' B p : ℝ} {s : Set ℝ} {ξ : ℝ}
    (hf : HasDerivWithinAt f f' s ξ) (he_pos : 0 < e ξ)
    (he : HasDerivWithinAt e (e ξ * B) s ξ) :
    HasDerivWithinAt (fun t ↦ f t / e t ^ p) ((f' - p * f ξ * B) / e ξ ^ p) s ξ := by
  have hep_nz : e ξ ^ p ≠ 0 := (Real.rpow_pos_of_pos he_pos p).ne'
  convert hf.div (hasDerivWithinAt_rpow_of_mul he_pos he) hep_nz using 1
  field_simp [hep_nz]

private lemma hasDerivWithinAt_mul_rpow_of_mul {f e : ℝ → ℝ} {f' B p : ℝ} {s : Set ℝ} {ξ : ℝ}
    (hf : HasDerivWithinAt f f' s ξ) (he_pos : 0 < e ξ)
    (he : HasDerivWithinAt e (e ξ * B) s ξ) :
    HasDerivWithinAt (fun t ↦ f t * e t ^ p) ((f' + p * f ξ * B) * e ξ ^ p) s ξ := by
  convert hf.mul (hasDerivWithinAt_rpow_of_mul he_pos he) using 1; ring

/-- Every integral curve on $s \subseteq \mathbb{R}$ of `chartK1Field n` pushes forward under
`blowDownK1 n` to an integral curve on $s$ of `pertPhaseField n`. -/
theorem blowDownK1_isIntegralCurveOn {n : ℕ} {γ : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ chartK1Field n) s) :
    IsIntegralCurveOn (blowDownK1 n ∘ γ) (fun _ ↦ pertPhaseField n) s := by
  intro ξ hξ
  obtain ⟨hr, hw, he⟩ := hasDerivWithinAt_triple (hγ ξ hξ)
  rcases hγξ : γ ξ with ⟨r₁, w₁, ε₁⟩
  have hr_eq : HasDerivWithinAt (fun t ↦ (γ t).1)
      ((γ ξ).1 * (r₁ ^ n * w₁ - minWaveSpeed n)) s ξ := by simpa [hγξ, chartK1Field] using hr
  refine (hr_eq.prodMk (((hasDerivWithinAt_pow_of_mul hr_eq n).mul hw).prodMk
    ((hasDerivWithinAt_pow_of_mul hr_eq (1 + n)).mul he))).congr_deriv (Eq.symm ?_)
  rw [Function.comp_apply, hγξ]; ext
  · simp [blowDownK1]
  · simp only [blowDownK1, pertPhaseField_def, pertPhaseField2D_def, chartK1Field, pow_add,
      pow_one]; ring
  · simp only [pertPhaseField_def, chartK1Field]; push_cast; ring

/-- Global integral curves of `chartK1Field n` push forward under `blowDownK1 n` to
`pertPhaseField n`. -/
theorem blowDownK1_isIntegralCurve {n : ℕ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : IsIntegralCurve γ (fun _ ↦ chartK1Field n)) :
    IsIntegralCurve (blowDownK1 n ∘ γ) (fun _ ↦ pertPhaseField n) :=
  isIntegralCurveOn_univ.mp (blowDownK1_isIntegralCurveOn (isIntegralCurveOn_univ.mpr hγ))

/-- Integral curves on $s$ of `chartK2Field n` push forward under `blowDownK2 n` to
`pertPhaseField n`. -/
theorem blowDownK2_isIntegralCurveOn {n : ℕ} {γ : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ chartK2Field n) s) :
    IsIntegralCurveOn (blowDownK2 n ∘ γ) (fun _ ↦ pertPhaseField n) s := by
  intro ξ hξ
  obtain ⟨hu, hw, hr⟩ := hasDerivWithinAt_triple (hγ ξ hξ)
  rcases hγξ : γ ξ with ⟨u₂, w₂, r₂⟩
  have hr0 : HasDerivWithinAt (fun t ↦ (γ t).2.2) ((γ ξ).2.2 * 0) s ξ := by
    simpa [hγξ, chartK2Field] using hr
  refine ((hr.mul hu).prodMk (((hasDerivWithinAt_pow_of_mul hr0 n).mul hw).prodMk
    (hasDerivWithinAt_pow_of_mul hr0 (1 + n)))).congr_deriv (Eq.symm ?_)
  rw [Function.comp_apply, hγξ]; ext
  · simp only [blowDownK2, pertPhaseField_def, pertPhaseField2D_def, chartK2Field]; ring
  · simp only [blowDownK2, pertPhaseField_def, pertPhaseField2D_def, chartK2Field, pow_add,
      pow_one, mul_pow]; ring
  · simp

/-- Global integral curves of `chartK2Field n` push forward under `blowDownK2 n` to
`pertPhaseField n`. -/
theorem blowDownK2_isIntegralCurve {n : ℕ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : IsIntegralCurve γ (fun _ ↦ chartK2Field n)) :
    IsIntegralCurve (blowDownK2 n ∘ γ) (fun _ ↦ pertPhaseField n) :=
  isIntegralCurveOn_univ.mp (blowDownK2_isIntegralCurveOn (isIntegralCurveOn_univ.mpr hγ))

/-- For $n \ge 1$, integral curves on $s$ of `chartK3Field n` push forward under `blowDownK3 n` to
`pertPhaseField n`. -/
theorem blowDownK3_isIntegralCurveOn {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ × ℝ × ℝ}
    {s : Set ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ chartK3Field n) s) :
    IsIntegralCurveOn (blowDownK3 n ∘ γ) (fun _ ↦ pertPhaseField n) s := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro ξ hξ
  obtain ⟨hu, hr, he⟩ := hasDerivWithinAt_triple (hγ ξ hξ)
  rcases hγξ : γ ξ with ⟨u₃, r₃, ε₃⟩
  let F := chartK3AuxF n (u₃, r₃, ε₃)
  have hr_eq : HasDerivWithinAt (fun t ↦ (γ t).2.1) ((γ ξ).2.1 * ((1 / (n : ℝ)) * F)) s ξ := by
    convert hr using 1; simp only [hγξ, F, chartK3Field]; ring
  refine ((hr.mul hu).prodMk ((hasDerivWithinAt_pow_of_mul hr_eq n).prodMk
    ((hasDerivWithinAt_pow_of_mul hr_eq (1 + n)).mul he))).congr_deriv (Eq.symm ?_)
  rw [Function.comp_apply, hγξ]; ext
  · simp only [blowDownK3, pertPhaseField_def, pertPhaseField2D_def, chartK3Field]
    field_simp [hnr]; ring
  · simp only [F, blowDownK3, pertPhaseField_def, pertPhaseField2D_def, chartK3AuxF, pow_add,
      pow_one, mul_pow]; field_simp [hnr]; ring
  · simp only [F, pertPhaseField_def, chartK3Field]; push_cast; field_simp [hnr]; ring

/-- For $n \ge 1$, global integral curves of `chartK3Field n` push forward under `blowDownK3 n` to
`pertPhaseField n`. -/
theorem blowDownK3_isIntegralCurve {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : IsIntegralCurve γ (fun _ ↦ chartK3Field n)) :
    IsIntegralCurve (blowDownK3 n ∘ γ) (fun _ ↦ pertPhaseField n) :=
  isIntegralCurveOn_univ.mp (blowDownK3_isIntegralCurveOn hn (isIntegralCurveOn_univ.mpr hγ))

/-- Integral curves on $s$ of `chartK1Field n` in $\{\varepsilon_1 > 0\}$ push forward under
`transitionK12 n` to `chartK2Field n`. -/
theorem transitionK12_isIntegralCurveOn {n : ℕ} {γ : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ chartK1Field n) s) (hε : ∀ ξ ∈ s, 0 < (γ ξ).2.2) :
    IsIntegralCurveOn (transitionK12 n ∘ γ) (fun _ ↦ chartK2Field n) s := by
  have h1n : (1 + (n : ℝ)) ≠ 0 := (one_add_natCast_pos' n).ne'
  intro ξ hξ
  obtain ⟨hr, hw, he⟩ := hasDerivWithinAt_triple (hγ ξ hξ)
  have hε_pos_raw : 0 < (γ ξ).2.2 := hε ξ hξ
  rcases hγξ : γ ξ with ⟨r₁, w₁, ε₁⟩
  have hε_pos : 0 < ε₁ := by simpa [hγξ] using hε_pos_raw
  let α : ℝ := 1 / (1 + (n : ℝ))
  let β : ℝ := (n : ℝ) / (1 + (n : ℝ))
  let S : ℝ := r₁ ^ n * w₁ - minWaveSpeed n
  have he_mul : HasDerivWithinAt (fun t ↦ (γ t).2.2) ((γ ξ).2.2 * (-(1 + (n : ℝ)) * S)) s ξ := by
    convert he using 1; simp only [hγξ, S, chartK1Field]; ring
  have hc_pos : 0 < ε₁ ^ α := Real.rpow_pos_of_pos hε_pos α
  have hcb_pos : 0 < ε₁ ^ β := Real.rpow_pos_of_pos hε_pos β
  have hc_pow_n : (ε₁ ^ α) ^ n = ε₁ ^ β := rpow_inv_one_add_pow hε_pos.le n
  have hc_pow_1n : (ε₁ ^ α) ^ (1 + n) = ε₁ := rpow_inv_one_add_pow_one_add hε_pos.le n
  have hc_mul_cb : ε₁ ^ α * ε₁ ^ β = ε₁ := by
    rw [← Real.rpow_add hε_pos]
    have hsum : α + β = 1 := by dsimp only [α, β]; field_simp [h1n]
    rw [hsum, Real.rpow_one]
  refine ((hasDerivWithinAt_div_rpow_of_mul (p := α) (hasDerivWithinAt_const ξ s (1 : ℝ))
      hε_pos_raw he_mul).prodMk
    ((hasDerivWithinAt_div_rpow_of_mul (p := β) hw hε_pos_raw he_mul).prodMk
      (hasDerivWithinAt_mul_rpow_of_mul (p := α) hr hε_pos_raw he_mul))).congr_deriv (Eq.symm ?_)
  rw [Function.comp_apply, hγξ]; ext
  · simp only [transitionK12, chartK2Field]
    change (1 / ε₁ ^ α) * ((r₁ * ε₁ ^ α) ^ n * (w₁ / ε₁ ^ β) - minWaveSpeed n) =
      (0 - α * 1 * (-(1 + (n : ℝ)) * S)) / ε₁ ^ α
    rw [mul_pow, hc_pow_n]; dsimp only [α, S]; field_simp [hc_pos.ne', hcb_pos.ne', h1n]; ring
  · simp only [transitionK12, chartK2Field, chartK1Field]
    change minWaveSpeed n * (r₁ * ε₁ ^ α) +
        (minWaveSpeed n - (r₁ * ε₁ ^ α) ^ (1 + n)) * (w₁ / ε₁ ^ β) -
        (r₁ * ε₁ ^ α) ^ n * (w₁ / ε₁ ^ β) ^ 2 -
        (1 / ε₁ ^ α) ^ n * (1 - (r₁ * ε₁ ^ α) ^ n * (1 / ε₁ ^ α) ^ n) = _
    rw [mul_pow, mul_pow, one_div_pow, hc_pow_n, hc_pow_1n]
    have hrewrite : minWaveSpeed n * (r₁ * ε₁ ^ α) = minWaveSpeed n * r₁ * ε₁ / ε₁ ^ β := by
      rw [eq_div_iff hcb_pos.ne']
      calc
        minWaveSpeed n * (r₁ * ε₁ ^ α) * ε₁ ^ β
            = minWaveSpeed n * r₁ * (ε₁ ^ α * ε₁ ^ β) := by ring
        _ = minWaveSpeed n * r₁ * ε₁ := by rw [hc_mul_cb]
    rw [hrewrite]; dsimp only [β, S]; field_simp [hcb_pos.ne', h1n]; ring
  · simp only [chartK2Field, chartK1Field]; dsimp only [α, S]; field_simp [h1n]; ring

/-- Global integral curves of `chartK1Field n` in $\{\varepsilon_1 > 0\}$ push forward under
`transitionK12 n` to `chartK2Field n`. -/
theorem transitionK12_isIntegralCurve {n : ℕ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : IsIntegralCurve γ (fun _ ↦ chartK1Field n)) (hε : ∀ ξ : ℝ, 0 < (γ ξ).2.2) :
    IsIntegralCurve (transitionK12 n ∘ γ) (fun _ ↦ chartK2Field n) :=
  isIntegralCurveOn_univ.mp
    (transitionK12_isIntegralCurveOn (isIntegralCurveOn_univ.mpr hγ) fun ξ _ ↦ hε ξ)

/-- For $n \ge 1$, integral curves on $s$ of `chartK2Field n` in $\{w_2 > 0\}$ push forward under
`transitionK23 n` to `chartK3Field n`. -/
theorem transitionK23_isIntegralCurveOn {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ × ℝ × ℝ}
    {s : Set ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ chartK2Field n) s)
    (hw_pos : ∀ ξ ∈ s, 0 < (γ ξ).2.1) :
    IsIntegralCurveOn (transitionK23 n ∘ γ) (fun _ ↦ chartK3Field n) s := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro ξ hξ
  obtain ⟨hu, hw, hr⟩ := hasDerivWithinAt_triple (hγ ξ hξ)
  have hw2_pos_raw : 0 < (γ ξ).2.1 := hw_pos ξ hξ
  rcases hγξ : γ ξ with ⟨u₂, w₂, r₂⟩
  have hw2_pos : 0 < w₂ := by simpa [hγξ] using hw2_pos_raw
  let μ : ℝ := 1 / (n : ℝ)
  let F := chartK3AuxF n (transitionK23 n (u₂, w₂, r₂))
  have ha_pos : 0 < w₂ ^ μ := Real.rpow_pos_of_pos hw2_pos μ
  have ha_pow_n : (w₂ ^ μ) ^ n = w₂ := rpow_inv_nat_pow hw2_pos.le hn
  have ha1n_nz : ((γ ξ).2.1 ^ μ) ^ (1 + n) ≠ 0 := by
    simpa [hγξ] using pow_ne_zero (1 + n) ha_pos.ne'
  have hw_eq : HasDerivWithinAt (fun t ↦ (γ t).2.1) ((γ ξ).2.1 * F) s ξ := by
    convert hw using 1
    have ha_split : (w₂ ^ μ) ^ (1 + n) = (w₂ ^ μ) * w₂ := by rw [pow_add, pow_one, ha_pow_n]
    simp only [hγξ, F, transitionK23, chartK3AuxF, chartK2Field]
    change w₂ * (minWaveSpeed n - (r₂ * w₂ ^ μ) ^ n +
        minWaveSpeed n * (r₂ * w₂ ^ μ) * (1 / (w₂ ^ μ) ^ (1 + n)) -
        (r₂ * w₂ ^ μ) ^ (1 + n) * (1 / (w₂ ^ μ) ^ (1 + n)) -
        (u₂ / w₂ ^ μ) ^ n * (1 - (r₂ * w₂ ^ μ) ^ n * (u₂ / w₂ ^ μ) ^ n)) = _
    rw [mul_pow, mul_pow, div_pow, ha_pow_n, ha_split]
    field_simp [ha_pos.ne', hw2_pos.ne']; ring
  have ha_deriv : HasDerivWithinAt (fun t ↦ (γ t).2.1 ^ μ) (((γ ξ).2.1 ^ μ) * (μ * F)) s ξ := by
    convert hasDerivWithinAt_rpow_of_mul hw2_pos_raw hw_eq using 1; ring
  refine ((hasDerivWithinAt_div_rpow_of_mul (p := μ) hu hw2_pos_raw hw_eq).prodMk
    ((hasDerivWithinAt_mul_rpow_of_mul (p := μ) hr hw2_pos_raw hw_eq).prodMk
      ((hasDerivWithinAt_const ξ s (1 : ℝ)).div
        (hasDerivWithinAt_pow_of_mul ha_deriv (1 + n)) ha1n_nz))).congr_deriv (Eq.symm ?_)
  rw [Function.comp_apply, hγξ]; ext
  · simp only [transitionK23, chartK3Field, chartK2Field]
    change (u₂ / w₂ ^ μ) * ((r₂ * w₂ ^ μ) ^ n - minWaveSpeed n - (1 / (n : ℝ)) * F) = _
    rw [mul_pow, ha_pow_n]; dsimp only [μ, F]; field_simp [ha_pos.ne']
  · simp only [F, transitionK23, chartK3Field, chartK2Field]
    dsimp only [μ]; ring
  · simp only [transitionK23, chartK3Field]
    have ha1n_nz' : (w₂ ^ μ) ^ (1 + n) ≠ 0 := pow_ne_zero (1 + n) ha_pos.ne'
    change -((1 + (n : ℝ)) / (n : ℝ)) * (1 / (w₂ ^ μ) ^ (1 + n)) * F =
      (0 * (w₂ ^ μ) ^ (1 + n) - 1 * (((1 + n : ℕ) : ℝ) * (w₂ ^ μ) ^ (1 + n) * (μ * F))) /
        ((w₂ ^ μ) ^ (1 + n)) ^ 2
    push_cast; dsimp only [μ]; field_simp [ha1n_nz', hnr]; ring

/-- For $n \ge 1$, global integral curves of `chartK2Field n` in $\{w_2 > 0\}$ push forward under
`transitionK23 n` to `chartK3Field n`. -/
theorem transitionK23_isIntegralCurve {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : IsIntegralCurve γ (fun _ ↦ chartK2Field n)) (hw_pos : ∀ ξ : ℝ, 0 < (γ ξ).2.1) :
    IsIntegralCurve (transitionK23 n ∘ γ) (fun _ ↦ chartK3Field n) :=
  isIntegralCurveOn_univ.mp
    (transitionK23_isIntegralCurveOn hn (isIntegralCurveOn_univ.mpr hγ) fun ξ _ ↦ hw_pos ξ)

end Papers.arxiv_2608_23489
