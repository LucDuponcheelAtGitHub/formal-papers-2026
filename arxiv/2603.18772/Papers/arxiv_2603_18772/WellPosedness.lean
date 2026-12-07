module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On
   single-frequency asymptotics for the Maxwell-Bloch equations: mixed states",
   arXiv:2603.18772v5, https://arxiv.org/abs/2603.18772v5. Original paper copyright (c) 2026
   A. I. Komech, E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_18772.Equations

import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# A Priori Bounds, Global Well-Posedness, and Pure vs. Mixed Maxwell–Bloch States

Formalization of Appendices A and B of Komech and Kopylova, *On single-frequency asymptotics for
the Maxwell–Bloch equations: mixed states* (`arXiv:2603.18772`):

1. **A priori bounds (Appendix A)**: the quadratic Lyapunov function `lyapV`, equivalence constants
   `lyapA1`, `lyapA2`, dissipation/source constants `lyapB`, `lyapD`, differential inequality
   `lyapV_deriv_le`, uniform bounds `ab_norm_sq_le`, `phase_apriori_bound`, and the
   `(p, \gamma)`-uniform bound `lyap_ratio_bound_uniform` for $0 < \gamma \le \gamma_0$.
2. **Global well-posedness (Appendix A)**: radial clamping `normClamp`, truncated globally
   Lipschitz Bloch–Maxwell vector field `mbeBlochFieldTrunc`, global existence and uniqueness on
   `[0, \infty)` (`existsUnique_isBlochMBESol`, `mbeSolution`, `existsUnique_isMBEDensitySol`).
3. **Pure and mixed states (Appendix B)**: Hamiltonian `pureMBEHamiltonian`, pure-state
   Maxwell–Bloch equations `IsPureMBESol`, charge conservation `charge_const`, rank-one density
   projector `densityOfPure`, Schrödinger-to-von-Neumann reduction `densityOfPure_isMBEDensitySol`,
   and finite convex ensembles `pureEnsembleDensity` (`isMBEDensitySol_of_pureEnsemble`).

## Main declarations

- `MBEParams.lyapV`, `MBEParams.lyapV_lower`, `MBEParams.lyapV_upper`, `MBEParams.lyapV_deriv_le`.
- `IsBlochMBESol.ab_norm_sq_le`, `IsBlochMBESol.maxwell_norm_sq_le`,
  `IsMBEDensitySol.phase_apriori_bound`, `MBEParams.lyap_ratio_bound_uniform`.
- `mbeBlochField`, `eqOn_of_isBlochMBESol`, `existsUnique_isBlochMBESol`, `mbeSolution`,
  `existsUnique_isMBEDensitySol`.
- `pureMBEHamiltonian`, `MBEParams.pureCurrent`, `IsPureMBESol`, `IsPureMBESol.charge_const`,
  `densityOfPure`, `IsPureMBESol.eq_schrodinger_vec`,
  `IsPureMBESol.densityOfPure_isMBEDensitySol`, `pureEnsembleDensity`,
  `isMBEDensitySol_of_pureEnsemble`.

## Source correspondence

- Appendix A: `MBEParams.lyapV`, `MBEParams.lyapV_lower`, `MBEParams.lyapV_upper`,
  `MBEParams.lyapV_deriv_le`, `IsBlochMBESol.lyapV_le`, `IsBlochMBESol.ab_norm_sq_le`,
  `IsMBEDensitySol.phase_apriori_bound`, `existsUnique_isBlochMBESol`, `mbeSolution`,
  `existsUnique_isMBEDensitySol`.
- Appendix B: `pureMBEHamiltonian`, `MBEParams.pureCurrent`, `IsPureMBESol`,
  `IsPureMBESol.eq_schrodinger_form`, `IsPureMBESol.charge_const`, `densityOfPure`,
  `IsPureMBESol.eq_schrodinger_vec`, `IsPureMBESol.densityOfPure_isVonNeumannMBESol`,
  `IsPureMBESol.densityOfPure_isMBEDensitySol`, `pureEnsembleDensity`,
  `isMBEDensitySol_of_pureEnsemble`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexOrder Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_18772

private lemma eq_of_hasDerivWithinAt_zero_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) t) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : f t = f 0 := by
  have hle := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ ↦ by simp) (le_rfl : (0 : ℝ) ∈ Ici 0) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle

/-! ### 4. A Priori Bounds via Lyapunov Functional (Appendix A) -/

section AprioriBounds

namespace MBEParams

variable (P : MBEParams)

/-- Cross-term weight $\varepsilon$ in the quadratic Lyapunov functional. -/
noncomputable def lyapEps : ℝ :=
  P.gamma * P.Omega ^ 2 / (2 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma))

/-- Lower coercivity constant $a_1 = \frac{1}{4}\min(1, \Omega^2)$ for the quadratic Lyapunov
functional. -/
noncomputable def lyapA1 : ℝ := (1 / 4 : ℝ) * min 1 (P.Omega ^ 2)

/-- Upper coercivity constant $a_2 = \frac{3}{4}\max(1, \Omega^2)$ for the quadratic Lyapunov
functional. -/
noncomputable def lyapA2 : ℝ := (3 / 4 : ℝ) * max 1 (P.Omega ^ 2)

/-- Dimensionless decay constant $b > 0$ in the Lyapunov dissipation estimate. -/
noncomputable def lyapB : ℝ :=
  P.Omega ^ 2 / (6 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma))

/-- Source constant $d > 0$ in the Lyapunov dissipation estimate. -/
noncomputable def lyapD : ℝ := 2 * (P.c * P.omega) ^ 2 + 1

/-- Quadratic Lyapunov function $V(A, B) = \frac{1}{2}(B^2 + \Omega^2 A^2) + \varepsilon A B$. -/
noncomputable def lyapV (A B : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (B ^ 2 + P.Omega ^ 2 * A ^ 2) + P.lyapEps * A * B

lemma lyapEps_def : P.lyapEps =
    P.gamma * P.Omega ^ 2 / (2 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma)) := rfl
lemma lyapA1_def : P.lyapA1 = (1 / 4 : ℝ) * min 1 (P.Omega ^ 2) := rfl
lemma lyapA2_def : P.lyapA2 = (3 / 4 : ℝ) * max 1 (P.Omega ^ 2) := rfl
lemma lyapB_def : P.lyapB =
    P.Omega ^ 2 / (6 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma)) := rfl
lemma lyapD_def : P.lyapD = 2 * (P.c * P.omega) ^ 2 + 1 := rfl
lemma lyapV_def (A B : ℝ) : P.lyapV A B =
    (1 / 2 : ℝ) * (B ^ 2 + P.Omega ^ 2 * A ^ 2) + P.lyapEps * A * B := rfl

lemma lyapEps_pos : 0 < P.lyapEps := by
  have hden : 0 < 2 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma) := by
    nlinarith [P.Omega_pos, P.gamma_pos]
  exact div_pos (mul_pos P.gamma_pos (sq_pos_of_pos P.Omega_pos)) hden

lemma lyapA1_pos : 0 < P.lyapA1 :=
  mul_pos (by norm_num) (lt_min one_pos (sq_pos_of_pos P.Omega_pos))

lemma lyapA2_pos : 0 < P.lyapA2 :=
  mul_pos (by norm_num) (lt_max_of_lt_left one_pos)

lemma lyapB_pos : 0 < P.lyapB := by
  have hden : 0 < 6 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma) := by
    nlinarith [P.Omega_pos, P.gamma_pos]
  exact div_pos (sq_pos_of_pos P.Omega_pos) hden

lemma lyapD_pos : 0 < P.lyapD := by unfold lyapD; positivity

lemma lyapEps_le_half_Omega : P.lyapEps ≤ P.Omega / 2 := by
  unfold lyapEps
  have hden : 0 < 2 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma) := by
    nlinarith [P.Omega_pos, P.gamma_pos]
  rw [div_le_div_iff₀ hden two_pos]
  nlinarith [P.Omega_pos, P.gamma_pos, sq_nonneg P.Omega, sq_nonneg P.gamma]

lemma lyapEps_le_gamma : P.lyapEps ≤ P.gamma := by
  unfold lyapEps
  have hden : 0 < 2 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma) := by
    nlinarith [P.Omega_pos, P.gamma_pos]
  rw [div_le_iff₀ hden]
  nlinarith [P.Omega_pos, P.gamma_pos, sq_nonneg P.Omega, sq_nonneg P.gamma]

lemma lyapEps_bound : P.lyapEps * (1 + P.gamma ^ 2 / (2 * P.Omega ^ 2)) ≤ P.gamma / 2 := by
  unfold lyapEps
  have hden : 0 < 2 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma) := by
    nlinarith [P.Omega_pos, P.gamma_pos]
  have hO2 : 0 < 2 * P.Omega ^ 2 := mul_pos two_pos (sq_pos_of_pos P.Omega_pos)
  rw [show 1 + P.gamma ^ 2 / (2 * P.Omega ^ 2) =
      (2 * P.Omega ^ 2 + P.gamma ^ 2) / (2 * P.Omega ^ 2) by field_simp [P.Omega_pos.ne']]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden hO2) two_pos, ← sub_nonneg]
  have hfac : P.gamma * (2 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma) * (2 * P.Omega ^ 2)) -
      P.gamma * P.Omega ^ 2 * (2 * P.Omega ^ 2 + P.gamma ^ 2) * 2 =
      P.gamma * P.Omega ^ 2 * (2 * P.gamma ^ 2 + 4 * P.Omega * P.gamma) := by
    ring
  rw [hfac]
  exact mul_nonneg (mul_nonneg P.gamma_pos.le (sq_nonneg _))
    (by nlinarith [P.Omega_pos, P.gamma_pos])

lemma lyapEps_div_Omega_sq_le : P.lyapEps / P.Omega ^ 2 ≤ 1 / P.gamma := by
  unfold lyapEps
  have hden : 0 < 2 * (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma) := by
    nlinarith [P.Omega_pos, P.gamma_pos]
  rw [div_div, div_le_div_iff₀ (mul_pos hden (sq_pos_of_pos P.Omega_pos)) P.gamma_pos]
  nlinarith [sq_pos_of_pos P.Omega_pos, sq_pos_of_pos P.gamma_pos, mul_pos P.Omega_pos P.gamma_pos]

lemma gamma_mul_lyapB : P.gamma * P.lyapB = P.lyapEps / 3 := by
  unfold lyapB lyapEps
  have hden : P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma ≠ 0 := by
    have hpos : 0 < P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma := by
      nlinarith [P.Omega_pos, P.gamma_pos]
    exact hpos.ne'
  field_simp [hden]; ring

lemma lyapV_lower_quad (A B : ℝ) :
    (1 / 4 : ℝ) * (B ^ 2 + P.Omega ^ 2 * A ^ 2) ≤ P.lyapV A B := by
  have h1 : |P.lyapEps * A * B| ≤ (P.Omega / 2) * |A| * |B| := by
    rw [abs_mul, abs_mul, abs_of_pos P.lyapEps_pos]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right P.lyapEps_le_half_Omega (abs_nonneg A)) (abs_nonneg B)
  have h2 : (P.Omega / 2) * |A| * |B| ≤ (1 / 4 : ℝ) * (B ^ 2 + P.Omega ^ 2 * A ^ 2) := by
    have hsq : 0 ≤ (|B| - P.Omega * |A|) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at hsq
    linarith
  have h3 := (neg_le_abs (P.lyapEps * A * B)).trans (h1.trans h2)
  unfold lyapV; linarith

lemma lyapV_upper_quad (A B : ℝ) : P.lyapV A B ≤ (3 / 4 : ℝ) * (B ^ 2 + P.Omega ^ 2 * A ^ 2) := by
  have h1 : P.lyapEps * A * B ≤ (P.Omega / 2) * |A| * |B| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos P.lyapEps_pos]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right P.lyapEps_le_half_Omega (abs_nonneg A)) (abs_nonneg B)
  have h2 : (P.Omega / 2) * |A| * |B| ≤ (1 / 4 : ℝ) * (B ^ 2 + P.Omega ^ 2 * A ^ 2) := by
    have hsq : 0 ≤ (|B| - P.Omega * |A|) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at hsq
    linarith
  unfold lyapV; linarith

/-- Lower coercivity of the quadratic Lyapunov functional: $a_1 (A^2 + B^2) \le V(A, B)$. -/
theorem lyapV_lower (A B : ℝ) : P.lyapA1 * (A ^ 2 + B ^ 2) ≤ P.lyapV A B := by
  have hmin : min 1 (P.Omega ^ 2) * (A ^ 2 + B ^ 2) ≤ B ^ 2 + P.Omega ^ 2 * A ^ 2 := by
    nlinarith [min_le_left 1 (P.Omega ^ 2), min_le_right 1 (P.Omega ^ 2), sq_nonneg A, sq_nonneg B]
  unfold lyapA1; linarith [P.lyapV_lower_quad A B]

/-- Upper coercivity of the quadratic Lyapunov functional: $V(A, B) \le a_2 (A^2 + B^2)$. -/
theorem lyapV_upper (A B : ℝ) : P.lyapV A B ≤ P.lyapA2 * (A ^ 2 + B ^ 2) := by
  have hmax : B ^ 2 + P.Omega ^ 2 * A ^ 2 ≤ max 1 (P.Omega ^ 2) * (A ^ 2 + B ^ 2) := by
    nlinarith [le_max_left 1 (P.Omega ^ 2), le_max_right 1 (P.Omega ^ 2), sq_nonneg A, sq_nonneg B]
  unfold lyapA2; linarith [P.lyapV_upper_quad A B]

lemma lyapV_nonneg (A B : ℝ) : 0 ≤ P.lyapV A B :=
  (mul_nonneg P.lyapA1_pos.le (by positivity)).trans (P.lyapV_lower A B)

/-- Differential Lyapunov inequality: for any Maxwell pair $(A, B)$ with forcing
$|f| \le R |c \varkappa|$, $\dot V(t) \le -\gamma b V(t) + (R^2 d) p^2 / \gamma$. -/
theorem lyapV_deriv_le {A B : ℝ → ℝ} {s : Set ℝ} {t f R : ℝ}
    (hA : HasDerivWithinAt A (B t) s t)
    (hB : HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t + f) s t)
    (hf : |f| ≤ R * |P.c * P.kappa|) :
    ∃ V' : ℝ, HasDerivWithinAt (fun u ↦ P.lyapV (A u) (B u)) V' s t ∧
      V' ≤ -P.gamma * P.lyapB * P.lyapV (A t) (B t) + R ^ 2 * P.lyapD * P.p ^ 2 / P.gamma := by
  have hO := P.Omega_pos
  have hG := P.gamma_pos
  have hB2 := HasDerivWithinAt.fun_pow hB 2
  have hA2 := HasDerivWithinAt.fun_pow hA 2
  have hAB := hA.fun_mul hB
  have hderiv : HasDerivWithinAt (fun u ↦ P.lyapV (A u) (B u))
      ((1 / 2 : ℝ) * (2 * B t ^ 1 * (-P.Omega ^ 2 * A t - P.gamma * B t + f) +
        P.Omega ^ 2 * (2 * A t ^ 1 * B t)) +
        P.lyapEps * (B t * B t + A t * (-P.Omega ^ 2 * A t - P.gamma * B t + f))) s t := by
    simpa only [lyapV, Nat.add_one_sub_one, mul_assoc] using
      (((hB2.fun_add (hA2.const_mul (P.Omega ^ 2))).const_mul (1 / 2 : ℝ)).fun_add
        ((hAB.const_mul P.lyapEps))).congr_deriv (by ring)
  refine ⟨_, hderiv, ?_⟩
  have hV'_eq :
      (1 / 2 : ℝ) * (2 * B t ^ 1 * (-P.Omega ^ 2 * A t - P.gamma * B t + f) +
        P.Omega ^ 2 * (2 * A t ^ 1 * B t)) +
        P.lyapEps * (B t * B t + A t * (-P.Omega ^ 2 * A t - P.gamma * B t + f)) =
      -(P.gamma - P.lyapEps) * B t ^ 2 - P.lyapEps * P.gamma * A t * B t -
        P.lyapEps * P.Omega ^ 2 * A t ^ 2 + B t * f + P.lyapEps * A t * f := by ring
  have hcross : -(P.lyapEps * P.gamma * A t * B t) ≤
      (P.lyapEps * P.Omega ^ 2 / 2) * A t ^ 2 +
        (P.lyapEps * P.gamma ^ 2 / (2 * P.Omega ^ 2)) * B t ^ 2 := by
    have hO2 : 0 < 2 * P.Omega ^ 2 := by positivity
    have hq : -(P.gamma * A t * B t) ≤
        (P.Omega ^ 2 / 2) * A t ^ 2 + (P.gamma ^ 2 / (2 * P.Omega ^ 2)) * B t ^ 2 := by
      rw [← sub_nonneg]
      have hsq : (P.Omega ^ 2 / 2) * A t ^ 2 + (P.gamma ^ 2 / (2 * P.Omega ^ 2)) * B t ^ 2 -
          -(P.gamma * A t * B t) = (P.Omega ^ 2 * A t + P.gamma * B t) ^ 2 / (2 * P.Omega ^ 2) := by
        field_simp [P.Omega_pos.ne']; ring
      rw [hsq]; exact div_nonneg (sq_nonneg _) hO2.le
    calc -(P.lyapEps * P.gamma * A t * B t) = P.lyapEps * (-(P.gamma * A t * B t)) := by ring
      _ ≤ P.lyapEps * ((P.Omega ^ 2 / 2) * A t ^ 2 +
            (P.gamma ^ 2 / (2 * P.Omega ^ 2)) * B t ^ 2) :=
          mul_le_mul_of_nonneg_left hq P.lyapEps_pos.le
      _ = (P.lyapEps * P.Omega ^ 2 / 2) * A t ^ 2 +
            (P.lyapEps * P.gamma ^ 2 / (2 * P.Omega ^ 2)) * B t ^ 2 := by ring
  have hBf : B t * f ≤ (P.gamma / 4) * B t ^ 2 + (1 / P.gamma) * f ^ 2 := by
    rw [← sub_nonneg]
    have hsq : (P.gamma / 4) * B t ^ 2 + (1 / P.gamma) * f ^ 2 - B t * f =
        (P.gamma * B t - 2 * f) ^ 2 / (4 * P.gamma) := by
      field_simp [P.gamma_pos.ne']; ring
    rw [hsq]; exact div_nonneg (sq_nonneg _) (by positivity)
  have hAf : P.lyapEps * A t * f ≤
      (P.lyapEps * P.Omega ^ 2 / 4) * A t ^ 2 + (P.lyapEps / P.Omega ^ 2) * f ^ 2 := by
    have h0 : A t * f ≤ (P.Omega ^ 2 / 4) * A t ^ 2 + (1 / P.Omega ^ 2) * f ^ 2 := by
      rw [← sub_nonneg]
      have hsq : (P.Omega ^ 2 / 4) * A t ^ 2 + (1 / P.Omega ^ 2) * f ^ 2 - A t * f =
          (P.Omega ^ 2 * A t - 2 * f) ^ 2 / (4 * P.Omega ^ 2) := by
        field_simp [P.Omega_pos.ne']; ring
      rw [hsq]; exact div_nonneg (sq_nonneg _) (by positivity)
    calc P.lyapEps * A t * f = P.lyapEps * (A t * f) := by ring
      _ ≤ P.lyapEps * ((P.Omega ^ 2 / 4) * A t ^ 2 + (1 / P.Omega ^ 2) * f ^ 2) :=
          mul_le_mul_of_nonneg_left h0 P.lyapEps_pos.le
      _ = (P.lyapEps * P.Omega ^ 2 / 4) * A t ^ 2 + (P.lyapEps / P.Omega ^ 2) * f ^ 2 := by ring
  have hcoeffB :
      P.gamma / 2 ≤ P.gamma - P.lyapEps - P.lyapEps * P.gamma ^ 2 / (2 * P.Omega ^ 2) := by
    have hb := P.lyapEps_bound
    rw [mul_add, mul_one, mul_div_assoc'] at hb
    linarith
  have hf2 : f ^ 2 ≤ R ^ 2 * (P.c * P.omega) ^ 2 * P.p ^ 2 := by
    have hsq : f ^ 2 ≤ (R * |P.c * P.kappa|) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (abs_le.mp hf).1 (abs_le.mp hf).2
    calc f ^ 2 ≤ (R * |P.c * P.kappa|) ^ 2 := hsq
      _ = R ^ 2 * (P.c * (P.p * P.omega)) ^ 2 := by rw [mul_pow, sq_abs, P.kappa_def]
      _ = R ^ 2 * (P.c * P.omega) ^ 2 * P.p ^ 2 := by ring
  have hf_bound : (1 / P.gamma + P.lyapEps / P.Omega ^ 2) * f ^ 2 ≤
      R ^ 2 * P.lyapD * P.p ^ 2 / P.gamma := by
    have hsum : 1 / P.gamma + P.lyapEps / P.Omega ^ 2 ≤ 2 / P.gamma := by
      have h12 : 1 / P.gamma + 1 / P.gamma = 2 / P.gamma := by ring
      linarith [P.lyapEps_div_Omega_sq_le]
    have hg0 : 0 ≤ 2 / P.gamma := div_nonneg zero_le_two P.gamma_pos.le
    have h1 : (1 / P.gamma + P.lyapEps / P.Omega ^ 2) * f ^ 2 ≤ (2 / P.gamma) * f ^ 2 :=
      mul_le_mul_of_nonneg_right hsum (sq_nonneg f)
    have h2 : (2 / P.gamma) * f ^ 2 ≤ (2 / P.gamma) * (R ^ 2 * (P.c * P.omega) ^ 2 * P.p ^ 2) :=
      mul_le_mul_of_nonneg_left hf2 hg0
    have h3 : (2 / P.gamma) * (R ^ 2 * (P.c * P.omega) ^ 2 * P.p ^ 2) =
        R ^ 2 * (2 * (P.c * P.omega) ^ 2) * P.p ^ 2 / P.gamma := by ring
    have h4 : R ^ 2 * (2 * (P.c * P.omega) ^ 2) * P.p ^ 2 / P.gamma ≤
        R ^ 2 * P.lyapD * P.p ^ 2 / P.gamma := by
      refine div_le_div_of_nonneg_right ?_ P.gamma_pos.le
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg P.p)
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
      unfold lyapD; linarith
    exact h1.trans (h2.trans (h3.le.trans h4))
  have hquad : -(P.gamma / 4) * B t ^ 2 - (P.lyapEps * P.Omega ^ 2 / 4) * A t ^ 2 ≤
      -P.gamma * P.lyapB * P.lyapV (A t) (B t) := by
    have hE : -(P.gamma / 4) * B t ^ 2 ≤ -(P.lyapEps / 4) * B t ^ 2 := by
      nlinarith [P.lyapEps_le_gamma, sq_nonneg (B t)]
    have hup := P.lyapV_upper_quad (A t) (B t)
    have h3 : -(P.lyapEps / 4) * (B t ^ 2 + P.Omega ^ 2 * A t ^ 2) ≤
        -(P.lyapEps / 3) * P.lyapV (A t) (B t) := by
      nlinarith [P.lyapEps_pos]
    rw [show -P.gamma * P.lyapB = -(P.lyapEps / 3) by rw [← P.gamma_mul_lyapB]; ring]
    linarith
  have hBsq : -(P.gamma - P.lyapEps) * B t ^ 2 + (P.lyapEps * P.gamma ^ 2 / (2 * P.Omega ^ 2)) *
      B t ^ 2 + (P.gamma / 4) * B t ^ 2 ≤ -(P.gamma / 4) * B t ^ 2 := by
    nlinarith [sq_nonneg (B t)]
  rw [hV'_eq]; linarith

/-- Global Lyapunov bound: for any continuous $(A, B)$ solving the Maxwell ODE on
$[0, \infty)$ with forcing $|f(t)| \le R |c\varkappa|$,
$V(A(t), B(t)) \le V(A(0), B(0)) + R^2 \frac{d}{b} r^2$. -/
theorem lyapV_le_of_deriv_le {A B f : ℝ → ℝ} {R : ℝ}
    (hA_cont : ContinuousOn A (Ici 0)) (hB_cont : ContinuousOn B (Ici 0))
    (hA : ∀ t ∈ Ici 0, HasDerivWithinAt A (B t) (Ici 0) t)
    (hB : ∀ t ∈ Ici 0, HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t + f t) (Ici 0) t)
    (hf : ∀ t ∈ Ici 0, |f t| ≤ R * |P.c * P.kappa|) {t : ℝ} (ht : t ∈ Ici 0) :
    P.lyapV (A t) (B t) ≤ P.lyapV (A 0) (B 0) + R ^ 2 * (P.lyapD / P.lyapB) * P.ratio ^ 2 := by
  let V : ℝ → ℝ := fun s ↦ P.lyapV (A s) (B s)
  let μ : ℝ := P.gamma * P.lyapB
  let c_aff : ℝ := R ^ 2 * P.lyapD * P.p ^ 2 / P.gamma
  have hμ : 0 < μ := mul_pos P.gamma_pos P.lyapB_pos
  have hV_cont : ContinuousOn V (Ici 0) :=
    (continuousOn_const.mul ((hB_cont.pow 2).add (continuousOn_const.mul (hA_cont.pow 2)))).add
      ((continuousOn_const.mul hA_cont).mul hB_cont)
  have hderiv : ∀ s ∈ Ici 0, ∃ V' : ℝ, HasDerivWithinAt V V' (Ici s) s ∧ V' ≤ -μ * V s + c_aff :=
    fun s hs ↦ by
      obtain ⟨V', hVd, hle⟩ := P.lyapV_deriv_le (hA s hs) (hB s hs) (hf s hs)
      exact ⟨V', hVd.mono (Ici_subset_Ici.mpr hs), by simpa [V, μ, c_aff] using hle⟩
  have hderiv' : ∀ s : ℝ, ∃ V' : ℝ,
      s ∈ Ici 0 → HasDerivWithinAt V V' (Ici s) s ∧ V' ≤ -μ * V s + c_aff := fun s ↦
    if hs : s ∈ Ici 0 then ⟨(hderiv s hs).choose, fun _ ↦ (hderiv s hs).choose_spec⟩
    else ⟨0, fun h ↦ absurd h hs⟩
  choose g' hg' using hderiv'
  have hcmp := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ hV_cont
    (fun s hs ↦ (hg' s hs).1) (fun s hs ↦ (hg' s hs).2) ht
  have hexp_le : Real.exp (-μ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) ht)
  have hexp_nonneg : 0 ≤ Real.exp (-μ * t) := (Real.exp_pos _).le
  have hc_div : c_aff / μ = R ^ 2 * (P.lyapD / P.lyapB) * P.ratio ^ 2 := by
    simp only [c_aff, μ, MBEParams.ratio_def]
    field_simp [P.gamma_pos.ne', P.lyapB_pos.ne']
  have hc_nonneg : 0 ≤ c_aff / μ := by
    rw [hc_div]; exact mul_nonneg (mul_nonneg (sq_nonneg R) (div_pos P.lyapD_pos P.lyapB_pos).le)
      (sq_nonneg _)
  have h1 : V 0 * Real.exp (-μ * t) ≤ V 0 :=
    mul_le_of_le_one_right (P.lyapV_nonneg (A 0) (B 0)) hexp_le
  have h2 : (c_aff / μ) * (1 - Real.exp (-μ * t)) ≤ c_aff / μ :=
    mul_le_of_le_one_right hc_nonneg (by linarith)
  linarith [hcmp, hc_div]

/-- Uniform bound on $d / b$ when $0 < \gamma \le \gamma_0$. -/
theorem lyap_ratio_bound_uniform {gamma0 : ℝ} (hg : P.gamma ≤ gamma0) :
    P.lyapD / P.lyapB ≤
      (2 * (P.c * P.omega) ^ 2 + 1) * 6 * (P.Omega ^ 2 + gamma0 ^ 2 + P.Omega * gamma0) /
        P.Omega ^ 2 := by
  have h1 : P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma ≤
      P.Omega ^ 2 + gamma0 ^ 2 + P.Omega * gamma0 := by
    have hsq : P.gamma ^ 2 ≤ gamma0 ^ 2 := by nlinarith [P.gamma_pos]
    nlinarith [P.Omega_pos]
  rw [show P.lyapD / P.lyapB = (2 * (P.c * P.omega) ^ 2 + 1) * 6 *
      (P.Omega ^ 2 + P.gamma ^ 2 + P.Omega * P.gamma) / P.Omega ^ 2 by
    unfold lyapD lyapB; field_simp [P.Omega_pos.ne']]
  gcongr

end MBEParams

/-- Global Lyapunov bound for `IsBlochMBESol`: if $S(0) \in \mathbb{B}$,
then $V(A(t), B(t)) \le V(A(0), B(0)) + (d / b) r^2$. -/
theorem IsBlochMBESol.lyapV_le {P : MBEParams} {Ae : ℝ → ℝ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsBlochMBESol P Ae M S)
    (hS0 : S 0 ∈ blochBall) {t : ℝ} (ht : t ∈ Ici 0) :
    P.lyapV (MBEParams.maxwellA (M t)) (P.maxwellB (M t)) ≤
      P.lyapV (MBEParams.maxwellA (M 0)) (P.maxwellB (M 0)) +
        (P.lyapD / P.lyapB) * P.ratio ^ 2 := by
  let A : ℝ → ℝ := fun u ↦ MBEParams.maxwellA (M u)
  let B : ℝ → ℝ := fun u ↦ P.maxwellB (M u)
  have hM : (fun u ↦ P.maxwellAmp (A u) (B u)) = M :=
    funext fun u ↦ P.maxwellAmp_maxwellA_maxwellB (M u)
  have hab := (isBlochMBESol_iff_ab P Ae A B S).mp (hM ▸ h)
  have hf : ∀ u ∈ Ici 0, |P.c * (P.kappa * S u 1)| ≤ 1 * |P.c * P.kappa| := fun u hu ↦ by
    have hSu : |S u 1| ≤ 1 := (PiLp.norm_apply_le (S u) 1).trans (h.mem_blochBall_of_initial hS0 hu)
    calc |P.c * (P.kappa * S u 1)| = |P.c * P.kappa| * |S u 1| := by rw [← mul_assoc, abs_mul]
      _ ≤ |P.c * P.kappa| * 1 := mul_le_mul_of_nonneg_left hSu (abs_nonneg _)
      _ = 1 * |P.c * P.kappa| := by ring
  simpa only [one_pow, one_mul] using
    P.lyapV_le_of_deriv_le hab.1 hab.2.1 (fun u hu ↦ (hab.2.2.2 u hu).1)
      (fun u hu ↦ (hab.2.2.2 u hu).2.1) hf ht

/-- Global a priori bound on $A(t)^2 + B(t)^2$ for `IsBlochMBESol`. -/
theorem IsBlochMBESol.ab_norm_sq_le {P : MBEParams} {Ae : ℝ → ℝ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsBlochMBESol P Ae M S)
    {t : ℝ} (ht : t ∈ Ici 0) :
    MBEParams.maxwellA (M t) ^ 2 + P.maxwellB (M t) ^ 2 ≤
      (P.lyapA2 * (MBEParams.maxwellA (M 0) ^ 2 + P.maxwellB (M 0) ^ 2) +
        ‖S 0‖ ^ 2 * (P.lyapD / P.lyapB) * P.ratio ^ 2) / P.lyapA1 := by
  let A : ℝ → ℝ := fun u ↦ MBEParams.maxwellA (M u)
  let B : ℝ → ℝ := fun u ↦ P.maxwellB (M u)
  have hM : (fun u ↦ P.maxwellAmp (A u) (B u)) = M :=
    funext fun u ↦ P.maxwellAmp_maxwellA_maxwellB (M u)
  have hab := (isBlochMBESol_iff_ab P Ae A B S).mp (hM ▸ h)
  have hf : ∀ u ∈ Ici 0, |P.c * (P.kappa * S u 1)| ≤ ‖S 0‖ * |P.c * P.kappa| := fun u hu ↦ by
    have hSu : |S u 1| ≤ ‖S 0‖ := (PiLp.norm_apply_le (S u) 1).trans (le_of_eq (h.norm_S_const hu))
    calc |P.c * (P.kappa * S u 1)| = |P.c * P.kappa| * |S u 1| := by rw [← mul_assoc, abs_mul]
      _ ≤ |P.c * P.kappa| * ‖S 0‖ := mul_le_mul_of_nonneg_left hSu (abs_nonneg _)
      _ = ‖S 0‖ * |P.c * P.kappa| := mul_comm _ _
  have hV := P.lyapV_le_of_deriv_le hab.1 hab.2.1 (fun u hu ↦ (hab.2.2.2 u hu).1)
    (fun u hu ↦ (hab.2.2.2 u hu).2.1) hf ht
  rw [le_div_iff₀ P.lyapA1_pos, mul_comm _ P.lyapA1]
  exact (P.lyapV_lower (A t) (B t)).trans
    (hV.trans (add_le_add (P.lyapV_upper (A 0) (B 0)) le_rfl))

/-- Global a priori bound on `‖M t‖^2` for `IsBlochMBESol`. -/
theorem IsBlochMBESol.maxwell_norm_sq_le {P : MBEParams} {Ae : ℝ → ℝ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsBlochMBESol P Ae M S) {t : ℝ} (ht : t ∈ Ici 0) :
    ‖M t‖ ^ 2 ≤ max 1 (1 / P.Omega ^ 2) *
      ((P.lyapA2 * (MBEParams.maxwellA (M 0) ^ 2 + P.maxwellB (M 0) ^ 2) +
        ‖S 0‖ ^ 2 * (P.lyapD / P.lyapB) * P.ratio ^ 2) / P.lyapA1) := by
  have hnorm : ‖M t‖ ^ 2 = MBEParams.maxwellA (M t) ^ 2 + (P.maxwellB (M t) / P.Omega) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, MBEParams.maxwellA_apply, MBEParams.maxwellB_apply,
      mul_div_cancel_left₀ _ P.Omega_pos.ne', sq, sq]
  have h1 : MBEParams.maxwellA (M t) ^ 2 + (P.maxwellB (M t) / P.Omega) ^ 2 ≤
      max 1 (1 / P.Omega ^ 2) * (MBEParams.maxwellA (M t) ^ 2 + P.maxwellB (M t) ^ 2) := by
    rw [div_pow, div_eq_mul_inv, one_div]
    nlinarith [le_max_left 1 (P.Omega ^ 2)⁻¹, le_max_right 1 (P.Omega ^ 2)⁻¹,
      sq_nonneg (MBEParams.maxwellA (M t)), sq_nonneg (P.maxwellB (M t))]
  rw [hnorm]
  exact h1.trans (mul_le_mul_of_nonneg_left (h.ab_norm_sq_le ht) (by positivity))

/-- Global phase-space a priori bound for `IsMBEDensitySol`:
`|A(t)|^2 + |B(t)|^2` and `‖S(t)‖ ≤ 1` remain uniformly bounded for all `t ≥ 0`. -/
theorem IsMBEDensitySol.phase_apriori_bound {P : MBEParams} {omega1 : ℝ} {Ae A B : ℝ → ℝ}
    {ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsMBEDensitySol P omega1 Ae A B ρ)
    {t : ℝ} (ht : t ∈ Ici 0) :
    A t ^ 2 + B t ^ 2 ≤
        (P.lyapA2 * (A 0 ^ 2 + B 0 ^ 2) + (P.lyapD / P.lyapB) * P.ratio ^ 2) / P.lyapA1 ∧
      ‖blochOfDensityMatrix (ρ t)‖ ≤ 1 := by
  obtain ⟨hBloch, hBall, _⟩ := h.to_isBlochMBESol
  refine ⟨?_, hBall t ht⟩
  have hS0 : ‖blochOfDensityMatrix (ρ 0)‖ ≤ 1 := hBall 0 le_rfl
  have hab := hBloch.ab_norm_sq_le ht
  simp only [MBEParams.maxwellA_apply, MBEParams.maxwellAmp_re,
    MBEParams.maxwellB_maxwellAmp] at hab
  refine hab.trans (div_le_div_of_nonneg_right ?_ P.lyapA1_pos.le)
  have hsq : ‖blochOfDensityMatrix (ρ 0)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (blochOfDensityMatrix (ρ 0))]
  have hconst : 0 ≤ (P.lyapD / P.lyapB) * P.ratio ^ 2 :=
    mul_nonneg (div_pos P.lyapD_pos P.lyapB_pos).le (sq_nonneg _)
  nlinarith

end AprioriBounds

/-! ### 5. Global Well-Posedness on `[0, ∞)` (Appendix A) -/

section WellPosedness

/-- Radial clamping onto the closed ball of radius `max R 0` in any normed space. -/
noncomputable def normClamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

lemma normClamp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : normClamp R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := rfl

lemma norm_normClamp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖normClamp R x‖ ≤ R := by
  unfold normClamp; split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := hR.trans_lt (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

lemma normClamp_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : normClamp R x = x := by simp [normClamp, hx]

lemma norm_normClamp_sub_normClamp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x y : E) : ‖normClamp R x - normClamp R y‖ ≤ 2 * ‖x - y‖ := by
  have hcase : ∀ a b : E, ‖a‖ ≤ R → R < ‖b‖ →
      ‖a - (R / ‖b‖) • b‖ ≤ 2 * ‖a - b‖ := fun a b ha hb ↦ by
    have hbpos : 0 < ‖b‖ := hR.trans_lt hb
    have hsplit : a - (R / ‖b‖) • b = (R / ‖b‖) • (a - b) + (1 - R / ‖b‖) • a := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    have h1 : 0 ≤ 1 - R / ‖b‖ := sub_nonneg.mpr ((div_le_one hbpos).mpr hb.le)
    have hbd : ‖a - (R / ‖b‖) • b‖ ≤ (R / ‖b‖) * ‖a - b‖ + (1 - R / ‖b‖) * ‖a‖ := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hRle : R / ‖b‖ ≤ 1 := (div_le_one hbpos).mpr hb.le
    have hdiff : (1 - R / ‖b‖) * ‖a‖ ≤ ‖b‖ - ‖a‖ := by
      calc (1 - R / ‖b‖) * ‖a‖ ≤ (1 - R / ‖b‖) * R := mul_le_mul_of_nonneg_left ha h1
        _ ≤ (1 - R / ‖b‖) * ‖b‖ := mul_le_mul_of_nonneg_left hb.le h1
        _ = ‖b‖ - R := by field_simp [hbpos.ne']
        _ ≤ ‖b‖ - ‖a‖ := sub_le_sub_left ha _
    have hab : ‖b‖ - ‖a‖ ≤ ‖a - b‖ := by
      simpa only [norm_sub_rev] using (norm_sub_norm_le b a)
    linarith [mul_le_mul_of_nonneg_right hRle (norm_nonneg (a - b))]
  unfold normClamp; split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · exact hcase x y hx (lt_of_not_ge hy)
  · rw [norm_sub_rev, norm_sub_rev x y]; exact hcase y x hy (lt_of_not_ge hx)
  · have hxpos : 0 < ‖x‖ := hR.trans_lt (lt_of_not_ge hx)
    have hypos : 0 < ‖y‖ := hR.trans_lt (lt_of_not_ge hy)
    have hsplit : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • ((x - y) + ((‖y‖ - ‖x‖) / ‖y‖) • y) := by
      rw [smul_add, smul_smul,
        show R / ‖x‖ * ((‖y‖ - ‖x‖) / ‖y‖) = R / ‖x‖ - R / ‖y‖ by
          field_simp [hxpos.ne', hypos.ne'],
        sub_smul, smul_sub]
      abel
    rw [hsplit, norm_smul, Real.norm_of_nonneg (div_nonneg hR hxpos.le)]
    have htri : ‖(x - y) + ((‖y‖ - ‖x‖) / ‖y‖) • y‖ ≤ 2 * ‖x - y‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_div, Real.norm_of_nonneg hypos.le, Real.norm_eq_abs,
        div_mul_cancel₀ _ hypos.ne']
      linarith [abs_norm_sub_norm_le y x, show ‖y - x‖ = ‖x - y‖ from norm_sub_rev y x]
    calc (R / ‖x‖) * ‖(x - y) + ((‖y‖ - ‖x‖) / ‖y‖) • y‖
        ≤ 1 * (2 * ‖x - y‖) := mul_le_mul ((div_le_one hxpos).mpr (le_of_not_ge hx)) htri
          (norm_nonneg _) zero_le_one
      _ = 2 * ‖x - y‖ := one_mul _

/-- Full Complex–Bloch vector field on `ℂ × EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mbeBlochField (P : MBEParams) (Ae : ℝ → ℝ) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (-Complex.I * (P.Omega : ℂ) * X.1 - Complex.I * (P.gamma : ℂ) * ((X.1).im : ℂ) +
      Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((X.2 1 : ℝ) : ℂ) / (P.Omega : ℂ),
    euclidCross (thetaVec P (P.couplingAmp X.1.re (Ae t))) X.2)

/-- Truncated Complex–Bloch vector field clamping `(M, S)` inside `S`'s gyroscopic coupling so the
field is globally Lipschitz in `X` on `ℂ × EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mbeBlochFieldTrunc (P : MBEParams) (Ae : ℝ → ℝ) (R_M R_S : ℝ) (t : ℝ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (-Complex.I * (P.Omega : ℂ) * X.1 - Complex.I * (P.gamma : ℂ) * ((X.1).im : ℂ) +
      Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((X.2 1 : ℝ) : ℂ) / (P.Omega : ℂ),
    euclidCross (thetaVec P (P.couplingAmp (normClamp R_M X.1).re (Ae t))) (normClamp R_S X.2))

private lemma isBlochMBESol_iff_globalODE {P : MBEParams} {Ae : ℝ → ℝ}
    {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsBlochMBESol P Ae M S ↔
      ODE.IsGlobalODESolutionIci (mbeBlochField P Ae) (M 0, S 0) (fun t ↦ (M t, S t)) := by
  rw [isBlochMBESol_iff, ODE.isGlobalODESolutionIci_iff]
  refine ⟨fun ⟨hM, hS, hall⟩ ↦ ⟨hM.prodMk hS, rfl, fun t ht ↦ (hall t ht).1.prodMk (hall t ht).2⟩,
    fun ⟨hMS, _, hall⟩ ↦ ⟨continuousOn_fst.comp hMS (mapsTo_univ _ _),
      continuousOn_snd.comp hMS (mapsTo_univ _ _),
      fun t ht ↦ ⟨(hall t ht).fst, (hall t ht).snd⟩⟩⟩

private lemma mbeBlochFieldTrunc_continuousOn {P : MBEParams} {Ae : ℝ → ℝ} {R_M R_S : ℝ}
    (hAe : ContinuousOn Ae (Ici 0)) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (fun t ↦ mbeBlochFieldTrunc P Ae R_M R_S t X) (Ici 0) := by
  refine continuousOn_const.prodMk ?_
  have h1 : ContinuousOn (fun t ↦ -(2 * P.couplingAmp (normClamp R_M X.1).re (Ae t) / P.hbar))
      (Ici 0) := by
    simp only [MBEParams.couplingAmp_def]
    exact ((((continuousOn_const.add hAe).const_mul _).const_mul _).div_const P.hbar).neg
  have hpi : ContinuousOn (fun t ↦ (thetaVec P
      (P.couplingAmp (normClamp R_M X.1).re (Ae t))).ofLp) (Ici 0) := by
    rw [continuousOn_pi]; intro i; fin_cases i
    · exact continuousOn_const
    · exact h1
    · exact continuousOn_const
  have hth : ContinuousOn (fun t ↦ thetaVec P (P.couplingAmp (normClamp R_M X.1).re (Ae t)))
      (Ici 0) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hpi
  have hc : Continuous fun a : EuclideanSpace ℝ (Fin 3) ↦
      euclidCross a (normClamp R_S X.2) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    have hp (k : Fin 3) : Continuous fun a : EuclideanSpace ℝ (Fin 3) ↦ a k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    fin_cases i
    · change Continuous fun a : EuclideanSpace ℝ (Fin 3) ↦
        a 1 * normClamp R_S X.2 2 - a 2 * normClamp R_S X.2 1
      fun_prop
    · change Continuous fun a : EuclideanSpace ℝ (Fin 3) ↦
        a 2 * normClamp R_S X.2 0 - a 0 * normClamp R_S X.2 2
      fun_prop
    · change Continuous fun a : EuclideanSpace ℝ (Fin 3) ↦
        a 0 * normClamp R_S X.2 1 - a 1 * normClamp R_S X.2 0
      fun_prop
  exact hc.comp_continuousOn hth

private noncomputable def mbeLipEnv (P : MBEParams) (Ae : ℝ → ℝ) (R_M R_S : ℝ) (t : ℝ) : ℝ :=
  max (P.Omega + P.gamma + |P.c * P.kappa| / P.Omega)
    ((4 * |P.kappa / P.c| / P.hbar * R_S + 2 * (2 * |P.kappa / P.c| * R_M / P.hbar + P.omega)) +
      (4 * |P.kappa / P.c| / P.hbar) * |Ae t|)

private lemma continuousOn_mbeLipEnv {P : MBEParams} {Ae : ℝ → ℝ} {R_M R_S : ℝ}
    (hAe : ContinuousOn Ae (Ici 0)) : ContinuousOn (mbeLipEnv P Ae R_M R_S) (Ici 0) :=
  (continuous_max.comp_continuousOn
    (continuousOn_const.prodMk (continuousOn_const.add (continuousOn_const.mul hAe.abs))))

private lemma mbeBlochFieldTrunc_lip {P : MBEParams} {Ae : ℝ → ℝ} {R_M R_S : ℝ}
    (hRM : 0 ≤ R_M) (hRS : 0 ≤ R_S) (t : ℝ) (u v : ℂ × EuclideanSpace ℝ (Fin 3)) :
    ‖mbeBlochFieldTrunc P Ae R_M R_S t u - mbeBlochFieldTrunc P Ae R_M R_S t v‖ ≤
      mbeLipEnv P Ae R_M R_S t * ‖u - v‖ := by
  have hh := P.hbar_pos; have ho := P.omega_pos
  have hu1 : ‖u.1 - v.1‖ ≤ ‖u - v‖ := norm_fst_le (u - v)
  have hu2 : ‖u.2 - v.2‖ ≤ ‖u - v‖ := norm_snd_le (u - v)
  let d := mbeBlochFieldTrunc P Ae R_M R_S t u - mbeBlochFieldTrunc P Ae R_M R_S t v
  have hd1 : ‖d.1‖ ≤ (P.Omega + P.gamma + |P.c * P.kappa| / P.Omega) * ‖u - v‖ := by
    have heq : d.1 = (-Complex.I * (P.Omega : ℂ)) * (u.1 - v.1) -
        Complex.I * (P.gamma : ℂ) * (((u.1 - v.1).im : ℝ) : ℂ) +
        Complex.I * (P.c : ℂ) * (P.kappa : ℂ) / (P.Omega : ℂ) * (((u.2 - v.2) 1 : ℝ) : ℂ) := by
      simp only [d, Prod.fst_sub, mbeBlochFieldTrunc, Complex.sub_im, PiLp.sub_apply]
      push_cast; ring
    have ht1 : ‖(-Complex.I * (P.Omega : ℂ)) * (u.1 - v.1)‖ = P.Omega * ‖u.1 - v.1‖ := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg P.Omega_pos.le, one_mul]
    have ht2 : ‖Complex.I * (P.gamma : ℂ) * (((u.1 - v.1).im : ℝ) : ℂ)‖ ≤
        P.gamma * ‖u.1 - v.1‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg P.gamma_pos.le,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) P.gamma_pos.le
    have ht3 : ‖Complex.I * (P.c : ℂ) * (P.kappa : ℂ) / (P.Omega : ℂ) *
        (((u.2 - v.2) 1 : ℝ) : ℂ)‖ ≤ (|P.c * P.kappa| / P.Omega) * ‖u.2 - v.2‖ := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos P.Omega_pos, ← abs_mul]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u.2 - v.2) 1)
        (div_nonneg (abs_nonneg _) P.Omega_pos.le)
    rw [heq]
    calc ‖(-Complex.I * (P.Omega : ℂ)) * (u.1 - v.1) -
          Complex.I * (P.gamma : ℂ) * (((u.1 - v.1).im : ℝ) : ℂ) +
          Complex.I * (P.c : ℂ) * (P.kappa : ℂ) / (P.Omega : ℂ) * (((u.2 - v.2) 1 : ℝ) : ℂ)‖
        ≤ ‖(-Complex.I * (P.Omega : ℂ)) * (u.1 - v.1) -
            Complex.I * (P.gamma : ℂ) * (((u.1 - v.1).im : ℝ) : ℂ)‖ +
          ‖Complex.I * (P.c : ℂ) * (P.kappa : ℂ) / (P.Omega : ℂ) * (((u.2 - v.2) 1 : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (P.Omega * ‖u.1 - v.1‖ + P.gamma * ‖u.1 - v.1‖) +
          (|P.c * P.kappa| / P.Omega) * ‖u.2 - v.2‖ :=
          add_le_add ((norm_sub_le _ _).trans (add_le_add ht1.le ht2)) ht3
      _ ≤ (P.Omega + P.gamma + |P.c * P.kappa| / P.Omega) * ‖u - v‖ := by
          have h0 : 0 ≤ |P.c * P.kappa| / P.Omega := div_nonneg (abs_nonneg _) P.Omega_pos.le
          nlinarith [P.Omega_pos, P.gamma_pos]
  let θu := thetaVec P (P.couplingAmp (normClamp R_M u.1).re (Ae t))
  let θv := thetaVec P (P.couplingAmp (normClamp R_M v.1).re (Ae t))
  let σu := normClamp R_S u.2
  let σv := normClamp R_S v.2
  have hθ_diff : ‖θu - θv‖ ≤ (4 * |P.kappa / P.c| / P.hbar) * ‖u - v‖ := by
    have hsq : ‖θu - θv‖ ^ 2 =
        (2 * (P.kappa / P.c) / P.hbar * ((normClamp R_M u.1).re - (normClamp R_M v.1).re)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [θu, θv, PiLp.sub_apply, thetaVec_apply_zero, thetaVec_apply_one,
        thetaVec_apply_two, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, add_zero, MBEParams.couplingAmp_def]
      ring_nf
    have hnorm : ‖θu - θv‖ =
        |2 * (P.kappa / P.c) / P.hbar * ((normClamp R_M u.1).re - (normClamp R_M v.1).re)| := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    have hre : |(normClamp R_M u.1).re - (normClamp R_M v.1).re| ≤ 2 * ‖u - v‖ := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans ((norm_normClamp_sub_normClamp_le hRM u.1 v.1).trans
        (by linarith))
    rw [hnorm, abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos P.hbar_pos]
    calc (2 * |P.kappa / P.c| / P.hbar) * |(normClamp R_M u.1).re - (normClamp R_M v.1).re|
        ≤ (2 * |P.kappa / P.c| / P.hbar) * (2 * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hre (by positivity)
      _ = (4 * |P.kappa / P.c| / P.hbar) * ‖u - v‖ := by ring
  have hθv_norm : ‖θv‖ ≤ 2 * |P.kappa / P.c| * R_M / P.hbar + P.omega +
      2 * |P.kappa / P.c| / P.hbar * |Ae t| := by
    have hsq : ‖θv‖ ^ 2 =
        (2 * P.couplingAmp (normClamp R_M v.1).re (Ae t) / P.hbar) ^ 2 + P.omega ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [θv, sq]
    have htri : ‖θv‖ ≤ |2 * P.couplingAmp (normClamp R_M v.1).re (Ae t) / P.hbar| + P.omega := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hsq, add_sq, sq_abs]
      nlinarith [abs_nonneg (2 * P.couplingAmp (normClamp R_M v.1).re (Ae t) / P.hbar), P.omega_pos]
    have hamp : |2 * P.couplingAmp (normClamp R_M v.1).re (Ae t) / P.hbar| ≤
        2 * |P.kappa / P.c| * R_M / P.hbar + 2 * |P.kappa / P.c| / P.hbar * |Ae t| := by
      rw [MBEParams.couplingAmp_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_pos P.hbar_pos]
      have hre : |(normClamp R_M v.1).re| ≤ R_M :=
        (Complex.abs_re_le_norm _).trans (norm_normClamp_le hRM v.1)
      have hsum : |(normClamp R_M v.1).re + Ae t| ≤ R_M + |Ae t| :=
        (abs_add_le _ _).trans (add_le_add hre le_rfl)
      calc 2 * (|P.kappa / P.c| * |(normClamp R_M v.1).re + Ae t|) / P.hbar
          ≤ 2 * (|P.kappa / P.c| * (R_M + |Ae t|)) / P.hbar :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)) two_pos.le)
              hh.le
        _ = 2 * |P.kappa / P.c| * R_M / P.hbar + 2 * |P.kappa / P.c| / P.hbar * |Ae t| := by ring
    linarith
  have hd2 : ‖d.2‖ ≤
      ((4 * |P.kappa / P.c| / P.hbar * R_S + 2 * (2 * |P.kappa / P.c| * R_M / P.hbar + P.omega)) +
        (4 * |P.kappa / P.c| / P.hbar) * |Ae t|) * ‖u - v‖ := by
    have hsp : d.2 = euclidCross (θu - θv) σu + euclidCross θv (σu - σv) := by
      simp only [d, Prod.snd_sub, mbeBlochFieldTrunc, θu, θv, σu, σv, euclidCross_sub_left,
        euclidCross_sub_right]
      abel
    have hσu : ‖σu‖ ≤ R_S := norm_normClamp_le hRS u.2
    have hσd : ‖σu - σv‖ ≤ 2 * ‖u - v‖ :=
      (norm_normClamp_sub_normClamp_le hRS u.2 v.2).trans (by linarith)
    rw [hsp]
    have h1 : ‖euclidCross (θu - θv) σu‖ ≤ (4 * |P.kappa / P.c| / P.hbar * R_S) * ‖u - v‖ := by
      have hp : 0 ≤ 4 * |P.kappa / P.c| / P.hbar * ‖u - v‖ :=
        mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) P.hbar_pos.le)
          (norm_nonneg _)
      calc ‖euclidCross (θu - θv) σu‖ ≤ ‖θu - θv‖ * ‖σu‖ := norm_euclidCross_le _ _
        _ ≤ (4 * |P.kappa / P.c| / P.hbar * ‖u - v‖) * R_S :=
            mul_le_mul hθ_diff hσu (norm_nonneg _) hp
        _ = (4 * |P.kappa / P.c| / P.hbar * R_S) * ‖u - v‖ := by ring
    have h2 : ‖euclidCross θv (σu - σv)‖ ≤
        (2 * (2 * |P.kappa / P.c| * R_M / P.hbar + P.omega) +
          (4 * |P.kappa / P.c| / P.hbar) * |Ae t|) * ‖u - v‖ := by
      have hp : 0 ≤ 2 * |P.kappa / P.c| * R_M / P.hbar + P.omega +
          2 * |P.kappa / P.c| / P.hbar * |Ae t| := by positivity
      calc ‖euclidCross θv (σu - σv)‖ ≤ ‖θv‖ * ‖σu - σv‖ := norm_euclidCross_le _ _
        _ ≤ (2 * |P.kappa / P.c| * R_M / P.hbar + P.omega +
              2 * |P.kappa / P.c| / P.hbar * |Ae t|) * (2 * ‖u - v‖) :=
            mul_le_mul hθv_norm hσd (norm_nonneg _) hp
        _ = (2 * (2 * |P.kappa / P.c| * R_M / P.hbar + P.omega) +
              (4 * |P.kappa / P.c| / P.hbar) * |Ae t|) * ‖u - v‖ := by ring
    exact (norm_add_le _ _).trans (by linarith)
  exact max_le (hd1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hd2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private noncomputable def mbeRM (P : MBEParams) (M₀ : ℂ) (S₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (max 1 (1 / P.Omega ^ 2) *
    ((P.lyapA2 * (MBEParams.maxwellA M₀ ^ 2 + P.maxwellB M₀ ^ 2) +
      ‖S₀‖ ^ 2 * (P.lyapD / P.lyapB) * P.ratio ^ 2) / P.lyapA1)) + 1

private lemma mbeRM_nonneg (P : MBEParams) (M₀ : ℂ) (S₀ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ mbeRM P M₀ S₀ := by unfold mbeRM; positivity

/-- Global forward uniqueness of `IsBlochMBESol` on `[0, ∞)` when `Ae` is continuous on `[0, ∞)`. -/
theorem eqOn_of_isBlochMBESol {P : MBEParams} {Ae : ℝ → ℝ} (hAe : ContinuousOn Ae (Ici 0))
    {M₁ M₂ : ℝ → ℂ} {S₁ S₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : IsBlochMBESol P Ae M₁ S₁) (h₂ : IsBlochMBESol P Ae M₂ S₂)
    (hM0 : M₁ 0 = M₂ 0) (hS0 : S₁ 0 = S₂ 0) :
    EqOn M₁ M₂ (Ici 0) ∧ EqOn S₁ S₂ (Ici 0) := by
  let R_M := mbeRM P (M₁ 0) (S₁ 0)
  let R_S := ‖S₁ 0‖ + 1
  have hbound : ∀ {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)},
      IsBlochMBESol P Ae M S → M 0 = M₁ 0 → S 0 = S₁ 0 →
      ∀ t ∈ Ici 0, ‖M t‖ ≤ R_M ∧ ‖S t‖ ≤ R_S := fun {M} {S} h hM hS t ht ↦ by
    have hMsq : ‖M t‖ ≤ Real.sqrt (max 1 (1 / P.Omega ^ 2) *
        ((P.lyapA2 * (MBEParams.maxwellA (M₁ 0) ^ 2 + P.maxwellB (M₁ 0) ^ 2) +
          ‖S₁ 0‖ ^ 2 * (P.lyapD / P.lyapB) * P.ratio ^ 2) / P.lyapA1)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← hM, ← hS]; exact h.maxwell_norm_sq_le ht
    exact ⟨by dsimp only [R_M, mbeRM]; linarith, by rw [h.norm_S_const ht, hS]; linarith⟩
  have hto : ∀ {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)},
      IsBlochMBESol P Ae M S → M 0 = M₁ 0 → S 0 = S₁ 0 →
      ODE.IsGlobalODESolutionIci (mbeBlochFieldTrunc P Ae R_M R_S) (M₁ 0, S₁ 0)
        (fun t ↦ (M t, S t)) := fun {M} {S} h hM hS ↦ by
    have hg := isBlochMBESol_iff_globalODE.mp h
    refine ⟨hg.1, by rw [hg.2.1, hM, hS], fun t ht ↦ ?_⟩
    obtain ⟨hMt, hSt⟩ := hbound h hM hS t ht
    simpa only [mbeBlochField, mbeBlochFieldTrunc, normClamp_eq_self hMt, normClamp_eq_self hSt]
      using hg.2.2 t ht
  have heq := ODE.eqOn_of_isGlobalODESolutionIci (continuousOn_mbeLipEnv hAe)
    (fun t _ u v ↦ mbeBlochFieldTrunc_lip (mbeRM_nonneg P _ _) (by positivity) t u v)
    (hto h₁ rfl rfl) (hto h₂ hM0.symm hS0.symm)
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

/-- Global existence and uniqueness for `IsBlochMBESol` on `[0, ∞)`. -/
theorem existsUnique_isBlochMBESol (P : MBEParams) {Ae : ℝ → ℝ} (hAe : ContinuousOn Ae (Ici 0))
    (M₀ : ℂ) (S₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ M : ℝ → ℂ, ∃ S : ℝ → EuclideanSpace ℝ (Fin 3),
      IsBlochMBESol P Ae M S ∧ M 0 = M₀ ∧ S 0 = S₀ ∧
        ∀ M' S', IsBlochMBESol P Ae M' S' → M' 0 = M₀ → S' 0 = S₀ →
          EqOn M' M (Ici 0) ∧ EqOn S' S (Ici 0) := by
  let R_M := mbeRM P M₀ S₀
  let R_S := ‖S₀‖ + 1
  have hRS_nonneg : 0 ≤ R_S := add_nonneg (norm_nonneg _) zero_le_one
  obtain ⟨X, hX, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (continuousOn_mbeLipEnv hAe)
    (fun u ↦ mbeBlochFieldTrunc_continuousOn hAe u)
    (fun t _ u v ↦ mbeBlochFieldTrunc_lip (mbeRM_nonneg P M₀ S₀) hRS_nonneg t u v) (M₀, S₀)
  let M : ℝ → ℂ := fun t ↦ (X t).1
  let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (X t).2
  have hM0 : M 0 = M₀ := congrArg Prod.fst hX.apply_zero
  have hS0 : S 0 = S₀ := congrArg Prod.snd hX.apply_zero
  have hM_cont : ContinuousOn M (Ici 0) :=
    continuousOn_fst.comp hX.continuousOn (mapsTo_univ _ _)
  have hS_cont : ContinuousOn S (Ici 0) :=
    continuousOn_snd.comp hX.continuousOn (mapsTo_univ _ _)
  have hM_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt M
      (-Complex.I * (P.Omega : ℂ) * M t - Complex.I * (P.gamma : ℂ) * ((M t).im : ℂ) +
        Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S t 1 : ℝ) : ℂ) / (P.Omega : ℂ)) (Ici 0) t :=
    fun t ht ↦ (hX.hasDerivWithinAt ht).fst
  have hS_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt S
      (euclidCross (thetaVec P (P.couplingAmp (normClamp R_M (M t)).re (Ae t)))
        (normClamp R_S (S t))) (Ici 0) t :=
    fun t ht ↦ (hX.hasDerivWithinAt ht).snd
  have hS_norm : ∀ t ∈ Ici 0, ‖S t‖ = ‖S₀‖ := fun t ht ↦ by
    have hsq : ‖S t‖ ^ 2 = ‖S 0‖ ^ 2 := by
      refine eq_of_hasDerivWithinAt_zero_Ici (fun u ↦ ‖S u‖ ^ 2) (fun u hu ↦ ?_) ht
      have hd := HasDerivWithinAt.inner ℝ (hS_deriv u hu) (hS_deriv u hu)
      rw [show (fun s ↦ ⟪S s, S s⟫) = fun s ↦ ‖S s‖ ^ 2 from
        funext fun s ↦ real_inner_self_eq_norm_sq _] at hd
      have hperp : ⟪S u, euclidCross (thetaVec P (P.couplingAmp (normClamp R_M (M u)).re (Ae u)))
          (normClamp R_S (S u))⟫ = 0 := by
        by_cases hle : ‖S u‖ ≤ R_S
        · rw [normClamp_eq_self hle, inner_euclidCross_self]
        · rw [show normClamp R_S (S u) = (R_S / ‖S u‖) • S u from
              ite_eq_right_iff.mpr fun hc ↦ absurd hc hle,
            euclidCross_smul_right, inner_smul_right, inner_euclidCross_self, mul_zero]
      rw [hperp, real_inner_comm, hperp, add_zero] at hd
      exact hd
    rw [← hS0]; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hS_le : ∀ t ∈ Ici 0, ‖S t‖ ≤ R_S := fun t ht ↦ by rw [hS_norm t ht]; linarith
  have hM_le : ∀ t ∈ Ici 0, ‖M t‖ ≤ R_M := fun t ht ↦ by
    let A : ℝ → ℝ := fun u ↦ MBEParams.maxwellA (M u)
    let B : ℝ → ℝ := fun u ↦ P.maxwellB (M u)
    have hA_cont : ContinuousOn A (Ici 0) := Complex.continuous_re.comp_continuousOn hM_cont
    have hB_cont : ContinuousOn B (Ici 0) :=
      continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hM_cont)
    have hAB_deriv : ∀ u ∈ Ici 0, HasDerivWithinAt A (B u) (Ici 0) u ∧
        HasDerivWithinAt B (-P.Omega ^ 2 * A u - P.gamma * B u + P.c * (P.kappa * S u 1))
          (Ici 0) u := fun u hu ↦ by
      have hrhs : -Complex.I * (P.Omega : ℂ) * M u - Complex.I * (P.gamma : ℂ) * ((M u).im : ℂ) +
          Complex.I * (P.c : ℂ) * (P.kappa : ℂ) * ((S u 1 : ℝ) : ℂ) / (P.Omega : ℂ) =
          P.maxwellAmp (B u) (-P.Omega ^ 2 * A u - P.gamma * B u + P.c * (P.kappa * S u 1)) := by
        have hO : (P.Omega : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.Omega_pos.ne'
        have hM_eq : M u = P.maxwellAmp (A u) (B u) :=
          (P.maxwellAmp_maxwellA_maxwellB (M u)).symm
        conv_lhs => rw [hM_eq, P.maxwellAmp_im]
        simp only [MBEParams.maxwellAmp_def]; push_cast
        field_simp [hO, P.Omega_pos.ne']; linear_combination -(P.Omega * B u : ℂ) * Complex.I_sq
      refine ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt u (hM_deriv u hu)).congr_deriv
          (by rw [hrhs, Complex.reCLM_apply, P.maxwellAmp_re]),
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt u (hM_deriv u hu)).const_mul P.Omega
          |>.congr_deriv (by rw [hrhs, Complex.imCLM_apply, P.maxwellAmp_im,
            mul_div_cancel₀ _ P.Omega_pos.ne']))⟩
    have hf : ∀ u ∈ Ici 0, |P.c * (P.kappa * S u 1)| ≤ ‖S₀‖ * |P.c * P.kappa| := fun u hu ↦ by
      have hSu : |S u 1| ≤ ‖S₀‖ := (PiLp.norm_apply_le (S u) 1).trans (le_of_eq (hS_norm u hu))
      calc |P.c * (P.kappa * S u 1)| = |P.c * P.kappa| * |S u 1| := by rw [← mul_assoc, abs_mul]
        _ ≤ |P.c * P.kappa| * ‖S₀‖ := mul_le_mul_of_nonneg_left hSu (abs_nonneg _)
        _ = ‖S₀‖ * |P.c * P.kappa| := mul_comm _ _
    have hV := P.lyapV_le_of_deriv_le hA_cont hB_cont (fun u hu ↦ (hAB_deriv u hu).1)
      (fun u hu ↦ (hAB_deriv u hu).2) hf ht
    rw [show A 0 = MBEParams.maxwellA M₀ from congrArg MBEParams.maxwellA hM0,
      show B 0 = P.maxwellB M₀ from congrArg P.maxwellB hM0] at hV
    have hab : A t ^ 2 + B t ^ 2 ≤ (P.lyapA2 * (MBEParams.maxwellA M₀ ^ 2 + P.maxwellB M₀ ^ 2) +
        ‖S₀‖ ^ 2 * (P.lyapD / P.lyapB) * P.ratio ^ 2) / P.lyapA1 := by
      rw [le_div_iff₀ P.lyapA1_pos, mul_comm _ P.lyapA1]
      exact (P.lyapV_lower (A t) (B t)).trans
        (hV.trans (add_le_add (P.lyapV_upper _ _) le_rfl))
    have hnorm : ‖M t‖ ^ 2 = A t ^ 2 + (B t / P.Omega) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, show (M t).re = A t from rfl,
        show (M t).im = B t / P.Omega by simp [B, P.Omega_pos.ne'], sq, sq]
    have hMsq : ‖M t‖ ^ 2 ≤ max 1 (1 / P.Omega ^ 2) *
        ((P.lyapA2 * (MBEParams.maxwellA M₀ ^ 2 + P.maxwellB M₀ ^ 2) +
          ‖S₀‖ ^ 2 * (P.lyapD / P.lyapB) * P.ratio ^ 2) / P.lyapA1) := by
      rw [hnorm, div_pow, one_div]
      calc A t ^ 2 + B t ^ 2 * (P.Omega ^ 2)⁻¹
          ≤ max 1 (P.Omega ^ 2)⁻¹ * (A t ^ 2 + B t ^ 2) := by
            nlinarith [le_max_left 1 (P.Omega ^ 2)⁻¹, le_max_right 1 (P.Omega ^ 2)⁻¹,
              sq_nonneg (A t), sq_nonneg (B t)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hab (by positivity)
    have hrt := Real.le_sqrt_of_sq_le hMsq
    unfold R_M mbeRM; linarith
  have hSol : IsBlochMBESol P Ae M S := by
    refine ⟨hM_cont, hS_cont, fun t ht ↦ ⟨hM_deriv t ht, ?_⟩⟩
    simpa only [normClamp_eq_self (hM_le t ht), normClamp_eq_self (hS_le t ht)] using
      hS_deriv t ht
  exact ⟨M, S, hSol, hM0, hS0, fun M' S' h' hM' hS' ↦
    eqOn_of_isBlochMBESol hAe h' hSol (hM'.trans hM0.symm) (hS'.trans hS0.symm)⟩

/-- Canonical global Bloch–Maxwell solution `(M, S)` on `[0, ∞)` with initial condition
`(M₀, S₀)` when `ContinuousOn Ae (Ici 0)`. -/
noncomputable def mbeSolution (P : MBEParams) {Ae : ℝ → ℝ} (hAe : ContinuousOn Ae (Ici 0))
    (M₀ : ℂ) (S₀ : EuclideanSpace ℝ (Fin 3)) :
    (ℝ → ℂ) × (ℝ → EuclideanSpace ℝ (Fin 3)) :=
  let ex := existsUnique_isBlochMBESol P hAe M₀ S₀
  (Classical.choose ex, Classical.choose (Classical.choose_spec ex))

lemma mbeSolution_isBlochMBESol (P : MBEParams) {Ae : ℝ → ℝ} (hAe : ContinuousOn Ae (Ici 0))
    (M₀ : ℂ) (S₀ : EuclideanSpace ℝ (Fin 3)) :
    IsBlochMBESol P Ae (mbeSolution P hAe M₀ S₀).1 (mbeSolution P hAe M₀ S₀).2 :=
  (Classical.choose_spec (Classical.choose_spec (existsUnique_isBlochMBESol P hAe M₀ S₀))).1

lemma mbeSolution_apply_zero (P : MBEParams) {Ae : ℝ → ℝ} (hAe : ContinuousOn Ae (Ici 0))
    (M₀ : ℂ) (S₀ : EuclideanSpace ℝ (Fin 3)) :
    (mbeSolution P hAe M₀ S₀).1 0 = M₀ ∧ (mbeSolution P hAe M₀ S₀).2 0 = S₀ :=
  let h := Classical.choose_spec (Classical.choose_spec (existsUnique_isBlochMBESol P hAe M₀ S₀))
  ⟨h.2.1, h.2.2.1⟩

lemma eqOn_mbeSolution (P : MBEParams) {Ae : ℝ → ℝ} (hAe : ContinuousOn Ae (Ici 0))
    {M : ℝ → ℂ} {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsBlochMBESol P Ae M S) :
    EqOn M (mbeSolution P hAe (M 0) (S 0)).1 (Ici 0) ∧
      EqOn S (mbeSolution P hAe (M 0) (S 0)).2 (Ici 0) :=
  (Classical.choose_spec (Classical.choose_spec
    (existsUnique_isBlochMBESol P hAe (M 0) (S 0)))).2.2.2 M S h rfl rfl

/-- Global existence and uniqueness for `IsMBEDensitySol` on `[0, ∞)`. -/
theorem existsUnique_isMBEDensitySol (P : MBEParams) (omega1 : ℝ) {Ae : ℝ → ℝ}
    (hAe : ContinuousOn Ae (Ici 0)) (A₀ B₀ : ℝ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hH0 : ρ₀.IsHermitian) (htr0 : ρ₀.trace = 1) (hpos0 : ρ₀.PosSemidef) :
    ∃ A B : ℝ → ℝ, ∃ ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsMBEDensitySol P omega1 Ae A B ρ ∧ A 0 = A₀ ∧ B 0 = B₀ ∧ ρ 0 = ρ₀ ∧
        ∀ A' B' ρ', IsMBEDensitySol P omega1 Ae A' B' ρ' →
          A' 0 = A₀ → B' 0 = B₀ → ρ' 0 = ρ₀ →
          EqOn A' A (Ici 0) ∧ EqOn B' B (Ici 0) ∧ EqOn ρ' ρ (Ici 0) := by
  let M₀ := P.maxwellAmp A₀ B₀
  let S₀ := blochOfDensityMatrix ρ₀
  have hS0 : S₀ ∈ blochBall := (blochOfDensityMatrix_mem_blochBall_iff hH0 htr0).mpr hpos0
  obtain ⟨M, S, hBloch, hM0, hS0_eq, _⟩ := existsUnique_isBlochMBESol P hAe M₀ S₀
  have hMBE := hBloch.to_isMBEDensitySol omega1 (hS0_eq ▸ hS0)
  refine ⟨fun t ↦ MBEParams.maxwellA (M t), fun t ↦ P.maxwellB (M t),
    fun t ↦ densityMatrixOfBloch (S t), hMBE, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hM0]; simp [M₀]
  · dsimp only; rw [hM0]; simp [M₀, mul_div_cancel₀ _ P.Omega_pos.ne']
  · dsimp only; rw [hS0_eq]; exact densityMatrixOfBloch_blochOfDensityMatrix hH0 htr0
  · intro A' B' ρ' h' hA' hB' hρ'
    obtain ⟨hBloch', _, hρ'_eq⟩ := h'.to_isBlochMBESol
    have hM'0 : P.maxwellAmp (A' 0) (B' 0) = M 0 := by rw [hA', hB', hM0]
    have hS'0 : blochOfDensityMatrix (ρ' 0) = S 0 := by rw [hρ', hS0_eq]
    obtain ⟨hMeq, hSeq⟩ := eqOn_of_isBlochMBESol hAe hBloch' hBloch hM'0 hS'0
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa only [MBEParams.maxwellA_apply, MBEParams.maxwellAmp_re] using
        congrArg MBEParams.maxwellA (hMeq ht)
    · simpa only [MBEParams.maxwellB_maxwellAmp] using congrArg P.maxwellB (hMeq ht)
    · have hSt : blochOfDensityMatrix (ρ' t) = S t := hSeq ht
      dsimp only; rw [hρ'_eq t ht, hSt]

end WellPosedness

/-! ### 6. Pure and Mixed States (Appendix B) -/

section PureAndMixedStates

/-- Pure-state dipole-approximation Hamiltonian $H(A, B, C, t)$. -/
noncomputable def pureMBEHamiltonian (P : MBEParams) (omega1 : ℝ) (Ae : ℝ → ℝ)
    (A B : ℝ) (C : Fin 2 → ℂ) (t : ℝ) : ℝ :=
  (1 / (2 * P.c ^ 2)) * (B ^ 2 + P.Omega ^ 2 * A ^ 2) +
    P.hbar * omega1 * Complex.normSq (C 0) +
    P.hbar * P.omega2 omega1 * Complex.normSq (C 1) -
    (2 * P.kappa / P.c) * (A + Ae t) * (star (C 0) * C 1).im

/-- Pure-state quantum current $j(C) = 2\varkappa\,\mathrm{Im}[\overline{C_1} C_2]$. -/
noncomputable def MBEParams.pureCurrent (P : MBEParams) (C : Fin 2 → ℂ) : ℝ :=
  2 * P.kappa * (star (C 0) * C 1).im

@[simp, grind =] lemma MBEParams.pureCurrent_def (P : MBEParams) (C : Fin 2 → ℂ) :
    P.pureCurrent C = 2 * P.kappa * (star (C 0) * C 1).im := rfl

/-- Pure-state Maxwell–Bloch ODE solutions $(A, B, C_1, C_2)$ on $[0, \infty)$. -/
def IsPureMBESol (P : MBEParams) (omega1 : ℝ) (Ae A B : ℝ → ℝ) (C : ℝ → Fin 2 → ℂ) : Prop :=
  ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧ ContinuousOn C (Ici 0) ∧
    ∀ t ∈ Ici 0,
      HasDerivWithinAt A (B t) (Ici 0) t ∧
      HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * P.pureCurrent (C t))
        (Ici 0) t ∧
      HasDerivWithinAt (fun u ↦ C u 0)
        (-Complex.I * (omega1 : ℂ) * C t 0 +
          ((P.couplingAmp (A t) (Ae t) / P.hbar : ℝ) : ℂ) * C t 1) (Ici 0) t ∧
      HasDerivWithinAt (fun u ↦ C u 1)
        (-Complex.I * (P.omega2 omega1 : ℂ) * C t 1 -
          ((P.couplingAmp (A t) (Ae t) / P.hbar : ℝ) : ℂ) * C t 0) (Ici 0) t

lemma isPureMBESol_def (P : MBEParams) (omega1 : ℝ) (Ae A B : ℝ → ℝ) (C : ℝ → Fin 2 → ℂ) :
    IsPureMBESol P omega1 Ae A B C =
      (ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧ ContinuousOn C (Ici 0) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt A (B t) (Ici 0) t ∧
          HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * P.pureCurrent (C t))
            (Ici 0) t ∧
          HasDerivWithinAt (fun u ↦ C u 0) (-Complex.I * (omega1 : ℂ) * C t 0 +
            ((P.couplingAmp (A t) (Ae t) / P.hbar : ℝ) : ℂ) * C t 1) (Ici 0) t ∧
          HasDerivWithinAt (fun u ↦ C u 1) (-Complex.I * (P.omega2 omega1 : ℂ) * C t 1 -
            ((P.couplingAmp (A t) (Ae t) / P.hbar : ℝ) : ℂ) * C t 0) (Ici 0) t) := rfl

@[grind =]
lemma isPureMBESol_iff (P : MBEParams) (omega1 : ℝ) (Ae A B : ℝ → ℝ) (C : ℝ → Fin 2 → ℂ) :
    IsPureMBESol P omega1 Ae A B C ↔
      ContinuousOn A (Ici 0) ∧ ContinuousOn B (Ici 0) ∧ ContinuousOn C (Ici 0) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt A (B t) (Ici 0) t ∧
          HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t + P.c * P.pureCurrent (C t))
            (Ici 0) t ∧
          HasDerivWithinAt (fun u ↦ C u 0) (-Complex.I * (omega1 : ℂ) * C t 0 +
            ((P.couplingAmp (A t) (Ae t) / P.hbar : ℝ) : ℂ) * C t 1) (Ici 0) t ∧
          HasDerivWithinAt (fun u ↦ C u 1) (-Complex.I * (P.omega2 omega1 : ℂ) * C t 1 -
            ((P.couplingAmp (A t) (Ae t) / P.hbar : ℝ) : ℂ) * C t 0) (Ici 0) t := Iff.rfl

/-- Partial derivatives of `pureMBEHamiltonian` with respect to `B` and `A`. -/
lemma hasDerivAt_pureMBEHamiltonian (P : MBEParams) (omega1 : ℝ) (Ae : ℝ → ℝ)
    (A B : ℝ) (C : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun b ↦ pureMBEHamiltonian P omega1 Ae A b C t) (B / P.c ^ 2) B ∧
      HasDerivAt (fun a ↦ pureMBEHamiltonian P omega1 Ae a B C t)
        (P.Omega ^ 2 / P.c ^ 2 * A - 2 * P.kappa / P.c * (star (C 0) * C 1).im) A := by
  unfold pureMBEHamiltonian
  refine ⟨?_, ?_⟩
  · have hb : HasDerivAt (fun b ↦ (1 / (2 * P.c ^ 2)) * (b ^ 2 + P.Omega ^ 2 * A ^ 2))
        (B / P.c ^ 2) B := by
      refine ((((hasDerivAt_pow 2 B).add_const _).const_mul _)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [P.c_pos.ne']
    exact ((hb.add_const _).add_const _).sub_const _
  · have ha1 : HasDerivAt (fun a ↦ (1 / (2 * P.c ^ 2)) * (B ^ 2 + P.Omega ^ 2 * a ^ 2))
        (P.Omega ^ 2 / P.c ^ 2 * A) A := by
      refine ((((hasDerivAt_pow 2 A).const_mul _).const_add _).const_mul _).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [P.c_pos.ne']
    have ha2 : HasDerivAt (fun a ↦ (2 * P.kappa / P.c) * (a + Ae t) * (star (C 0) * C 1).im)
        ((2 * P.kappa / P.c) * (star (C 0) * C 1).im) A :=
      ((((hasDerivAt_id A).add_const _).const_mul _).mul_const _).congr_deriv (by simp)
    exact ((ha1.add_const _).add_const _).sub ha2

/-- Schrödinger vector equation $i\hbar \dot C(t) = H(t) C(t)$ for `IsPureMBESol`. -/
theorem IsPureMBESol.eq_schrodinger_vec {P : MBEParams} {omega1 : ℝ} {Ae A B : ℝ → ℝ}
    {C : ℝ → Fin 2 → ℂ} (h : IsPureMBESol P omega1 Ae A B C) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt C
      ((-(Complex.I / (P.hbar : ℂ))) •
        (mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)) *ᵥ C t)) (Ici 0) t := by
  rw [hasDerivWithinAt_pi, Fin.forall_fin_two]
  have hh : (P.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hbar_pos.ne'
  refine ⟨(h.2.2.2 t ht).2.2.1.congr_deriv ?_, (h.2.2.2 t ht).2.2.2.congr_deriv ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      mbeHamiltonian_apply_zero_zero, mbeHamiltonian_apply_zero_one, Complex.ofReal_div,
      Complex.ofReal_mul]
    field_simp [hh]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      mbeHamiltonian_apply_one_zero, mbeHamiltonian_apply_one_one, MBEParams.omega2_def,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
    field_simp [hh]; ring_nf; rw [Complex.I_sq]; ring

/-- Explicit `i\hbar \dot C_l` Schrödinger form for `IsPureMBESol`. -/
lemma IsPureMBESol.eq_schrodinger_form {P : MBEParams} {omega1 : ℝ} {Ae A B : ℝ → ℝ}
    {C : ℝ → Fin 2 → ℂ} (h : IsPureMBESol P omega1 Ae A B C) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun u ↦ (Complex.I * (P.hbar : ℂ)) * C u 0)
      ((P.hbar * omega1 : ℂ) * C t 0 + Complex.I * (P.couplingAmp (A t) (Ae t) : ℂ) * C t 1)
      (Ici 0) t ∧
    HasDerivWithinAt (fun u ↦ (Complex.I * (P.hbar : ℂ)) * C u 1)
      ((P.hbar * P.omega2 omega1 : ℂ) * C t 1 -
        Complex.I * (P.couplingAmp (A t) (Ae t) : ℂ) * C t 0) (Ici 0) t := by
  refine ⟨((h.2.2.2 t ht).2.2.1.const_mul _).congr_deriv ?_,
      ((h.2.2.2 t ht).2.2.2.const_mul _).congr_deriv ?_⟩
  · push_cast; field_simp [P.hbar_pos.ne']
    linear_combination -(P.hbar * omega1 : ℂ) * C t 0 * Complex.I_sq
  · push_cast; field_simp [P.hbar_pos.ne']
    linear_combination -(P.hbar * P.omega2 omega1 : ℂ) * C t 1 * Complex.I_sq

/-- Charge conservation: $|C_1(t)|^2 + |C_2(t)|^2 = |C_1(0)|^2 + |C_2(0)|^2$ for `t ≥ 0`. -/
theorem IsPureMBESol.charge_const {P : MBEParams} {omega1 : ℝ} {Ae A B : ℝ → ℝ}
    {C : ℝ → Fin 2 → ℂ} (h : IsPureMBESol P omega1 Ae A B C) {t : ℝ} (ht : t ∈ Ici 0) :
    Complex.normSq (C t 0) + Complex.normSq (C t 1) =
      Complex.normSq (C 0 0) + Complex.normSq (C 0 1) := by
  refine eq_of_hasDerivWithinAt_zero_Ici
    (fun u ↦ Complex.normSq (C u 0) + Complex.normSq (C u 1)) (fun u hu ↦ ?_) ht
  have hd0 := (h.2.2.2 u hu).2.2.1
  have hd1 := (h.2.2.2 u hu).2.2.2
  have hn (k : Fin 2) {d : ℂ} (hdk : HasDerivWithinAt (fun s ↦ C s k) d (Ici 0) u) :
      HasDerivWithinAt (fun s ↦ Complex.normSq (C s k)) (2 * (star (C u k) * d).re) (Ici 0) u := by
    have hsq : (fun s ↦ Complex.normSq (C s k)) = fun s ↦ (star (C s k) * C s k).re := funext
      fun s ↦ by
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]; ring
    rw [hsq]
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt u (hdk.star.mul hdk)).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.add_re]
    rw [show (star d * C u k).re = (star (C u k) * d).re by
      rw [show star (C u k) * d = star (star d * C u k) by simp [mul_comm],
        RCLike.star_def, Complex.conj_re]]
    ring
  refine ((hn 0 hd0).add (hn 1 hd1)).congr_deriv ?_
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_im,
    Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Rank-one pure-state density matrix $\rho = |C\rangle\langle \overline{C}|$. -/
def densityOfPure (C : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ C i * star (C j)

@[simp, grind =] lemma densityOfPure_apply (C : Fin 2 → ℂ) (i j : Fin 2) :
    densityOfPure C i j = C i * star (C j) := rfl

lemma densityOfPure_isHermitian (C : Fin 2 → ℂ) : (densityOfPure C).IsHermitian := by
  ext i j; simp [mul_comm]

lemma densityOfPure_trace (C : Fin 2 → ℂ) :
    (densityOfPure C).trace = ((Complex.normSq (C 0) + Complex.normSq (C 1) : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [densityOfPure_apply, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
    RCLike.star_def, mul_comm]

lemma densityOfPure_det (C : Fin 2 → ℂ) : (densityOfPure C).det = 0 := by
  rw [Matrix.det_fin_two]; simp [densityOfPure_apply]; ring

lemma densityOfPure_posSemidef (C : Fin 2 → ℂ) : (densityOfPure C).PosSemidef := by
  rw [(densityOfPure_isHermitian C).posSemidef_iff_trace_nonneg_and_det_nonneg,
    densityOfPure_trace, densityOfPure_det]
  exact ⟨Complex.zero_le_real.mpr (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)),
    le_rfl⟩

lemma densityCurrent_densityOfPure (P : MBEParams) (C : Fin 2 → ℂ) :
    P.densityCurrent (densityOfPure C) = P.pureCurrent C := by
  simp [MBEParams.densityCurrent_def, MBEParams.pureCurrent_def, mul_comm (C 1)]

lemma continuous_densityOfPure : Continuous densityOfPure := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact (continuous_apply i).mul ((continuous_apply j).star)

private lemma hasDerivWithinAt_densityOfPure_schrodinger (P : MBEParams) (omega1 a : ℝ)
    {C : ℝ → Fin 2 → ℂ} {s : Set ℝ} {t : ℝ}
    (hc0 : HasDerivWithinAt (fun u ↦ C u 0)
      (-Complex.I * (omega1 : ℂ) * C t 0 + ((a / P.hbar : ℝ) : ℂ) * C t 1) s t)
    (hc1 : HasDerivWithinAt (fun u ↦ C u 1)
      (-Complex.I * (P.omega2 omega1 : ℂ) * C t 1 - ((a / P.hbar : ℝ) : ℂ) * C t 0) s t) :
    HasDerivWithinAt (fun u ↦ densityOfPure (C u))
      ((-(Complex.I / (P.hbar : ℂ))) •
        (mbeHamiltonian P omega1 a * densityOfPure (C t) -
          densityOfPure (C t) * mbeHamiltonian P omega1 a)) s t := by
  rw [hasDerivWithinAt_matrix_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two]
  have hh : (P.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hbar_pos.ne'
  have hc0s : HasDerivWithinAt (fun u ↦ star (C u 0))
      (Complex.I * (omega1 : ℂ) * star (C t 0) +
        ((a / P.hbar : ℝ) : ℂ) * star (C t 1)) s t := by
    refine hc0.star.congr_deriv ?_
    simp only [RCLike.star_def, map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hc1s : HasDerivWithinAt (fun u ↦ star (C u 1))
      (Complex.I * ((omega1 + P.omega : ℝ) : ℂ) * star (C t 1) -
        ((a / P.hbar : ℝ) : ℂ) * star (C t 0)) s t := by
    refine hc1.star.congr_deriv ?_
    simp only [RCLike.star_def, map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      MBEParams.omega2_def]
    ring
  refine ⟨⟨((hc0.mul hc0s).congr_deriv ?_), ((hc0.mul hc1s).congr_deriv ?_)⟩,
      ⟨((hc1.mul hc0s).congr_deriv ?_), ((hc1.mul hc1s).congr_deriv ?_)⟩⟩
  · rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [densityOfPure, Matrix.of_apply, smul_eq_mul]
    rw [mbeHamiltonian_apply_zero_zero, mbeHamiltonian_apply_zero_one,
      mbeHamiltonian_apply_one_zero]
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hh]; ring_nf; rw [Complex.I_sq]; ring
  · rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [densityOfPure, Matrix.of_apply, smul_eq_mul]
    rw [mbeHamiltonian_apply_zero_zero, mbeHamiltonian_apply_zero_one,
      mbeHamiltonian_apply_one_one, MBEParams.omega2_def]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
    field_simp [hh]; ring_nf; rw [Complex.I_sq]; ring
  · rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [densityOfPure, Matrix.of_apply, smul_eq_mul]
    rw [mbeHamiltonian_apply_zero_zero, mbeHamiltonian_apply_one_zero,
      mbeHamiltonian_apply_one_one, MBEParams.omega2_def]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
    field_simp [hh]; ring_nf; rw [Complex.I_sq]; ring
  · rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [densityOfPure, Matrix.of_apply, smul_eq_mul]
    rw [mbeHamiltonian_apply_zero_one, mbeHamiltonian_apply_one_zero,
      mbeHamiltonian_apply_one_one, MBEParams.omega2_def]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
    field_simp [hh]; ring_nf; rw [Complex.I_sq]; ring

/-- Pure-state density matrix reduction: if `(A, B, C)` solves `IsPureMBESol`, then
`(A, B, densityOfPure (C ·))` solves `IsVonNeumannMBESol`. -/
theorem IsPureMBESol.densityOfPure_isVonNeumannMBESol {P : MBEParams} {omega1 : ℝ}
    {Ae A B : ℝ → ℝ} {C : ℝ → Fin 2 → ℂ} (h : IsPureMBESol P omega1 Ae A B C) :
    IsVonNeumannMBESol P omega1 Ae A B (fun t ↦ densityOfPure (C t)) := by
  refine ⟨h.1, h.2.1, continuous_densityOfPure.comp_continuousOn h.2.2.1, fun t ht ↦ ?_⟩
  refine ⟨(h.2.2.2 t ht).1, ?_,
    hasDerivWithinAt_densityOfPure_schrodinger P omega1 (P.couplingAmp (A t) (Ae t))
      (h.2.2.2 t ht).2.2.1 (h.2.2.2 t ht).2.2.2⟩
  rw [densityCurrent_densityOfPure]; exact (h.2.2.2 t ht).2.1

/-- If `(A, B, C)` solves `IsPureMBESol` with unit initial charge `|C₁(0)|² + |C₂(0)|² = 1`, then
`densityOfPure (C ·)` solves `IsMBEDensitySol`. -/
theorem IsPureMBESol.densityOfPure_isMBEDensitySol {P : MBEParams} {omega1 : ℝ}
    {Ae A B : ℝ → ℝ} {C : ℝ → Fin 2 → ℂ} (h : IsPureMBESol P omega1 Ae A B C)
    (hnorm : Complex.normSq (C 0 0) + Complex.normSq (C 0 1) = 1) :
    IsMBEDensitySol P omega1 Ae A B (fun t ↦ densityOfPure (C t)) := by
  refine ⟨h.densityOfPure_isVonNeumannMBESol, fun t ht ↦
    ⟨densityOfPure_isHermitian _, ?_, densityOfPure_posSemidef _⟩⟩
  rw [densityOfPure_trace, h.charge_const ht, hnorm, Complex.ofReal_one]

/-- Mixed-state ensemble density matrix $\rho = \sum_k p_k |C_k\rangle\langle \overline{C_k}|$. -/
noncomputable def pureEnsembleDensity {m : ℕ} (p : Fin m → ℝ) (C : Fin m → Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k : Fin m, (p k : ℂ) • densityOfPure (C k)

lemma pureEnsembleDensity_isHermitian {m : ℕ} (p : Fin m → ℝ) (C : Fin m → Fin 2 → ℂ) :
    (pureEnsembleDensity p C).IsHermitian := by
  unfold pureEnsembleDensity
  change (∑ k : Fin m, (p k : ℂ) • densityOfPure (C k))ᴴ = _
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(densityOfPure_isHermitian (C k)).eq]

lemma pureEnsembleDensity_posSemidef {m : ℕ} {p : Fin m → ℝ} (hp : ∀ k, 0 ≤ p k)
    (C : Fin m → Fin 2 → ℂ) : (pureEnsembleDensity p C).PosSemidef := by
  unfold pureEnsembleDensity
  refine Finset.sum_induction _ (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ Matrix.PosSemidef.add ha hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
  exact (densityOfPure_posSemidef (C k)).smul (Complex.zero_le_real.mpr (hp k))

lemma pureEnsembleDensity_trace {m : ℕ} {p : Fin m → ℝ} (hpsum : ∑ k : Fin m, p k = 1)
    {C : Fin m → Fin 2 → ℂ} (hC : ∀ k, Complex.normSq (C k 0) + Complex.normSq (C k 1) = 1) :
    (pureEnsembleDensity p C).trace = 1 := by
  simp only [pureEnsembleDensity, Matrix.trace_sum, Matrix.trace_smul, densityOfPure_trace,
    smul_eq_mul]
  simp_rw [hC, Complex.ofReal_one, mul_one, ← Complex.ofReal_sum, hpsum, Complex.ofReal_one]

lemma densityCurrent_pureEnsembleDensity {m : ℕ} (P : MBEParams) (p : Fin m → ℝ)
    (C : Fin m → Fin 2 → ℂ) :
    P.densityCurrent (pureEnsembleDensity p C) = ∑ k : Fin m, p k * P.pureCurrent (C k) := by
  simp only [MBEParams.densityCurrent_def, MBEParams.pureCurrent_def, pureEnsembleDensity,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.im_sum,
    Complex.im_ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [densityOfPure_apply, mul_comm (C k 1), mul_left_comm]

/-- Ensemble mixed-state theorem: a convex combination of pure states solving the coupled
Schrödinger–Maxwell system generates an `IsMBEDensitySol`. -/
theorem isMBEDensitySol_of_pureEnsemble {m : ℕ} {P : MBEParams} {omega1 : ℝ}
    {Ae A B : ℝ → ℝ} {p : Fin m → ℝ} (hp : ∀ k, 0 ≤ p k) (hpsum : ∑ k : Fin m, p k = 1)
    {C : Fin m → ℝ → Fin 2 → ℂ} (hC_cont : ∀ k, ContinuousOn (C k) (Ici 0))
    (hC_norm : ∀ k t, t ∈ Ici 0 → Complex.normSq (C k t 0) + Complex.normSq (C k t 1) = 1)
    (hA_cont : ContinuousOn A (Ici 0)) (hB_cont : ContinuousOn B (Ici 0))
    (hODE : ∀ t ∈ Ici 0, HasDerivWithinAt A (B t) (Ici 0) t ∧
      HasDerivWithinAt B (-P.Omega ^ 2 * A t - P.gamma * B t +
        P.c * ∑ k : Fin m, p k * P.pureCurrent (C k t)) (Ici 0) t ∧
      ∀ k, HasDerivWithinAt (fun u ↦ C k u 0) (-Complex.I * (omega1 : ℂ) * C k t 0 +
          ((P.couplingAmp (A t) (Ae t) / P.hbar : ℝ) : ℂ) * C k t 1) (Ici 0) t ∧
        HasDerivWithinAt (fun u ↦ C k u 1) (-Complex.I * (P.omega2 omega1 : ℂ) * C k t 1 -
          ((P.couplingAmp (A t) (Ae t) / P.hbar : ℝ) : ℂ) * C k t 0) (Ici 0) t) :
    IsMBEDensitySol P omega1 Ae A B (fun t ↦ pureEnsembleDensity p (fun k ↦ C k t)) := by
  have hcont_ρ : ContinuousOn (fun t ↦ pureEnsembleDensity p (fun k ↦ C k t)) (Ici 0) := by
    change ContinuousOn (fun t ↦ ∑ k ∈ (Finset.univ : Finset (Fin m)),
      (p k : ℂ) • densityOfPure (C k t)) (Ici 0)
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousOn_const
    | insert k s hnot ih =>
      refine (((continuousOn_const (c := (p k : ℂ))).smul
        (continuous_densityOfPure.comp_continuousOn (hC_cont k))).add ih).congr fun t _ ↦ ?_
      rw [Finset.sum_insert hnot]; rfl
  refine ⟨⟨hA_cont, hB_cont, hcont_ρ, fun t ht ↦ ?_⟩, fun t ht ↦
    ⟨pureEnsembleDensity_isHermitian p _, pureEnsembleDensity_trace hpsum (fun k ↦ hC_norm k t ht),
      pureEnsembleDensity_posSemidef hp _⟩⟩
  refine ⟨(hODE t ht).1, ?_, ?_⟩
  · rw [densityCurrent_pureEnsembleDensity]; exact (hODE t ht).2.1
  · rw [hasDerivWithinAt_matrix_iff]; intro i j
    have hterm : ∀ k : Fin m, HasDerivWithinAt
        (fun u ↦ (p k : ℂ) • densityOfPure (C k u) i j)
        ((p k : ℂ) • ((-(Complex.I / (P.hbar : ℂ))) •
          (mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)) * densityOfPure (C k t) -
            densityOfPure (C k t) * mbeHamiltonian P omega1 (P.couplingAmp (A t) (Ae t)))) i j)
        (Ici 0) t := fun k ↦ by
      have hd := hasDerivWithinAt_matrix_iff.mp
        (hasDerivWithinAt_densityOfPure_schrodinger P omega1 (P.couplingAmp (A t) (Ae t))
          ((hODE t ht).2.2 k).1 ((hODE t ht).2.2 k).2) i j
      exact hd.const_smul (p k : ℂ)
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
    refine (hsum.congr (fun u _ ↦ by
        simp [pureEnsembleDensity, Matrix.sum_apply, Matrix.smul_apply])
      (by simp [pureEnsembleDensity, Matrix.sum_apply, Matrix.smul_apply])).congr_deriv ?_
    simp only [pureEnsembleDensity, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

end PureAndMixedStates

end Papers.arxiv_2603_18772
