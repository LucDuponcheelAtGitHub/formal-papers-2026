module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Rahuldev Ghorai, "A
   structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order
   PDEs", arXiv:2609.05939, https://arxiv.org/abs/2609.05939. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05939.CombinedScheme

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IsLUB

/-!
# Relaxation-Limit Equations and Elimination Steps (`arXiv:2609.05939`)

This module formalizes the formal asymptotic-limit equations,
elimination of $\psi^*$, the reduced $(u, \mathbf{p})$ system, and elimination of $w^*$ from
Section 3.2 of Barthwal and Ghorai, *"A structure-preserving implicit-explicit method for a
hyperbolic approximation of fourth-order PDEs"* (`arXiv:2609.05939`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_05939.limit_scheme_u`,
  `Papers.arxiv_2609_05939.limit_scheme_u_leading`: combined and leading-order $u$ conservation
  equation.
* `Papers.arxiv_2609_05939.limit_scheme_ψ`,
  `Papers.arxiv_2609_05939.limit_scheme_q`,
  `Papers.arxiv_2609_05939.limit_scheme_w`,
  `Papers.arxiv_2609_05939.limit_scheme_p`: $\mathcal{O}(\epsilon)$ limit equations for
  $\psi, \mathbf{q}, w, \mathbf{p}$.
* `Papers.arxiv_2609_05939.limit_scheme_q_elim_ψ`,
  `Papers.arxiv_2609_05939.limit_scheme_p_reduced`,
  `Papers.arxiv_2609_05939.limit_scheme_q_elim_w`: eliminated $\psi^*$ and $w^*$ equations.

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * Eq. (3.15) (Eq. (3.15a)–(3.15e), L981–997):
    `limit_scheme_u`, `limit_scheme_u_leading`, `limit_scheme_ψ`, `limit_scheme_q`,
    `limit_scheme_w`, `limit_scheme_p`
  * Eq. (3.16) (L1001–1003): `limit_scheme_q_elim_ψ`
  * Eq. (3.17) (Eq. (3.17a)–(3.17b),
    L1011–1012): `limit_scheme_u`, `limit_scheme_p_reduced`
  * Eq. (3.18) (L1018–1020): `limit_scheme_q_elim_w`

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### Private Algebraic and Compactness Helper Lemmas -/

section Helpers

private lemma eq_zero_of_nonneg_le_mul_eps {a : ℝ} (K eps0 : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (heps0 : 0 < eps0) (h : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → a ≤ K * eps) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  let eps := min eps0 (a / (2 * (K + 1)))
  have h1 : 0 < eps := lt_min heps0 (div_pos hpos (by linarith))
  have hbound := h h1 (min_le_left _ _)
  have h3 : eps ≤ a / (2 * (K + 1)) := min_le_right _ _
  have hden : 0 < 2 * (K + 1) := by linarith
  have hlt : K * eps < a :=
    (mul_le_mul_of_nonneg_left h3 hK).trans_lt
      (by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith)
  linarith

private lemma eq_zero_of_abs_le_mul_eps {x : ℝ} (K eps0 : ℝ) (hK : 0 ≤ K) (heps0 : 0 < eps0)
    (h : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → |x| ≤ K * eps) : x = 0 :=
  abs_eq_zero.mp (eq_zero_of_nonneg_le_mul_eps K eps0 (abs_nonneg x) hK heps0 h)

private lemma abs_sub_le_of_bound {a b a0 b0 B B' C eps eps0 : ℝ}
    (hC : 0 ≤ C) (hle : eps ≤ eps0) (ha : |a - a0| ≤ C * eps) (hb : |b - b0| ≤ C * eps)
    (ha0 : |a0| ≤ B) (hb0 : |b0| ≤ B') :
    |a - b| ≤ B + B' + 2 * C * eps0 := by
  rw [show a - b = (a - a0) - (b - b0) + (a0 - b0) by ring]
  have ht1 := abs_add_le ((a - a0) - (b - b0)) (a0 - b0)
  have ht2 := abs_sub (a - a0) (b - b0); have ht3 := abs_sub a0 b0
  have hC_le : C * eps ≤ C * eps0 := mul_le_mul_of_nonneg_left hle hC
  linarith

private lemma norm_sub_le_of_bound {E : Type*} [NormedAddCommGroup E]
    {a b a0 b0 : E} {B B' C eps eps0 : ℝ}
    (hC : 0 ≤ C) (hle : eps ≤ eps0) (ha : ‖a - a0‖ ≤ C * eps) (hb : ‖b - b0‖ ≤ C * eps)
    (ha0 : ‖a0‖ ≤ B) (hb0 : ‖b0‖ ≤ B') :
    ‖a - b‖ ≤ B + B' + 2 * C * eps0 := by
  rw [show a - b = (a - a0) - (b - b0) + (a0 - b0) by abel]
  have ht1 := norm_add_le ((a - a0) - (b - b0)) (a0 - b0)
  have ht2 := norm_sub_le (a - a0) (b - b0); have ht3 := norm_sub_le a0 b0
  have hC_le : C * eps ≤ C * eps0 := mul_le_mul_of_nonneg_left hle hC
  linarith

private lemma compact_abs_bound_on_Icc {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) (hR : 0 ≤ R) :
    ∃ BP : ℝ, 0 ≤ BP ∧ ∀ x : ℝ, |x| ≤ R → |f x| ≤ BP := by
  obtain ⟨xm, -, hxm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨neg_nonpos.mpr hR, hR⟩⟩
    hf.abs.continuousOn
  exact ⟨|f xm|, abs_nonneg _, fun x hx ↦ hxm (abs_le.mp hx)⟩

end Helpers

/-! ### Asymptotic-Limit Equations (Eq. (3.15)–(3.18)) -/

section AsymptoticLimit

variable {d N : ℕ}

/-- Equation Eq. (3.15a) / Eq. (3.17a) (L982, L1011):
$(u^{n+1,(0)} - u^{n,(0)}) / \Delta t + \nabla_h^- \cdot \mathbf{q}^{*,n} =
r_1 \Delta_h \Pi^{*,n} + \mathcal{O}(\epsilon)$. -/
theorem limit_scheme_u {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Unext0 : GridState d N} {C eps0 : ℝ}
    (heps0_le : eps0 ≤ 1)
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) :
    ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0) (j : Fin d → ZMod N),
      |(Unext0.u j - Un0.u j) / S.dt + divBwd S.dx (Ustar eps).q j -
          (S.withEps eps hpos (hle.trans heps0_le)).r1 *
            laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k)) j| ≤
        (2 * C / S.dt) * eps := by
  intro eps hpos hle j
  have hcomb := (hStep hpos hle).combined_u j
  simp only [SchemeParams.withEps_dt, SchemeParams.withEps_dx] at hcomb
  have hsub : divBwd S.dx (Ustar eps).q j -
      (S.withEps eps hpos (hle.trans heps0_le)).r1 *
        laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k)) j =
      -(((Unext eps).u j - (Un eps).u j) / S.dt) := by linarith
  rw [show (Unext0.u j - Un0.u j) / S.dt + divBwd S.dx (Ustar eps).q j -
        (S.withEps eps hpos (hle.trans heps0_le)).r1 *
          laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k)) j =
      ((Unext0.u j - (Unext eps).u j) - (Un0.u j - (Un eps).u j)) / S.dt by
    calc _ = (Unext0.u j - Un0.u j) / S.dt + (divBwd S.dx (Ustar eps).q j -
            (S.withEps eps hpos (hle.trans heps0_le)).r1 *
              laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k)) j) := by ring
      _ = _ := by rw [hsub]; ring, abs_div, abs_of_pos S.dt_pos]
  have h1 : |Unext0.u j - (Unext eps).u j| ≤ C * eps := by
    rw [abs_sub_comm]; exact hUnext.u_bound hpos hle j
  have h2 : |Un0.u j - (Un eps).u j| ≤ C * eps := by
    rw [abs_sub_comm]; exact hUn.u_bound hpos hle j
  have hnum : |(Unext0.u j - (Unext eps).u j) - (Un0.u j - (Un eps).u j)| ≤ 2 * C * eps :=
    (abs_sub _ _).trans (by linarith)
  exact (div_le_div_of_nonneg_right hnum S.dt_pos.le).trans_eq (by ring)

/-- Exact leading-order conservation equation as $\epsilon \to 0$:
$(u^{n+1,(0)}_{\mathbf{j}} - u^{n,(0)}_{\mathbf{j}}) / \Delta t +
(\nabla_h^- \cdot \mathbf{q}^{*,(0)})_{\mathbf{j}} = 0$. -/
theorem limit_scheme_u_leading {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N} {C eps0 : ℝ}
    (heps0_le : eps0 ≤ 1) (hP_cont : Continuous P.pressure)
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) (j : Fin d → ZMod N) :
    (Unext0.u j - Un0.u j) / S.dt + divBwd S.dx Ustar0.q j = 0 := by
  let _ := S.neZeroN
  have hC := hUn.C_nonneg; have hdt := S.dt_pos; have hdx := S.dx_pos
  have hcu : 0 < S.cu := zero_lt_one.trans S.cu_gt_one
  let R := discreteLinftyNorm Ustar0.u + C * eps0
  obtain ⟨BP, hBP_nn, hBP⟩ := compact_abs_bound_on_Icc hP_cont R
    (add_nonneg (discreteLinftyNorm_nonneg _) (mul_nonneg hC hUstar.eps0_pos.le))
  let K := 2 * C / S.dt + (2 * (d : ℝ) / S.dx) * C +
    S.cu * S.dt * (4 * (d : ℝ) / S.dx ^ 2) * BP
  refine eq_zero_of_abs_le_mul_eps K eps0 (by positivity) hUn.eps0_pos fun {eps} hpos hle ↦ ?_
  have hu := limit_scheme_u heps0_le hStep hUn hUnext hpos hle j
  have hdiv : |divBwd S.dx (Ustar0.q - (Ustar eps).q) j| ≤ ((2 * (d : ℝ) / S.dx) * C) * eps :=
    (abs_divBwd_le S.dx_pos (v := Ustar0.q - (Ustar eps).q) (fun k ↦ by
      simp only [Pi.sub_apply]; rw [norm_sub_rev]; exact hUstar.q_bound hpos hle k) j).trans_eq
      (by ring)
  have hP_bdd : ∀ k, |P.pressure ((Ustar eps).u k)| ≤ BP := fun k ↦ hBP _ (by
    have ht := abs_add_le ((Ustar eps).u k - Ustar0.u k) (Ustar0.u k); rw [sub_add_cancel] at ht
    linarith [hUstar.u_bound hpos hle k, abs_le_discreteLinftyNorm Ustar0.u k,
      mul_le_mul_of_nonneg_left hle hC])
  have hlap : |(S.withEps eps hpos (hle.trans heps0_le)).r1 *
      laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k)) j| ≤
      (S.cu * S.dt * (4 * (d : ℝ) / S.dx ^ 2) * BP) * eps := by
    rw [SchemeParams.withEps_r1, abs_mul, abs_of_pos (mul_pos (mul_pos hcu hpos) hdt)]
    exact (mul_le_mul_of_nonneg_left (abs_laplacian_le S.dx_pos hP_bdd j)
      (by positivity)).trans_eq (by ring)
  rw [show (Unext0.u j - Un0.u j) / S.dt + divBwd S.dx Ustar0.q j =
      ((Unext0.u j - Un0.u j) / S.dt + divBwd S.dx (Ustar eps).q j -
        (S.withEps eps hpos (hle.trans heps0_le)).r1 *
          laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k)) j) +
        divBwd S.dx (Ustar0.q - (Ustar eps).q) j +
        (S.withEps eps hpos (hle.trans heps0_le)).r1 *
          laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k)) j by rw [divBwd_sub]; ring]
  have ht1 := abs_add_le
    (((Unext0.u j - Un0.u j) / S.dt + divBwd S.dx (Ustar eps).q j -
      (S.withEps eps hpos (hle.trans heps0_le)).r1 *
        laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k)) j) +
      divBwd S.dx (Ustar0.q - (Ustar eps).q) j)
    ((S.withEps eps hpos (hle.trans heps0_le)).r1 *
      laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k)) j)
  have ht2 := abs_add_le
    ((Unext0.u j - Un0.u j) / S.dt + divBwd S.dx (Ustar eps).q j -
      (S.withEps eps hpos (hle.trans heps0_le)).r1 *
        laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k)) j)
    (divBwd S.dx (Ustar0.q - (Ustar eps).q) j)
  calc _ ≤ (2 * C / S.dt) * eps + ((2 * (d : ℝ) / S.dx) * C) * eps +
          (S.cu * S.dt * (4 * (d : ℝ) / S.dx ^ 2) * BP) * eps := by linarith
    _ = K * eps := by simp only [K]; ring

/-- Equation Eq. (3.15b) (L985):
$w^*_{\mathbf{j}} + (\nabla_h^- \cdot \mathbf{q}^*)_{\mathbf{j}} = \mathcal{O}(\epsilon)$. -/
theorem limit_scheme_ψ {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N} {C eps0 : ℝ}
    (heps0_le : eps0 ≤ 1)
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) :
    ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      |(Ustar eps).w j + divBwd S.dx (Ustar eps).q j| ≤ Cψ * eps := by
  let _ := S.neZeroN
  have hC := hUn.C_nonneg; have he0 := hUn.eps0_pos; have hdt := S.dt_pos
  have hr2 := S.r2_pos; have hdx := S.dx_pos
  let Bψ := discreteLinftyNorm Ustar0.ψ + C * eps0
  let Bdiff := discreteLinftyNorm Unext0.ψ + discreteLinftyNorm Un0.ψ + 2 * C * eps0
  let Cψ := S.r2 * (4 * (d : ℝ) / S.dx ^ 2) * Bψ + Bdiff / S.dt
  have hBψ_nn : 0 ≤ Bψ := add_nonneg (discreteLinftyNorm_nonneg _) (by positivity)
  have hBdiff_nn : 0 ≤ Bdiff :=
    add_nonneg (add_nonneg (discreteLinftyNorm_nonneg _) (discreteLinftyNorm_nonneg _))
      (by positivity)
  refine ⟨Cψ, by positivity, fun {eps} hpos hle j ↦ ?_⟩
  have hcomb := (hStep hpos hle).combined_ψ j
  simp only [SchemeParams.withEps_dt, SchemeParams.withEps_eps, SchemeParams.withEps_dx,
    SchemeParams.withEps_r2] at hcomb
  have h1 : (1 / eps) * ((Ustar eps).w j + divBwd S.dx (Ustar eps).q j) =
      S.r2 * laplacian S.dx (Ustar eps).ψ j - ((Unext eps).ψ j - (Un eps).ψ j) / S.dt := by
    linarith
  rw [show (Ustar eps).w j + divBwd S.dx (Ustar eps).q j =
      eps * (S.r2 * laplacian S.dx (Ustar eps).ψ j - ((Unext eps).ψ j - (Un eps).ψ j) / S.dt) by
    rw [← h1]; field_simp [hpos.ne'], abs_mul, abs_of_pos hpos]
  have hψ_bdd : ∀ k, |(Ustar eps).ψ k| ≤ Bψ := fun k ↦ by
    have ht := abs_add_le ((Ustar eps).ψ k - Ustar0.ψ k) (Ustar0.ψ k); rw [sub_add_cancel] at ht
    linarith [hUstar.ψ_bound hpos hle k, abs_le_discreteLinftyNorm Ustar0.ψ k,
      mul_le_mul_of_nonneg_left hle hC]
  have hdiff_bdd := abs_sub_le_of_bound hC hle (hUnext.ψ_bound hpos hle j) (hUn.ψ_bound hpos hle j)
    (abs_le_discreteLinftyNorm Unext0.ψ j) (abs_le_discreteLinftyNorm Un0.ψ j)
  have hbr : |S.r2 * laplacian S.dx (Ustar eps).ψ j -
      ((Unext eps).ψ j - (Un eps).ψ j) / S.dt| ≤ Cψ :=
    (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos hr2, abs_div, abs_of_pos hdt]
      exact (add_le_add (mul_le_mul_of_nonneg_left (abs_laplacian_le S.dx_pos hψ_bdd j) hr2.le)
        (div_le_div_of_nonneg_right hdiff_bdd hdt.le)).trans_eq (by simp only [Cψ]; ring))
  exact (mul_le_mul_of_nonneg_left hbr hpos.le).trans_eq (mul_comm _ _)

/-- Equation Eq. (3.15c) (L988–990):
$\mathbf{q}^*_{\mathbf{j}} / \mathcal{M}^{n,(0)}_{\mathbf{j}} +
\nabla_h^+(\Pi^{n,(0)} + \psi^*)_{\mathbf{j}} - r (\Delta_h \mathbf{q}^*)_{\mathbf{j}} =
\mathcal{O}(\epsilon)$. -/
theorem limit_scheme_q {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N}
    {C eps0 L_M L_P M_low : ℝ}
    (heps0_le : eps0 ≤ 1) (hLM : 0 ≤ L_M) (hLP : 0 ≤ L_P) (hM_low : 0 < M_low)
    (hM_lip : ∀ a b : ℝ, |P.M a - P.M b| ≤ L_M * |a - b|)
    (hP_lip : ∀ a b : ℝ, |P.pressure a - P.pressure b| ≤ L_P * |a - b|)
    (hM0 : ∀ j : Fin d → ZMod N, M_low ≤ P.M (Un0.u j))
    (hMeps : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      M_low ≤ P.M ((Un eps).u j))
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖(1 / P.M (Un0.u j)) • (Ustar eps).q j +
          gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) + (Ustar eps).ψ k) j -
          S.r • vecLaplacian S.dx (Ustar eps).q j‖ ≤ Cq * eps := by
  let _ := S.neZeroN
  have hC := hUn.C_nonneg; have he0 := hUn.eps0_pos; have hdt := S.dt_pos; have hdx := S.dx_pos
  let Bq := vecSupNorm Ustar0.q + C * eps0
  let Bdiff := vecSupNorm Unext0.q + vecSupNorm Un0.q + 2 * C * eps0
  let Cq := Bdiff / S.dt + (L_M * C / M_low ^ 2) * Bq +
    (2 * Real.sqrt (d : ℝ) / S.dx) * (L_P * C)
  have hBq_nn : 0 ≤ Bq := add_nonneg (vecSupNorm_nonneg _) (by positivity)
  have hBdiff_nn : 0 ≤ Bdiff :=
    add_nonneg (add_nonneg (vecSupNorm_nonneg _) (vecSupNorm_nonneg _)) (by positivity)
  refine ⟨Cq, by positivity, fun {eps} hpos hle j ↦ ?_⟩
  have hstep := hStep hpos hle; have hcomb := hstep.combined_q j
  simp only [SchemeParams.withEps_dt, SchemeParams.withEps_eps, SchemeParams.withEps_dx,
    SchemeParams.withEps_r] at hcomb
  have hcomb_mul :
      (1 / P.M ((Un eps).u j)) • (Ustar eps).q j +
        gradFwd S.dx (fun k ↦ P.pressure ((Un eps).u k) + (Ustar eps).ψ k) j -
        S.r • vecLaplacian S.dx (Ustar eps).q j =
      -(eps / S.dt) • ((Unext eps).q j - (Un eps).q j) := by
    ext α
    have hα := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) hcomb
    rw [funext hstep.predictor.u_eq] at hα
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul] at hα ⊢
    field_simp [hpos.ne'] at hα ⊢; linarith
  have hgrad_diff :
      gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) + (Ustar eps).ψ k) j -
        gradFwd S.dx (fun k ↦ P.pressure ((Un eps).u k) + (Ustar eps).ψ k) j =
      gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - P.pressure ((Un eps).u k)) j := by
    rw [← gradFwd_sub]; congr 1; ext k; simp only [Pi.sub_apply]; ring
  rw [show (1 / P.M (Un0.u j)) • (Ustar eps).q j +
        gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) + (Ustar eps).ψ k) j -
        S.r • vecLaplacian S.dx (Ustar eps).q j =
      -(eps / S.dt) • ((Unext eps).q j - (Un eps).q j) +
        (1 / P.M (Un0.u j) - 1 / P.M ((Un eps).u j)) • (Ustar eps).q j +
        gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - P.pressure ((Un eps).u k)) j by
    rw [← hcomb_mul, ← hgrad_diff, sub_smul]; abel]
  have hterm1 : ‖-(eps / S.dt) • ((Unext eps).q j - (Un eps).q j)‖ ≤ (Bdiff / S.dt) * eps := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hpos hdt)]
    have hdq := norm_sub_le_of_bound hC hle (hUnext.q_bound hpos hle j) (hUn.q_bound hpos hle j)
      (norm_le_vecSupNorm Unext0.q j) (norm_le_vecSupNorm Un0.q j)
    exact (mul_le_mul_of_nonneg_left hdq (div_pos hpos hdt).le).trans_eq (by ring)
  have hterm2 : ‖(1 / P.M (Un0.u j) - 1 / P.M ((Un eps).u j)) • (Ustar eps).q j‖ ≤
      ((L_M * C / M_low ^ 2) * Bq) * eps := by
    rw [norm_smul, Real.norm_eq_abs]
    have hM0j := lt_of_lt_of_le hM_low (hM0 j)
    have hMepsj := lt_of_lt_of_le hM_low (hMeps hpos hle j)
    have hinv : |1 / P.M (Un0.u j) - 1 / P.M ((Un eps).u j)| ≤ (L_M * C / M_low ^ 2) * eps := by
      rw [show 1 / P.M (Un0.u j) - 1 / P.M ((Un eps).u j) =
          (P.M ((Un eps).u j) - P.M (Un0.u j)) / (P.M (Un0.u j) * P.M ((Un eps).u j)) by
        field_simp [hM0j.ne', hMepsj.ne'], abs_div, abs_of_pos (mul_pos hM0j hMepsj)]
      have hnum := (hM_lip _ _).trans (mul_le_mul_of_nonneg_left (hUn.u_bound hpos hle j) hLM)
      have hden : M_low ^ 2 ≤ P.M (Un0.u j) * P.M ((Un eps).u j) := by
        rw [sq]; exact mul_le_mul (hM0 j) (hMeps hpos hle j) hM_low.le hM0j.le
      exact ((div_le_div_of_nonneg_right hnum (mul_pos hM0j hMepsj).le).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM_low) hden)).trans_eq (by ring)
    have hq_bdd : ‖(Ustar eps).q j‖ ≤ Bq := by
      have ht := norm_add_le ((Ustar eps).q j - Ustar0.q j) (Ustar0.q j); rw [sub_add_cancel] at ht
      linarith [hUstar.q_bound hpos hle j, norm_le_vecSupNorm Ustar0.q j,
        mul_le_mul_of_nonneg_left hle hC]
    exact (mul_le_mul hinv hq_bdd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm3 : ‖gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - P.pressure ((Un eps).u k)) j‖ ≤
      ((2 * Real.sqrt (d : ℝ) / S.dx) * (L_P * C)) * eps := by
    have hP_bdd : ∀ k, |P.pressure (Un0.u k) - P.pressure ((Un eps).u k)| ≤ (L_P * C) * eps :=
      fun k ↦ (hP_lip _ _).trans (by
        rw [abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left (hUn.u_bound hpos hle k) hLP).trans_eq (by ring))
    exact (norm_gradFwd_le S.dx_pos (by positivity) hP_bdd j).trans_eq (by ring)
  have ht1 := norm_add_le
    (-(eps / S.dt) • ((Unext eps).q j - (Un eps).q j) +
      (1 / P.M (Un0.u j) - 1 / P.M ((Un eps).u j)) • (Ustar eps).q j)
    (gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - P.pressure ((Un eps).u k)) j)
  have ht2 := norm_add_le (-(eps / S.dt) • ((Unext eps).q j - (Un eps).q j))
    ((1 / P.M (Un0.u j) - 1 / P.M ((Un eps).u j)) • (Ustar eps).q j)
  have hCq_eq : Cq * eps = (Bdiff / S.dt) * eps + ((L_M * C / M_low ^ 2) * Bq) * eps +
      ((2 * Real.sqrt (d : ℝ) / S.dx) * (L_P * C)) * eps := by simp only [Cq]; ring
  linarith

/-- Equation Eq. (3.15d) (L991–994):
$\psi^*_{\mathbf{j}} + \gamma (\nabla_h^- \cdot \mathbf{p}^{n,(0)})_{\mathbf{j}} +
s (\Delta_h w^*)_{\mathbf{j}} = \mathcal{O}(\epsilon)$. -/
theorem limit_scheme_w {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Unext0 : GridState d N} {C eps0 : ℝ}
    (heps0_le : eps0 ≤ 1)
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      |(Ustar eps).ψ j + S.gamma * divBwd S.dx Un0.p j +
          S.s * laplacian S.dx (Ustar eps).w j| ≤ Cw * eps := by
  let _ := S.neZeroN
  have hC := hUn.C_nonneg; have he0 := hUn.eps0_pos; have hdt := S.dt_pos
  have hdx := S.dx_pos; have hg := S.gamma_pos
  let Bdiff := discreteLinftyNorm Unext0.w + discreteLinftyNorm Un0.w + 2 * C * eps0
  let Cw := Bdiff / S.dt + S.gamma * (2 * (d : ℝ) / S.dx) * C
  have hBdiff_nn : 0 ≤ Bdiff :=
    add_nonneg (add_nonneg (discreteLinftyNorm_nonneg _) (discreteLinftyNorm_nonneg _))
      (by positivity)
  refine ⟨Cw, by positivity, fun {eps} hpos hle j ↦ ?_⟩
  have hstep := hStep hpos hle; have hcomb := hstep.combined_w j
  simp only [SchemeParams.withEps_dt, SchemeParams.withEps_eps, SchemeParams.withEps_gamma,
    SchemeParams.withEps_dx, SchemeParams.withEps_s] at hcomb
  rw [funext hstep.predictor.p_eq_vec] at hcomb
  have h1 : (1 / eps) * ((Ustar eps).ψ j + S.gamma * divBwd S.dx (Un eps).p j +
      S.s * laplacian S.dx (Ustar eps).w j) = ((Unext eps).w j - (Un eps).w j) / S.dt := by
    linarith
  have hident : (Ustar eps).ψ j + S.gamma * divBwd S.dx (Un eps).p j +
      S.s * laplacian S.dx (Ustar eps).w j =
      (eps / S.dt) * ((Unext eps).w j - (Un eps).w j) := by
    calc _ = eps * ((1 / eps) * ((Ustar eps).ψ j + S.gamma * divBwd S.dx (Un eps).p j +
            S.s * laplacian S.dx (Ustar eps).w j)) := by field_simp [hpos.ne']
      _ = _ := by rw [h1]; ring
  rw [show (Ustar eps).ψ j + S.gamma * divBwd S.dx Un0.p j + S.s * laplacian S.dx (Ustar eps).w j =
      (eps / S.dt) * ((Unext eps).w j - (Un eps).w j) +
        S.gamma * divBwd S.dx (Un0.p - (Un eps).p) j by rw [divBwd_sub]; linarith]
  have hdiff_bdd := abs_sub_le_of_bound hC hle (hUnext.w_bound hpos hle j) (hUn.w_bound hpos hle j)
    (abs_le_discreteLinftyNorm Unext0.w j) (abs_le_discreteLinftyNorm Un0.w j)
  have hdiv_bdd := abs_divBwd_le S.dx_pos (v := Un0.p - (Un eps).p) (fun k ↦ by
    simp only [Pi.sub_apply]; rw [norm_sub_rev]; exact hUn.p_bound hpos hle k) j
  refine (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hpos hdt), abs_of_pos hg]
    exact (add_le_add (mul_le_mul_of_nonneg_left hdiff_bdd (div_pos hpos hdt).le)
      (mul_le_mul_of_nonneg_left hdiv_bdd hg.le)).trans_eq (by simp only [Cw]; ring))

/-- Equation Eq. (3.15e) (L995):
$(\mathbf{p}^{n+1,(0)} - \mathbf{p}^{n,(0)}) / \Delta t - (\nabla_h^+ w^*)_{\mathbf{j}} =
r_3 (\Delta_h \mathbf{p}^{n,(0)})_{\mathbf{j}} + \mathcal{O}(\epsilon)$. -/
theorem limit_scheme_p {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Unext0 : GridState d N} {C eps0 : ℝ}
    (heps0_le : eps0 ≤ 1)
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ∀ j : Fin d → ZMod N,
        ‖(1 / S.dt) • (Unext0.p j - Un0.p j) - gradFwd S.dx (Ustar eps).w j -
            (S.withEps eps hpos (hle.trans heps0_le)).r3 • vecLaplacian S.dx Un0.p j‖ ≤
          Cp * eps := by
  have hC := hUn.C_nonneg; have he0 := hUn.eps0_pos; have hdt := S.dt_pos
  have hdx := S.dx_pos; have hg := S.gamma_pos; have hcp : 0 ≤ S.cp := by linarith [S.cp_gt_one]
  let r3_max := S.cp * eps0 * (d : ℝ) * S.gamma * S.dt
  let Cp := 2 * C / S.dt + r3_max * (4 * (d : ℝ) * Real.sqrt (d : ℝ) / S.dx ^ 2) * C
  refine ⟨Cp, by positivity, fun {eps} hpos hle j ↦ ?_⟩
  have hstep := hStep hpos hle; have hcomb := hstep.combined_p j
  simp only [SchemeParams.withEps_dt, SchemeParams.withEps_dx] at hcomb
  rw [funext hstep.predictor.p_eq_vec] at hcomb
  let r3e := (S.withEps eps hpos (hle.trans heps0_le)).r3
  have hr3_le : r3e ≤ r3_max := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hcp) (Nat.cast_nonneg d)) hg.le)
    hdt.le
  have hgrad : gradFwd S.dx (Ustar eps).w j =
      (1 / S.dt) • ((Unext eps).p j - (Un eps).p j) - r3e • vecLaplacian S.dx (Un eps).p j := by
    rw [← hcomb]; abel
  rw [show (1 / S.dt) • (Unext0.p j - Un0.p j) - gradFwd S.dx (Ustar eps).w j -
        r3e • vecLaplacian S.dx Un0.p j =
      (1 / S.dt) • ((Unext0.p j - (Unext eps).p j) - (Un0.p j - (Un eps).p j)) +
        r3e • vecLaplacian S.dx ((Un eps).p - Un0.p) j by
    rw [hgrad, vecLaplacian_sub]; simp only [smul_sub]; abel]
  have h1 : ‖(1 / S.dt) • ((Unext0.p j - (Unext eps).p j) - (Un0.p j - (Un eps).p j))‖ ≤
      (2 * C / S.dt) * eps := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hdt)]
    have ha : ‖Unext0.p j - (Unext eps).p j‖ ≤ C * eps := by
      rw [norm_sub_rev]; exact hUnext.p_bound hpos hle j
    have hb : ‖Un0.p j - (Un eps).p j‖ ≤ C * eps := by
      rw [norm_sub_rev]; exact hUn.p_bound hpos hle j
    have hsub : ‖(Unext0.p j - (Unext eps).p j) - (Un0.p j - (Un eps).p j)‖ ≤ 2 * C * eps :=
      (norm_sub_le _ _).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hsub (one_div_pos.mpr hdt).le).trans_eq (by ring)
  have h2 : ‖r3e • vecLaplacian S.dx ((Un eps).p - Un0.p) j‖ ≤
      (r3_max * (4 * (d : ℝ) * Real.sqrt (d : ℝ) / S.dx ^ 2) * C) * eps := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (SchemeParams.r3_pos _)]
    have hvl := norm_vecLaplacian_le S.dx_pos (by positivity) (fun k ↦ hUn.p_bound hpos hle k) j
    exact (mul_le_mul hr3_le hvl (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht := norm_add_le ((1 / S.dt) • ((Unext0.p j - (Unext eps).p j) -
    (Un0.p j - (Un eps).p j))) (r3e • vecLaplacian S.dx ((Un eps).p - Un0.p) j)
  have hCp_eq : Cp * eps = (2 * C / S.dt) * eps +
      (r3_max * (4 * (d : ℝ) * Real.sqrt (d : ℝ) / S.dx ^ 2) * C) * eps := by simp only [Cp]; ring
  linarith

/-- Equation Eq. (3.16) (L1001–1003), eliminating $\psi^*$:
$\mathbf{q}^*_{\mathbf{j}} / \mathcal{M}^{n,(0)}_{\mathbf{j}} =
-\nabla_h^+(\Pi^{n,(0)} - \gamma \nabla_h^- \cdot \mathbf{p}^{n,(0)} - s \Delta_h w^*)_{\mathbf{j}}
+ r (\Delta_h \mathbf{q}^*)_{\mathbf{j}} + \mathcal{O}(\epsilon)$. -/
theorem limit_scheme_q_elim_ψ {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N}
    {C eps0 L_M L_P M_low : ℝ}
    (heps0_le : eps0 ≤ 1) (hLM : 0 ≤ L_M) (hLP : 0 ≤ L_P) (hM_low : 0 < M_low)
    (hM_lip : ∀ a b : ℝ, |P.M a - P.M b| ≤ L_M * |a - b|)
    (hP_lip : ∀ a b : ℝ, |P.pressure a - P.pressure b| ≤ L_P * |a - b|)
    (hM0 : ∀ j : Fin d → ZMod N, M_low ≤ P.M (Un0.u j))
    (hMeps : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      M_low ≤ P.M ((Un eps).u j))
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖(1 / P.M (Un0.u j)) • (Ustar eps).q j -
          (-gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) -
              S.gamma * divBwd S.dx Un0.p k -
              S.s * laplacian S.dx (Ustar eps).w k) j +
            S.r • vecLaplacian S.dx (Ustar eps).q j)‖ ≤ C1 * eps := by
  obtain ⟨Cq, hCq_nn, hq⟩ :=
    limit_scheme_q heps0_le hLM hLP hM_low hM_lip hP_lip hM0 hMeps hStep hUn hUstar hUnext
  obtain ⟨Cw, hCw_nn, hw⟩ := limit_scheme_w heps0_le hStep hUn hUnext
  have hdx := S.dx_pos; let C1 := Cq + (2 * Real.sqrt (d : ℝ) / S.dx) * Cw
  refine ⟨C1, by positivity, fun {eps} hpos hle j ↦ ?_⟩
  let ew : (Fin d → ZMod N) → ℝ := fun k ↦
    (Ustar eps).ψ k + S.gamma * divBwd S.dx Un0.p k + S.s * laplacian S.dx (Ustar eps).w k
  have hgrad_rew :
      gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - S.gamma * divBwd S.dx Un0.p k -
          S.s * laplacian S.dx (Ustar eps).w k) j =
        gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) + (Ustar eps).ψ k) j -
          gradFwd S.dx ew j := by
    rw [← gradFwd_sub]; congr 1; ext k; simp only [Pi.sub_apply, ew]; ring
  rw [show (1 / P.M (Un0.u j)) • (Ustar eps).q j -
        (-gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - S.gamma * divBwd S.dx Un0.p k -
            S.s * laplacian S.dx (Ustar eps).w k) j +
          S.r • vecLaplacian S.dx (Ustar eps).q j) =
      ((1 / P.M (Un0.u j)) • (Ustar eps).q j +
        gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) + (Ustar eps).ψ k) j -
        S.r • vecLaplacian S.dx (Ustar eps).q j) - gradFwd S.dx ew j by rw [hgrad_rew]; abel]
  have hew_grad : ‖gradFwd S.dx ew j‖ ≤ ((2 * Real.sqrt (d : ℝ) / S.dx) * Cw) * eps :=
    (norm_gradFwd_le S.dx_pos (by positivity) (hw hpos hle) j).trans_eq (by ring)
  exact (norm_sub_le _ _).trans
    ((add_le_add (hq hpos hle j) hew_grad).trans_eq (by simp only [C1]; ring))

/-- Reduced equation Eq. (3.17b) (L1012):
$(\mathbf{p}^{n+1,(0)} - \mathbf{p}^{n,(0)}) / \Delta t -
\nabla_h^+((u^{n+1,(0)} - u^{n,(0)}) / \Delta t) =
r_3 \Delta_h \mathbf{p}^{n,(0)} - r_1 \nabla_h^+(\Delta_h \Pi^{*,n}) + \mathcal{O}(\epsilon)$. -/
theorem limit_scheme_p_reduced {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N} {C eps0 : ℝ}
    (heps0_le : eps0 ≤ 1)
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ∀ j : Fin d → ZMod N,
        ‖(1 / S.dt) • (Unext0.p j - Un0.p j) -
            gradFwd S.dx (fun k ↦ (Unext0.u k - Un0.u k) / S.dt) j -
            ((S.withEps eps hpos (hle.trans heps0_le)).r3 • vecLaplacian S.dx Un0.p j -
              (S.withEps eps hpos (hle.trans heps0_le)).r1 •
                gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k))) j)‖ ≤
          C2 * eps := by
  obtain ⟨Cψ, hCψ_nn, hψ⟩ := limit_scheme_ψ heps0_le hStep hUn hUstar hUnext
  obtain ⟨Cp, hCp_nn, hp⟩ := limit_scheme_p heps0_le hStep hUn hUnext
  have hC := hUn.C_nonneg; have hdt := S.dt_pos; have hdx := S.dx_pos
  let C2 := Cp + (2 * Real.sqrt (d : ℝ) / S.dx) * (Cψ + 2 * C / S.dt)
  refine ⟨C2, by positivity, fun {eps} hpos hle j ↦ ?_⟩
  let r1e := (S.withEps eps hpos (hle.trans heps0_le)).r1
  let r3e := (S.withEps eps hpos (hle.trans heps0_le)).r3
  let ew_diff : (Fin d → ZMod N) → ℝ := fun k ↦
    ((Ustar eps).w k + divBwd S.dx (Ustar eps).q k) -
      ((Unext0.u k - Un0.u k) / S.dt + divBwd S.dx (Ustar eps).q k -
        r1e * laplacian S.dx (fun m ↦ P.pressure ((Ustar eps).u m)) k)
  have hew_bdd : ∀ k, |ew_diff k| ≤ (Cψ + 2 * C / S.dt) * eps := fun k ↦
    (abs_sub _ _).trans (by
      have hu := limit_scheme_u heps0_le hStep hUn hUnext hpos hle k
      linarith [hψ hpos hle k])
  have hw_fun : (Ustar eps).w = fun k ↦
      (Unext0.u k - Un0.u k) / S.dt -
        r1e * laplacian S.dx (fun m ↦ P.pressure ((Ustar eps).u m)) k + ew_diff k := by
    ext k; simp only [ew_diff]; ring
  have hgrad_w :
      gradFwd S.dx (Ustar eps).w j =
        gradFwd S.dx (fun k ↦ (Unext0.u k - Un0.u k) / S.dt) j -
          r1e • gradFwd S.dx (laplacian S.dx (fun m ↦ P.pressure ((Ustar eps).u m))) j +
          gradFwd S.dx ew_diff j := by
    rw [hw_fun]; ext α
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gradFwd_apply,
      diffFwd_apply]; ring
  rw [show (1 / S.dt) • (Unext0.p j - Un0.p j) -
        gradFwd S.dx (fun k ↦ (Unext0.u k - Un0.u k) / S.dt) j -
        (r3e • vecLaplacian S.dx Un0.p j -
          r1e • gradFwd S.dx (laplacian S.dx (fun k ↦ P.pressure ((Ustar eps).u k))) j) =
      ((1 / S.dt) • (Unext0.p j - Un0.p j) - gradFwd S.dx (Ustar eps).w j -
        r3e • vecLaplacian S.dx Un0.p j) + gradFwd S.dx ew_diff j by rw [hgrad_w]; abel]
  have hgrad_bdd : ‖gradFwd S.dx ew_diff j‖ ≤
      ((2 * Real.sqrt (d : ℝ) / S.dx) * (Cψ + 2 * C / S.dt)) * eps :=
    (norm_gradFwd_le S.dx_pos (by positivity) hew_bdd j).trans_eq (by ring)
  exact (norm_add_le _ _).trans
    ((add_le_add (hp hpos hle j) hgrad_bdd).trans_eq (by simp only [C2]; ring))

/-- Equation Eq. (3.18) (L1018–1020), eliminating $w^*$:
$\mathbf{q}^{*,n}_{\mathbf{j}} / \mathcal{M}^{n,(0)}_{\mathbf{j}} =
-\nabla_h^+(\Pi^{n,(0)} - \gamma \nabla_h^- \cdot \mathbf{p}^{n,(0)} +
s \Delta_h (\nabla_h^- \cdot \mathbf{q}^{*,n}))_{\mathbf{j}} +
r (\Delta_h \mathbf{q}^{*,n})_{\mathbf{j}} + \mathcal{O}(\epsilon)$. -/
theorem limit_scheme_q_elim_w {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : ℝ → GridState d N} {Un0 Ustar0 Unext0 : GridState d N}
    {C eps0 L_M L_P M_low : ℝ}
    (heps0_le : eps0 ≤ 1) (hLM : 0 ≤ L_M) (hLP : 0 ≤ L_P) (hM_low : 0 < M_low)
    (hM_lip : ∀ a b : ℝ, |P.M a - P.M b| ≤ L_M * |a - b|)
    (hP_lip : ∀ a b : ℝ, |P.pressure a - P.pressure b| ≤ L_P * |a - b|)
    (hM0 : ∀ j : Fin d → ZMod N, M_low ≤ P.M (Un0.u j))
    (hMeps : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      M_low ≤ P.M ((Un eps).u j))
    (hStep : ∀ {eps : ℝ} (hpos : 0 < eps) (hle : eps ≤ eps0),
      ImexStep P (S.withEps eps hpos (hle.trans heps0_le)) (Un eps) (Ustar eps) (Unext eps))
    (hUn : AsymptoticExpansion Un Un0 C eps0)
    (hUstar : AsymptoticExpansion Ustar Ustar0 C eps0)
    (hUnext : AsymptoticExpansion Unext Unext0 C eps0) :
    ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ j : Fin d → ZMod N,
      ‖(1 / P.M (Un0.u j)) • (Ustar eps).q j -
          (-gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) -
              S.gamma * divBwd S.dx Un0.p k +
              S.s * laplacian S.dx (divBwd S.dx (Ustar eps).q) k) j +
            S.r • vecLaplacian S.dx (Ustar eps).q j)‖ ≤ C3 * eps := by
  obtain ⟨C1, hC1_nn, hq1⟩ :=
    limit_scheme_q_elim_ψ heps0_le hLM hLP hM_low hM_lip hP_lip hM0 hMeps hStep hUn hUstar hUnext
  obtain ⟨Cψ, hCψ_nn, hψ⟩ := limit_scheme_ψ heps0_le hStep hUn hUstar hUnext
  have hdx := S.dx_pos; have hs := S.s_pos
  let C3 := C1 + S.s * (2 * Real.sqrt (d : ℝ) / S.dx) * (4 * (d : ℝ) / S.dx ^ 2) * Cψ
  refine ⟨C3, by positivity, fun {eps} hpos hle j ↦ ?_⟩
  let eψ : (Fin d → ZMod N) → ℝ := fun k ↦ (Ustar eps).w k + divBwd S.dx (Ustar eps).q k
  have hlap_rew : ∀ k, S.s * laplacian S.dx (divBwd S.dx (Ustar eps).q) k =
      -S.s * laplacian S.dx (Ustar eps).w k + S.s * laplacian S.dx eψ k := fun k ↦ by
    have hfun : divBwd S.dx (Ustar eps).q = eψ - (Ustar eps).w := by
      ext m; simp only [Pi.sub_apply, eψ]; ring
    rw [hfun, laplacian_sub]; ring
  have hgrad_rew :
      gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - S.gamma * divBwd S.dx Un0.p k +
          S.s * laplacian S.dx (divBwd S.dx (Ustar eps).q) k) j =
        gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - S.gamma * divBwd S.dx Un0.p k -
            S.s * laplacian S.dx (Ustar eps).w k) j +
          S.s • gradFwd S.dx (laplacian S.dx eψ) j := by
    ext α; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradFwd_apply, diffFwd_apply,
      hlap_rew]; ring
  rw [show (1 / P.M (Un0.u j)) • (Ustar eps).q j -
        (-gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - S.gamma * divBwd S.dx Un0.p k +
            S.s * laplacian S.dx (divBwd S.dx (Ustar eps).q) k) j +
          S.r • vecLaplacian S.dx (Ustar eps).q j) =
      ((1 / P.M (Un0.u j)) • (Ustar eps).q j -
        (-gradFwd S.dx (fun k ↦ P.pressure (Un0.u k) - S.gamma * divBwd S.dx Un0.p k -
            S.s * laplacian S.dx (Ustar eps).w k) j +
          S.r • vecLaplacian S.dx (Ustar eps).q j)) +
        S.s • gradFwd S.dx (laplacian S.dx eψ) j by rw [hgrad_rew]; abel]
  have hlap_eψ : ∀ k, |laplacian S.dx eψ k| ≤ ((4 * (d : ℝ) / S.dx ^ 2) * Cψ) * eps := fun k ↦
    (abs_laplacian_le S.dx_pos (hψ hpos hle) k).trans_eq (by ring)
  have hgrad_eψ : ‖S.s • gradFwd S.dx (laplacian S.dx eψ) j‖ ≤
      (S.s * (2 * Real.sqrt (d : ℝ) / S.dx) * (4 * (d : ℝ) / S.dx ^ 2) * Cψ) * eps := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left
      (norm_gradFwd_le S.dx_pos (by positivity) hlap_eψ j) hs.le).trans_eq (by ring)
  exact (norm_add_le _ _).trans
    ((add_le_add (hq1 hpos hle j) hgrad_eψ).trans_eq (by simp only [C3]; ring))

end AsymptoticLimit

end Papers.arxiv_2609_05939
