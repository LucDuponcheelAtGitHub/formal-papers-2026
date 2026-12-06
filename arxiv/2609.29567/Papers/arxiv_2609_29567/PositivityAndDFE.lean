module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A Mathematical Study of
   an SIS Epidemic Model: Global Asymptotic Stability Analysis and Construction of Nonstandard
   Numerical Schemes", arXiv:2609.29567, https://arxiv.org/abs/2609.29567. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29567.Model

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Strict Positivity and Global Asymptotic Stability of the Disease-Free Equilibrium

This module formalizes Theorem 2.1 and both global asymptotic stability proofs of Theorem 2.3 from
Section 2 of Manh Tuan Hoang, *A Mathematical Study of an SIS Epidemic Model: Global Asymptotic
Stability Analysis and Construction of Nonstandard Numerical Schemes* (`arXiv:2609.29567`),
under standard Lean axioms:

1. **Strict positivity (`strictPos_of_isGlobalForwardODESol`)**: If $S(0) \ge 0$ and $I(0) > 0$,
   then $S(t) > 0$ and $I(t) > 0$ for all $t > 0$.
2. **Global asymptotic stability of the DFE via Lyapunov function (`dfeLyapunov`,
   `dfeLyapunovExt`, `isGloballyAsymptoticallyStableIn_dfe_lyapunov`,
   `isGloballyAsymptoticallyStable_dfe_lyapunov`)**: When $\mathcal{R}_0 < 1$, the quadratic-linear
   Lyapunov function $V(I, N) = l_1 I + \frac{1}{2} l_2 (N - \Lambda/\mu)^2$ establishes global
   asymptotic stability of $\widehat{E}_0$ in $\widehat{\Omega}$ and $E_0$ in $\Omega$ and
   $\mathbb{R}_+^2$ via LaSalle's invariance principle.
3. **Global asymptotic stability of the DFE via the Castillo–Chavez–Feng–Huang criterion
   (`castilloChavez_H1_globalStability`, `castilloChavezA`, `castilloChavezGHat`,
   `castilloChavez_H2_decomposition`, `isGloballyAsymptoticallyStable_dfe_castilloChavez`)**:
   Verification of hypotheses `(H1)` and `(H2)` in $(X, Z) = (N, I)$ coordinates and direct
   comparison proof that every solution in $\mathbb{R}_+^2$ converges to $E_0$ when
   $\mathcal{R}_0 < 1$.

## Main declarations

* `Papers.arxiv_2609_29567.strictPos_of_isGlobalForwardODESol`: strict positivity for $t > 0$
  when $S(0) \ge 0$ and $I(0) > 0$.
* `Papers.arxiv_2609_29567.dfeLyapunov`, `Papers.arxiv_2609_29567.dfeLyapunovExt`,
  `Papers.arxiv_2609_29567.dfeLyapunov_lieDeriv_eq`,
  `Papers.arxiv_2609_29567.hasDerivWithinAt_dfeLyapunov`,
  `Papers.arxiv_2609_29567.isGloballyAsymptoticallyStableIn_dfe_lyapunov`,
  `Papers.arxiv_2609_29567.isGloballyAsymptoticallyStable_dfe_lyapunov`,
  `Papers.arxiv_2609_29567.isGloballyAsymptoticallyStable_nonnegQuadrant_dfe_lyapunov`:
  Lyapunov function and global asymptotic stability of the DFE when $\mathcal{R}_0 < 1$.
* `Papers.arxiv_2609_29567.castilloChavez_H1_globalStability`,
  `Papers.arxiv_2609_29567.castilloChavezA`, `Papers.arxiv_2609_29567.castilloChavezGHat`,
  `Papers.arxiv_2609_29567.castilloChavez_H2_decomposition`,
  `Papers.arxiv_2609_29567.isGloballyAsymptoticallyStable_dfe_castilloChavez`,
  `Papers.arxiv_2609_29567.isGloballyAsymptoticallyStable_nonnegQuadrant_dfe_castilloChavez`:
  Castillo–Chavez–Feng–Huang `(H1)`/`(H2)` decomposition and global asymptotic stability of the
  DFE when $\mathcal{R}_0 < 1$.

## Source correspondence

- Compiled source: `Hoang_BookChapter_August2026.tex`
  (`arXiv:2609.29567`):
  - Section 2, Theorem 2.1 (`\label{Theorem1}`, lines 259–286):
    `strictPos_of_isGlobalForwardODESol`.
  - Section 2, Theorem 2.3, Proof 1 (`\label{Theorem3}`, lines 326–371):
    `dfeLyapunov`, `dfeLyapunovExt`, `dfeLyapunov_lieDeriv_eq`, `hasDerivWithinAt_dfeLyapunov`,
    `isGloballyAsymptoticallyStableIn_dfe_lyapunov`, `isGloballyAsymptoticallyStable_dfe_lyapunov`.
  - Section 2, Theorem 2.3, Proof 2 (`\label{Theorem3}`, lines 377–427):
    `castilloChavez_H1_globalStability`, `castilloChavezA`, `castilloChavezGHat`,
    `castilloChavez_H2_decomposition`, `isGloballyAsymptoticallyStable_dfe_castilloChavez`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2609_29567

private lemma tendsto_mul_exp_neg_shift (C r T : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-r * (t - T))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -r * (t - T)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith)
      (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)

/-! ### 1. Strict Positivity of Solutions (`S(0) ≥ 0, I(0) > 0 → S(t) > 0, I(t) > 0`) -/

/-- If `S(0) ≥ 0` and `I(0) > 0`, then every global forward ODE solution `(S(t), I(t))` of
`sisField p` satisfies `S(t) > 0` and `I(t) > 0` for all `t > 0`. -/
theorem strictPos_of_isGlobalForwardODESol {p : SISParams} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hS0 : 0 ≤ (x 0).1) (hI0 : 0 < (x 0).2) :
    ∀ t > 0, 0 < (x t).1 ∧ 0 < (x t).2 := by
  have hnonneg := nonneg_of_isGlobalForwardODESol hx hS0 hI0.le
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx.2.2 s hs).continuousWithinAt
  intro t ht
  have hI_pos : 0 < (x t).2 := by
    let c : ℝ → ℝ := fun τ ↦
      p.β * (x τ).1 / satDenom p.b ((x τ).1 + (x τ).2) - (p.μ + p.δ + p.γ)
    have hden_pos : ∀ τ ∈ Icc 0 t, 0 < satDenom p.b ((x τ).1 + (x τ).2) := fun τ hτ ↦
      satDenom_pos p.b_pos (by have h := hnonneg τ hτ.1; linarith [h.1, h.2])
    have hc_cont : ContinuousOn c (Icc 0 t) := by
      have hx1 : ContinuousOn (fun τ ↦ (x τ).1) (Icc 0 t) :=
        continuous_fst.comp_continuousOn (hx_cont.mono Icc_subset_Ici_self)
      have hx2 : ContinuousOn (fun τ ↦ (x τ).2) (Icc 0 t) :=
        continuous_snd.comp_continuousOn (hx_cont.mono Icc_subset_Ici_self)
      have hden_cont : ContinuousOn (fun τ ↦ satDenom p.b ((x τ).1 + (x τ).2)) (Icc 0 t) :=
        ((continuousOn_const.add (continuousOn_const.mul (hx1.add hx2))).add
          (Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.add (continuousOn_const.mul (hx1.add hx2)))))
      exact ((continuousOn_const.mul hx1).div hden_cont
        (fun τ hτ ↦ (hden_pos τ hτ).ne')).sub continuousOn_const
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
    let K : ℝ := max M 0
    let v : ℝ → ℝ := fun τ ↦ (x 0).2 * Real.exp (-K * τ) - (x τ).2
    have hv_cont : ContinuousOn v (Icc 0 t) :=
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id))).sub
        (continuous_snd.comp_continuousOn (hx_cont.mono Icc_subset_Ici_self))
    have hv_der : ∀ s ∈ Ico 0 t, HasDerivWithinAt v
        ((x 0).2 * (-K * Real.exp (-K * s)) - c s * (x s).2) (Ici s) s := by
      intro s hs
      have hexp_d : HasDerivAt (fun τ ↦ (x 0).2 * Real.exp (-K * τ))
          ((x 0).2 * (-K * Real.exp (-K * s))) s := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -K * τ) (-K) s := by
          simpa using (hasDerivAt_id s).const_mul (-K)
        simpa [mul_comm, mul_left_comm, mul_assoc] using (hlin.exp).const_mul (x 0).2
      have hI_d0 : HasDerivWithinAt (fun τ ↦ (x τ).2) (sisField p (x s)).2 (Ici 0) s :=
        (hx.2.2 s hs.1).snd
      have hI_d : HasDerivWithinAt (fun τ ↦ (x τ).2) (c s * (x s).2) (Ici s) s := by
        convert hI_d0.mono (Ici_subset_Ici.mpr hs.1) using 1
        dsimp [c]; rw [sisField_snd p (x s).1 (x s).2, satDenom_apply]; ring
      exact hexp_d.hasDerivWithinAt.sub hI_d
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := K)
      hv_cont hv_der
      (fun s hs ↦ by
        have habs := hM s ⟨hs.1, hs.2.le⟩
        rw [Real.norm_eq_abs, abs_le] at habs
        have hcs : -K ≤ c s := by linarith [le_max_left M 0]
        have hIs : 0 ≤ (x s).2 := (hnonneg s hs.1).2
        change (x 0).2 * (-K * Real.exp (-K * s)) - c s * (x s).2 ≤
          -K * ((x 0).2 * Real.exp (-K * s) - (x s).2)
        nlinarith)
      ⟨ht.le, le_rfl⟩
    have hv0 : v 0 = 0 := by simp [v]
    rw [hv0, zero_mul] at hgr
    dsimp [v] at hgr
    have hlb : 0 < (x 0).2 * Real.exp (-K * t) := mul_pos hI0 (Real.exp_pos _)
    linarith
  refine ⟨?_, hI_pos⟩
  by_contra hS_not
  have hS_eq : (x t).1 = 0 := le_antisymm (not_lt.mp hS_not) (hnonneg t ht.le).1
  have hS_min : IsLocalMin (fun τ ↦ (x τ).1) t := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    exact ⟨Ici 0, Ici_mem_nhds ht, fun τ hτ ↦ by rw [hS_eq]; exact (hnonneg τ hτ).1⟩
  have hS_d0 : HasDerivWithinAt (fun τ ↦ (x τ).1) (sisField p (x t)).1 (Ici 0) t :=
    (hx.2.2 t ht.le).fst
  have hder0 : (sisField p (x t)).1 = 0 :=
    hS_min.hasDerivAt_eq_zero (hS_d0.hasDerivAt (Ici_mem_nhds ht))
  have hpos_rhs : 0 < (sisField p (x t)).1 := by
    rw [sisField_fst]
    simp only [hS_eq, mul_zero, zero_mul, zero_div, sub_zero]
    have hΛ := p.Λ_pos
    have hγ := p.γ_nonneg
    nlinarith
  linarith

/-! ### 2. Castillo–Chavez–Feng–Huang `(H1)`/`(H2)` Decomposition and Local Stability of DFE -/

/-- Stability threshold coefficient `A = D_Z G(X^*, 0) = β * (Λ / μ) / h(Λ / μ) - (μ + δ + γ)`
in the Castillo–Chavez–Feng–Huang decomposition. -/
@[expose] noncomputable def castilloChavezA (p : SISParams) : ℝ :=
  p.β * (p.Λ / p.μ) / satDenom p.b (p.Λ / p.μ) - (p.μ + p.δ + p.γ)

theorem castilloChavezA_def (p : SISParams) :
    castilloChavezA p = p.β * (p.Λ / p.μ) / satDenom p.b (p.Λ / p.μ) - (p.μ + p.δ + p.γ) := rfl

@[simp] theorem castilloChavezA_apply (p : SISParams) :
    castilloChavezA p = p.β * (p.Λ / p.μ) / satDenom p.b (p.Λ / p.μ) - (p.μ + p.δ + p.γ) := rfl

/-- Nonlinear remainder `Ĝ(I, N) = β * I^2 / h(N) + β * I * (N₀ / h(N₀) - N / h(N))` in the
Castillo–Chavez–Feng–Huang decomposition `G(N, I) = A * I - Ĝ(I, N)`. -/
@[expose] noncomputable def castilloChavezGHat (p : SISParams) (I N : ℝ) : ℝ :=
  p.β * I ^ 2 / satDenom p.b N + p.β * I * (satRatio p.b (p.Λ / p.μ) - satRatio p.b N)

theorem castilloChavezGHat_def (p : SISParams) (I N : ℝ) :
    castilloChavezGHat p I N =
      p.β * I ^ 2 / satDenom p.b N + p.β * I * (satRatio p.b (p.Λ / p.μ) - satRatio p.b N) := rfl

@[simp] theorem castilloChavezGHat_apply (p : SISParams) (I N : ℝ) :
    castilloChavezGHat p I N =
      p.β * I ^ 2 / satDenom p.b N + p.β * I * (satRatio p.b (p.Λ / p.μ) - satRatio p.b N) := rfl

/-- Condition `(H1)` of Castillo–Chavez–Feng–Huang: the disease-free total-population subsystem
`dX/dt = Λ - μ * X` has `X^* = Λ / μ` globally asymptotically stable on `ℝ`. -/
theorem castilloChavez_H1_globalStability (p : SISParams) :
    ODE.IsGloballyAsymptoticallyStableIn (fun X : ℝ ↦ p.Λ - p.μ * X) univ (p.Λ / p.μ) := by
  have hμ := p.μ_pos
  have heq : p.Λ - p.μ * (p.Λ / p.μ) = 0 := by field_simp [hμ.ne']; ring
  refine ⟨mem_univ _, ⟨heq, fun ε hε ↦ ⟨ε, hε, fun T _ X hX h0 t ht ↦ ?_⟩⟩, fun X hX _ ↦ ?_⟩
  · let w : ℝ → ℝ := fun τ ↦ (X τ - p.Λ / p.μ) ^ 2
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 2 * p.μ)
      (ContinuousOn.pow (hX.continuousOn.sub continuousOn_const) 2)
      (fun s hs ↦ by
        have hd := (hX.hasDerivWithinAt_Ici hs).sub_const (p.Λ / p.μ)
        simp only [sq]; exact hd.mul hd)
      (fun s _ ↦ by
        have hΛ : p.Λ = p.μ * (p.Λ / p.μ) := (mul_div_cancel₀ _ hμ.ne').symm
        change (p.Λ - p.μ * X s) * (X s - p.Λ / p.μ) +
            (X s - p.Λ / p.μ) * (p.Λ - p.μ * X s) ≤ -(2 * p.μ) * (X s - p.Λ / p.μ) ^ 2
        exact le_of_eq (calc
          (p.Λ - p.μ * X s) * (X s - p.Λ / p.μ) +
              (X s - p.Λ / p.μ) * (p.Λ - p.μ * X s)
            = (p.μ * (p.Λ / p.μ) - p.μ * X s) * (X s - p.Λ / p.μ) +
                (X s - p.Λ / p.μ) * (p.μ * (p.Λ / p.μ) - p.μ * X s) := by rw [← hΛ]
          _ = -(2 * p.μ) * (X s - p.Λ / p.μ) ^ 2 := by ring))
      ht
    have hexp_le : Real.exp (-(2 * p.μ * (t - 0))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := ht.1; nlinarith)
    have hw0_nonneg : 0 ≤ w 0 := sq_nonneg _
    dsimp [w] at hgr
    have hw_le : w t ≤ w 0 := by dsimp [w]; nlinarith
    rw [Real.norm_eq_abs] at h0 ⊢
    have h0_sq : w 0 < ε ^ 2 := by
      simpa [w, sq_abs] using sq_lt_sq.mpr (by rwa [abs_of_pos hε])
    have habs_sq : |X t - p.Λ / p.μ| ^ 2 < ε ^ 2 := by
      rw [sq_abs]; exact lt_of_le_of_lt hw_le h0_sq
    nlinarith [abs_nonneg (X t - p.Λ / p.μ)]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let w : ℝ → ℝ := fun τ ↦ (X τ - p.Λ / p.μ) ^ 2
    have hX_cont : ContinuousOn X (Ici 0) := fun s hs ↦ (hX.2.2 s hs).continuousWithinAt
    have hbound : ∀ t ≥ 0, w t ≤ w 0 * Real.exp (-(2 * p.μ) * t) := by
      intro t ht
      have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 2 * p.μ)
        (ContinuousOn.pow ((hX_cont.mono Icc_subset_Ici_self).sub continuousOn_const) 2)
        (fun s hs ↦ by
          have hd0 : HasDerivWithinAt X (p.Λ - p.μ * X s) (Ici 0) s := hX.2.2 s hs.1
          have hd := (hd0.mono (Ici_subset_Ici.mpr hs.1)).sub_const (p.Λ / p.μ)
          simp only [sq]; exact hd.mul hd)
        (fun s _ ↦ by
          have hΛ : p.Λ = p.μ * (p.Λ / p.μ) := (mul_div_cancel₀ _ hμ.ne').symm
          change (p.Λ - p.μ * X s) * (X s - p.Λ / p.μ) +
              (X s - p.Λ / p.μ) * (p.Λ - p.μ * X s) ≤ -(2 * p.μ) * (X s - p.Λ / p.μ) ^ 2
          exact le_of_eq (calc
            (p.Λ - p.μ * X s) * (X s - p.Λ / p.μ) +
                (X s - p.Λ / p.μ) * (p.Λ - p.μ * X s)
              = (p.μ * (p.Λ / p.μ) - p.μ * X s) * (X s - p.Λ / p.μ) +
                  (X s - p.Λ / p.μ) * (p.μ * (p.Λ / p.μ) - p.μ * X s) := by rw [← hΛ]
            _ = -(2 * p.μ) * (X s - p.Λ / p.μ) ^ 2 := by ring))
        ⟨ht, le_rfl⟩
      simpa [w] using hgr
    have hlim_w : Tendsto (fun t : ℝ ↦ w 0 * Real.exp (-(2 * p.μ) * t)) atTop (𝓝 0) := by
      simpa using tendsto_mul_exp_neg_shift (w 0) (2 * p.μ) 0 (by positivity)
    have hT_ev := (tendsto_order.mp hlim_w).2 (ε ^ 2) (sq_pos_of_pos hε)
    rw [eventually_atTop] at hT_ev
    obtain ⟨T, hT⟩ := hT_ev
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have hsq : |X t - p.Λ / p.μ| ^ 2 < ε ^ 2 := by
      rw [sq_abs]
      exact lt_of_le_of_lt (hbound t (le_trans (le_max_right T 0) ht))
        (hT t (le_trans (le_max_left T 0) ht))
    rw [Real.dist_eq]; nlinarith [abs_nonneg (X t - p.Λ / p.μ)]

/-- Condition `(H2)` of Castillo–Chavez–Feng–Huang: `(sisINField p (I, N)).1 = A * I - Ĝ(I, N)`,
with `A < 0` when `ℛ₀ < 1` and `Ĝ(I, N) ≥ 0` on `feasibleRegionIN p`. -/
theorem castilloChavez_H2_decomposition {p : SISParams} (hR0 : basicReproNumber p < 1) :
    (∀ I N : ℝ, (sisINField p (I, N)).1 = castilloChavezA p * I - castilloChavezGHat p I N) ∧
      castilloChavezA p < 0 ∧
      ∀ y ∈ feasibleRegionIN p, 0 ≤ castilloChavezGHat p y.1 y.2 := by
  refine ⟨fun I N ↦ ?_, ?_, fun y hy ↦ ?_⟩
  · simp only [sisINField_fst, castilloChavezA_apply, castilloChavezGHat_apply, satRatio_apply]
    ring
  · have hlt := (basicReproNumber_lt_one_iff p).mp hR0
    rw [castilloChavezA_apply]; rw [satRatio_apply, mul_div_assoc'] at hlt; linarith
  · obtain ⟨hI0, hIN, _, hN_hi⟩ := hy
    have hN0 : 0 ≤ y.2 := le_trans hI0 hIN
    have hden_pos := satDenom_pos p.b_pos hN0
    have hβ := p.β_pos
    have hdiff : 0 ≤ satRatio p.b (p.Λ / p.μ) - satRatio p.b y.2 :=
      sub_nonneg.mpr (satRatio_le_satRatio p.b_pos hN0 hN_hi)
    rw [castilloChavezGHat_apply]; positivity

private lemma continuousAt_beta_satRatio (p : SISParams) :
    ContinuousAt (fun N : ℝ ↦ p.β * satRatio p.b N) (p.Λ / p.μ) := by
  have hN₀ : 0 < p.Λ / p.μ := div_pos p.Λ_pos p.μ_pos
  have hrad : 0 < 1 + 2 * p.b * (p.Λ / p.μ) := by have := p.b_pos; positivity
  have hd := (hasDerivAt_id (p.Λ / p.μ)).div (hasDerivAt_satDenom p.b_pos hrad)
    (satDenom_ne_zero p.b_pos hN₀.le)
  exact continuous_const.continuousAt.mul hd.continuousAt

private lemma isLyapunovStable_dfeIN {p : SISParams} (hR0 : basicReproNumber p < 1) :
    ODE.IsLyapunovStable (sisINField p) (dfeIN p) := by
  have hA_neg : castilloChavezA p < 0 := (castilloChavez_H2_decomposition hR0).2.1
  have hμ := p.μ_pos
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![castilloChavezA p, 0; -p.δ, -p.μ]
  have htr : M.trace < 0 := by
    have h00 : M 0 0 = castilloChavezA p := rfl
    have h11 : M 1 1 = -p.μ := rfl
    rw [Matrix.trace, Fin.sum_univ_two]; change M 0 0 + M 1 1 < 0; rw [h00, h11]; linarith
  have hdet : 0 < M.det := by
    dsimp [M]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hneg : 0 < -castilloChavezA p := neg_pos.mpr hA_neg
    calc 0 < (-castilloChavezA p) * p.μ := mul_pos hneg hμ
      _ = castilloChavezA p * -p.μ - 0 * -p.δ := by ring
  have hf' : HasFDerivAt (sisINField p) (ODE.prodMatrixCLM M) (dfeIN p) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    let g : ℝ × ℝ → ℝ := fun y ↦ p.β * (y.2 - y.1) / satDenom p.b y.2 - (p.μ + p.δ + p.γ)
    have hN₀_pos : 0 < p.Λ / p.μ := div_pos p.Λ_pos hμ
    have hg_cont : ContinuousAt g (dfeIN p) := by
      have hrad : 0 < 1 + 2 * p.b * (p.Λ / p.μ) := by have := p.b_pos; positivity
      have hd_sat : ContinuousAt (satDenom p.b) (dfeIN p).2 :=
        (hasDerivAt_satDenom p.b_pos hrad).continuousAt
      have hden_cont : ContinuousAt (fun y : ℝ × ℝ ↦ satDenom p.b y.2) (dfeIN p) :=
        hd_sat.comp (continuous_snd.continuousAt (x := dfeIN p))
      have hnum_cont : ContinuousAt (fun y : ℝ × ℝ ↦ p.β * (y.2 - y.1)) (dfeIN p) :=
        continuous_const.continuousAt.mul
          (continuous_snd.continuousAt.sub continuous_fst.continuousAt)
      exact (hnum_cont.div hden_cont (satDenom_ne_zero p.b_pos hN₀_pos.le)).sub
        continuous_const.continuousAt
    have hg0 : g (dfeIN p) = castilloChavezA p := by
      simp [g, castilloChavezA_apply, dfeIN_fst, dfeIN_snd]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ_pos] with h hh
    rw [mem_ball_zero_iff] at hh
    have hg_close : |g (dfeIN p + h) - castilloChavezA p| < c := by
      rw [← hg0, ← Real.dist_eq]; exact hδ (by simpa [dist_eq_norm] using hh)
    have hrem1 : (sisINField p (dfeIN p + h)).1 - (sisINField p (dfeIN p)).1 -
        (ODE.prodMatrixCLM M h).1 = (g (dfeIN p + h) - castilloChavezA p) * h.1 := by
      simp only [sisINField_dfeIN, Prod.fst_zero, sub_zero, ODE.prodMatrixCLM_apply, M,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
      rw [sisINField_fst, Prod.fst_add, Prod.snd_add, dfeIN_fst, dfeIN_snd, castilloChavezA_apply]
      dsimp only [g]
      rw [Prod.fst_add, Prod.snd_add, dfeIN_fst, dfeIN_snd]
      ring
    have hrem2 : (sisINField p (dfeIN p + h)).2 - (sisINField p (dfeIN p)).2 -
        (ODE.prodMatrixCLM M h).2 = 0 := by
      have hΛ : p.Λ = p.μ * (p.Λ / p.μ) := (mul_div_cancel₀ _ hμ.ne').symm
      simp only [sisINField_dfeIN, Prod.snd_zero, sub_zero, ODE.prodMatrixCLM_apply, M,
        Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [sisINField_snd, Prod.fst_add, Prod.snd_add, dfeIN_fst, dfeIN_snd]
      linarith
    have hh1_le : |h.1| ≤ ‖h‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
    rw [Prod.norm_def, Prod.fst_sub, Prod.fst_sub, Prod.snd_sub, Prod.snd_sub,
      hrem1, hrem2, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg _), abs_mul]
    exact (mul_le_mul_of_nonneg_right hg_close.le (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hh1_le hc.le)
  exact (ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (sisINField_dfeIN p) hf' htr hdet).isLyapunovStable

private lemma isLyapunovStable_dfe {p : SISParams} (hR0 : basicReproNumber p < 1) :
    ODE.IsLyapunovStable (sisField p) (dfe p) := by
  have hconj := (ODE.isLyapunovStable_conj_iff siToIN (sisField p) (dfe p)).mp
  have heq : (fun y ↦ siToIN (sisField p (siToIN.symm y))) = sisINField p :=
    funext (siToIN_conj_sisField p)
  rw [heq, siToIN_dfe] at hconj
  exact hconj (isLyapunovStable_dfeIN hR0)

/-! ### 3. Theorem 2.3, Proof 1: Global Asymptotic Stability via Lyapunov Function -/

/-- Lyapunov function candidate `V(I, N) = l₁ * I + (1 / 2) * l₂ * (N - Λ / μ)^2` in `(I, N)`
coordinates. -/
@[expose] noncomputable def dfeLyapunov (l₁ l₂ : ℝ) (p : SISParams) (y : ℝ × ℝ) : ℝ :=
  l₁ * y.1 + (1 / 2) * l₂ * (y.2 - p.Λ / p.μ) ^ 2

theorem dfeLyapunov_def (l₁ l₂ : ℝ) (p : SISParams) :
    dfeLyapunov l₁ l₂ p = fun y ↦ l₁ * y.1 + (1 / 2) * l₂ * (y.2 - p.Λ / p.μ) ^ 2 := rfl

@[simp] theorem dfeLyapunov_apply (l₁ l₂ : ℝ) (p : SISParams) (y : ℝ × ℝ) :
    dfeLyapunov l₁ l₂ p y = l₁ * y.1 + (1 / 2) * l₂ * (y.2 - p.Λ / p.μ) ^ 2 := rfl

/-- Coercive extension `V_ext(I, N) = l₁ * |I| + (1 / 2) * l₂ * (N - Λ / μ)^2` on `ℝ × ℝ`,
agreeing with `dfeLyapunov l₁ l₂ p` for `I ≥ 0`. -/
@[expose] noncomputable def dfeLyapunovExt (l₁ l₂ : ℝ) (p : SISParams) (y : ℝ × ℝ) : ℝ :=
  l₁ * |y.1| + (1 / 2) * l₂ * (y.2 - p.Λ / p.μ) ^ 2

theorem dfeLyapunovExt_def (l₁ l₂ : ℝ) (p : SISParams) :
    dfeLyapunovExt l₁ l₂ p = fun y ↦ l₁ * |y.1| + (1 / 2) * l₂ * (y.2 - p.Λ / p.μ) ^ 2 := rfl

@[simp] theorem dfeLyapunovExt_apply (l₁ l₂ : ℝ) (p : SISParams) (y : ℝ × ℝ) :
    dfeLyapunovExt l₁ l₂ p y = l₁ * |y.1| + (1 / 2) * l₂ * (y.2 - p.Λ / p.μ) ^ 2 := rfl

private lemma continuous_dfeLyapunovExt (l₁ l₂ : ℝ) (p : SISParams) :
    Continuous (dfeLyapunovExt l₁ l₂ p) :=
  (continuous_const.mul (continuous_abs.comp continuous_fst)).add
    (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2))

private lemma isCompact_sublevel_dfeLyapunovExt {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (p : SISParams) (c : ℝ) :
    IsCompact {y : ℝ × ℝ | dfeLyapunovExt l₁ l₂ p y ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_dfeLyapunovExt l₁ l₂ p) continuous_const) ?_
  rw [isBounded_iff_forall_norm_le]
  let B : ℝ := max c 0
  refine ⟨max (B / l₁) (Real.sqrt (2 * B / l₂) + |p.Λ / p.μ|), fun y hy ↦ ?_⟩
  have hy_le : l₁ * |y.1| + (1 / 2) * l₂ * (y.2 - p.Λ / p.μ) ^ 2 ≤ B :=
    le_trans hy (le_max_left c 0)
  have h1_nonneg : 0 ≤ l₁ * |y.1| := mul_nonneg hl₁.le (abs_nonneg _)
  have h2_nonneg : 0 ≤ (1 / 2) * l₂ * (y.2 - p.Λ / p.μ) ^ 2 := by positivity
  have hI_le : |y.1| ≤ B / l₁ := by rw [le_div_iff₀ hl₁]; linarith
  have hN_sq : (y.2 - p.Λ / p.μ) ^ 2 ≤ 2 * B / l₂ := by rw [le_div_iff₀ hl₂]; linarith
  have hN_abs : |y.2 - p.Λ / p.μ| ≤ Real.sqrt (2 * B / l₂) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hN_sq
  have hN_le : |y.2| ≤ Real.sqrt (2 * B / l₂) + |p.Λ / p.μ| := by
    have hsub : y.2 = (y.2 - p.Λ / p.μ) + p.Λ / p.μ := (sub_add_cancel _ _).symm
    calc |y.2| = |(y.2 - p.Λ / p.μ) + p.Λ / p.μ| := congrArg abs hsub
      _ ≤ |y.2 - p.Λ / p.μ| + |p.Λ / p.μ| := abs_add_le _ _
      _ ≤ Real.sqrt (2 * B / l₂) + |p.Λ / p.μ| := by linarith
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (hI_le.trans (le_max_left _ _)) (hN_le.trans (le_max_right _ _))

/-- Exact algebraic Lie derivative identity for `dfeLyapunov l₁ l₂ p` along `sisINField p`. -/
theorem dfeLyapunov_lieDeriv_eq (l₁ l₂ : ℝ) (p : SISParams) (I N : ℝ) :
    l₁ * (sisINField p (I, N)).1 + l₂ * (N - p.Λ / p.μ) * (sisINField p (I, N)).2 =
      (l₁ * (p.β * N / satDenom p.b N - (p.μ + p.δ + p.γ)) + l₂ * p.δ * (p.Λ / p.μ)) * I -
        l₂ * p.μ * (N - p.Λ / p.μ) ^ 2 - l₁ * p.β * I ^ 2 / satDenom p.b N -
        l₂ * p.δ * N * I := by
  have hΛ : p.Λ = p.μ * (p.Λ / p.μ) := (mul_div_cancel₀ _ p.μ_pos.ne').symm
  simp only [sisINField_fst, sisINField_snd]
  calc l₁ * (p.β * (N - I) * I / satDenom p.b N - (p.μ + p.δ + p.γ) * I) +
          l₂ * (N - p.Λ / p.μ) * (p.Λ - p.μ * N - p.δ * I)
      = l₁ * (p.β * (N - I) * I / satDenom p.b N - (p.μ + p.δ + p.γ) * I) +
          l₂ * (N - p.Λ / p.μ) * (p.μ * (p.Λ / p.μ) - p.μ * N - p.δ * I) := by rw [← hΛ]
    _ = (l₁ * (p.β * N / satDenom p.b N - (p.μ + p.δ + p.γ)) + l₂ * p.δ * (p.Λ / p.μ)) * I -
          l₂ * p.μ * (N - p.Λ / p.μ) ^ 2 - l₁ * p.β * I ^ 2 / satDenom p.b N -
          l₂ * p.δ * N * I := by ring

/-- Time derivative of `dfeLyapunov l₁ l₂ p` along a curve solving `sisINField p`. -/
theorem hasDerivWithinAt_dfeLyapunov (l₁ l₂ : ℝ) (p : SISParams) {y : ℝ → ℝ × ℝ}
    {s : Set ℝ} {t : ℝ} (hy : HasDerivWithinAt y (sisINField p (y t)) s t) :
    HasDerivWithinAt (fun τ ↦ dfeLyapunov l₁ l₂ p (y τ))
      (l₁ * (sisINField p (y t)).1 + l₂ * ((y t).2 - p.Λ / p.μ) * (sisINField p (y t)).2)
      s t := by
  dsimp only [dfeLyapunov]
  have hy1 : HasDerivWithinAt (fun τ ↦ (y τ).1) (sisINField p (y t)).1 s t := hy.fst
  have hy2 : HasDerivWithinAt (fun τ ↦ (y τ).2) (sisINField p (y t)).2 s t := hy.snd
  have h1 : HasDerivWithinAt (fun τ ↦ l₁ * (y τ).1) (l₁ * (sisINField p (y t)).1) s t :=
    hy1.const_mul l₁
  have h2 : HasDerivWithinAt (fun τ ↦ (y τ).2 - p.Λ / p.μ) (sisINField p (y t)).2 s t :=
    hy2.sub_const (p.Λ / p.μ)
  have h3 : HasDerivWithinAt (fun τ ↦ (1 / 2) * l₂ * ((y τ).2 - p.Λ / p.μ) ^ 2)
      (l₂ * ((y t).2 - p.Λ / p.μ) * (sisINField p (y t)).2) s t := by
    simp only [sq]; convert (h2.mul h2).const_mul ((1 / 2) * l₂) using 1; ring
  exact h1.add h3

private noncomputable def dfeLyapunovL2 (p : SISParams) : ℝ :=
  ((p.μ + p.δ + p.γ) * (1 - basicReproNumber p) * p.μ) / (2 * p.δ * p.Λ)

private lemma dfeLyapunovL2_pos {p : SISParams} (hR0 : basicReproNumber p < 1) :
    0 < dfeLyapunovL2 p := by
  have hμ := p.μ_pos; have hδ := p.δ_pos; have hγ := p.γ_nonneg; have hΛ := p.Λ_pos
  have h1 : 0 < 1 - basicReproNumber p := sub_pos.mpr hR0
  rw [dfeLyapunovL2]; positivity

private lemma dfeLyapunov_coeff_eq {p : SISParams} :
    1 * (p.β * (p.Λ / p.μ) / satDenom p.b (p.Λ / p.μ) - (p.μ + p.δ + p.γ)) +
        dfeLyapunovL2 p * p.δ * (p.Λ / p.μ) =
      -(1 / 2) * (p.μ + p.δ + p.γ) * (1 - basicReproNumber p) := by
  have hμ := p.μ_pos; have hδ := p.δ_pos; have hγ := p.γ_nonneg; have hΛ := p.Λ_pos
  have hden : satDenom p.b (p.Λ / p.μ) ≠ 0 :=
    (satDenom_pos p.b_pos (div_nonneg hΛ.le hμ.le)).ne'
  have h2δΛ : 2 * p.δ * p.Λ ≠ 0 := (mul_pos (mul_pos zero_lt_two hδ) hΛ).ne'
  have hrate : p.μ + p.δ + p.γ ≠ 0 := (by linarith : 0 < p.μ + p.δ + p.γ).ne'
  rw [dfeLyapunovL2, basicReproNumber_apply]
  field_simp [hμ.ne', h2δΛ, hden, hrate]; ring

private noncomputable def sisINFieldCut (p : SISParams) (y : ℝ × ℝ) : ℝ × ℝ :=
  sisINField p (y.1, max y.2 0)

private lemma continuous_sisINFieldCut (p : SISParams) : Continuous (sisINFieldCut p) := by
  have hmax : Continuous (fun y : ℝ × ℝ ↦ max y.2 0) := continuous_snd.max continuous_const
  have hden : Continuous (fun y : ℝ × ℝ ↦ satDenom p.b (max y.2 0)) :=
    (continuous_const.add (continuous_const.mul hmax)).add
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul hmax)))
  have h1 : Continuous (fun y : ℝ × ℝ ↦ (sisINFieldCut p y).1) := by
    simp only [sisINFieldCut, sisINField_fst]
    exact (((continuous_const.mul (hmax.sub continuous_fst)).mul continuous_fst).div
      hden (fun y ↦ (satDenom_pos p.b_pos (le_max_right _ _)).ne')).sub
      (continuous_const.mul continuous_fst)
  have h2 : Continuous (fun y : ℝ × ℝ ↦ (sisINFieldCut p y).2) := by
    simp only [sisINFieldCut, sisINField_snd]
    exact (continuous_const.sub (continuous_const.mul hmax)).sub
      (continuous_const.mul continuous_fst)
  exact h1.prodMk h2

private lemma sisINFieldCut_eq_of_nonneg {p : SISParams} {y : ℝ × ℝ} (hy : 0 ≤ y.2) :
    sisINFieldCut p y = sisINField p y := by
  simp [sisINFieldCut, max_eq_left hy]

private lemma isGlobalForwardODESol_symm_of_IN {p : SISParams} {y : ℝ → ℝ × ℝ}
    (hy : ODE.IsGlobalForwardODESol (sisINField p) univ (y 0) y) :
    ODE.IsGlobalForwardODESol (sisField p) univ ((fun t ↦ siToIN.symm (y t)) 0)
      (fun t ↦ siToIN.symm (y t)) :=
  ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ by
    have hd : HasDerivWithinAt (fun τ ↦ siToIN.symm (y τ))
        (siToIN.symm (sisINField p (y t))) (Ici 0) t :=
      siToIN.symm.hasFDerivAt.comp_hasDerivWithinAt t (hy.2.2 t ht)
    have hy_eq : y t = siToIN (siToIN.symm (y t)) := (siToIN.apply_symm_apply (y t)).symm
    rw [hy_eq, sisField_conj_sisINField] at hd; exact hd⟩

private lemma tendsto_dfe_of_nonnegQuadrant_lyapunov {p : SISParams}
    (hR0 : basicReproNumber p < 1) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hx0 : x 0 ∈ nonnegQuadrant) :
    Tendsto x atTop (𝓝 (dfe p)) := by
  have hnonneg := nonneg_of_isGlobalForwardODESol hx hx0.1 hx0.2
  let l₂ := dfeLyapunovL2 p
  have hl₂ : 0 < l₂ := dfeLyapunovL2_pos hR0
  have hμ := p.μ_pos; have hδ := p.δ_pos; have hγ := p.γ_nonneg
  have hβ := p.β_pos; have hΛ := p.Λ_pos
  let N₀ := p.Λ / p.μ
  let L₁ : ℝ := -(1 / 2) * (p.μ + p.δ + p.γ) * (1 - basicReproNumber p)
  have hL₁_neg : L₁ < 0 := by
    have h1 : 0 < 1 - basicReproNumber p := sub_pos.mpr hR0
    calc L₁ = -((1 / 2) * (p.μ + p.δ + p.γ) * (1 - basicReproNumber p)) := by dsimp [L₁]; ring
      _ < 0 := neg_lt_zero.mpr (mul_pos (by positivity) h1)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    (continuousAt_beta_satRatio p) (-L₁ / 2) (by linarith)
  have hlim_N : Tendsto (fun t : ℝ ↦ (((x 0).1 + (x 0).2) - N₀) * Real.exp (-p.μ * t))
      atTop (𝓝 0) := by
    simpa using tendsto_mul_exp_neg_shift (((x 0).1 + (x 0).2) - N₀) p.μ 0 hμ
  have hT₀_ev := (tendsto_order.mp hlim_N).2 (η / 2) (by positivity)
  rw [eventually_atTop] at hT₀_ev
  obtain ⟨T₀, hT₀⟩ := hT₀_ev
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  let y : ℝ → ℝ × ℝ := fun t ↦ siToIN (x t)
  let z : ℝ → ℝ × ℝ := fun t ↦ y (t + T)
  have hz_nonneg : ∀ t ≥ 0, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2 := fun t ht ↦ by
    have hnn := hnonneg (t + T) (by linarith)
    exact ⟨hnn.2, by simp only [z, y, siToIN_apply]; linarith [hnn.1, hnn.2]⟩
  have hz_N_ub : ∀ t ≥ 0, (z t).2 ≤ N₀ + η / 2 := fun t ht ↦ by
    have htb := (totalPop_bounds hx hx0.1 hx0.2 (t + T) (by linarith)).2
    have hexp := hT₀ (t + T) (by linarith [le_max_left T₀ 1])
    simp only [z, y, siToIN_apply, N₀] at htb hexp ⊢; linarith
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z (sisINFieldCut p (z t)) t := by
    intro t ht
    have htT_pos : 0 < t + T := by linarith
    have hx_d0 : HasDerivWithinAt x (sisField p (x (t + T))) (Ici 0) (t + T) :=
      hx.2.2 (t + T) htT_pos.le
    have hy_at : HasDerivAt y (sisINField p (y (t + T))) (t + T) := by
      have hd := siToIN.hasFDerivAt.comp_hasDerivAt (t + T)
        (hx_d0.hasDerivAt (Ici_mem_nhds htT_pos))
      have hconj := siToIN_conj_sisField p (y (t + T))
      simp only [y, ContinuousLinearEquiv.symm_apply_apply] at hconj
      change HasDerivAt y (siToIN (sisField p (x (t + T)))) (t + T) at hd
      rw [hconj] at hd
      exact hd
    have hz_at : HasDerivAt z (sisINField p (z t)) t := by
      have hd_shift : HasDerivAt (fun τ : ℝ ↦ τ + T) 1 t := by
        simpa using (hasDerivAt_id' t).add_const T
      simpa [z, Function.comp_def] using hy_at.scomp t hd_shift
    rwa [sisINFieldCut_eq_of_nonneg (hz_nonneg t ht).2]
  let V : ℝ × ℝ → ℝ := dfeLyapunovExt 1 l₂ p
  let W : ℝ × ℝ → ℝ := fun w ↦ (-L₁ / 2) * |w.1| + l₂ * p.μ * (w.2 - N₀) ^ 2
  let vd : ℝ → ℝ := fun t ↦
    1 * (sisINField p (z t)).1 + l₂ * ((z t).2 - N₀) * (sisINField p (z t)).2
  have hW_cont : Continuous W :=
    (continuous_const.mul (continuous_abs.comp continuous_fst)).add
      (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2))
  have hW_nonneg : ∀ w, 0 ≤ W w := fun w ↦ by
    have h1 : 0 ≤ (-L₁ / 2) * |w.1| := mul_nonneg (by linarith) (abs_nonneg _)
    have h2 : 0 ≤ l₂ * p.μ * (w.2 - N₀) ^ 2 := by positivity
    dsimp [W]; linarith
  have hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ z) (vd t) (Ici t) t := by
    intro t ht
    have hV_eq : (V ∘ z) =ᶠ[𝓝[Ici t] t] fun τ ↦ dfeLyapunov 1 l₂ p (z τ) := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards with τ hτ
      simp [V, dfeLyapunovExt_apply, dfeLyapunov_apply,
        abs_of_nonneg (hz_nonneg τ (le_trans ht hτ)).1]
    have hz_in : HasDerivAt z (sisINField p (z t)) t := by
      have hd := hz_deriv t ht; rwa [sisINFieldCut_eq_of_nonneg (hz_nonneg t ht).2] at hd
    exact (hasDerivWithinAt_dfeLyapunov 1 l₂ p hz_in.hasDerivWithinAt).congr_of_eventuallyEq
      hV_eq (by simp [V, dfeLyapunovExt_apply, dfeLyapunov_apply,
        abs_of_nonneg (hz_nonneg t ht).1])
  have hVd_le : ∀ t ≥ 0, vd t ≤ -W (z t) := by
    intro t ht
    obtain ⟨hI0, hN0⟩ := hz_nonneg t ht
    have hden_pos := satDenom_pos p.b_pos hN0
    have hN_cmp := satRatio_le_satRatio p.b_pos hN0 (hz_N_ub t ht)
    have hd_r := hη (x := N₀ + η / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
    rw [Real.dist_eq, abs_lt] at hd_r
    have h1 : p.β * (z t).2 / satDenom p.b (z t).2 = p.β * satRatio p.b (z t).2 := by
      rw [satRatio_apply]; ring
    have h2 : p.β * satRatio p.b (z t).2 ≤ p.β * satRatio p.b (N₀ + η / 2) :=
      mul_le_mul_of_nonneg_left hN_cmp hβ.le
    have h3 : 1 * (p.β * satRatio p.b N₀ - (p.μ + p.δ + p.γ)) + l₂ * p.δ * N₀ = L₁ := by
      rw [satRatio_apply, show p.β * (N₀ / satDenom p.b N₀) = p.β * N₀ / satDenom p.b N₀ by ring]
      simpa [L₁, l₂, N₀] using dfeLyapunov_coeff_eq (p := p)
    have hrate : 1 * (p.β * (z t).2 / satDenom p.b (z t).2 - (p.μ + p.δ + p.γ)) +
        l₂ * p.δ * N₀ ≤ L₁ / 2 := by linarith [hd_r.2, h1, h2, h3]
    have hid := dfeLyapunov_lieDeriv_eq 1 l₂ p (z t).1 (z t).2
    have hquad1 : 0 ≤ 1 * p.β * (z t).1 ^ 2 / satDenom p.b (z t).2 := by positivity
    have hquad2 : 0 ≤ l₂ * p.δ * (z t).2 * (z t).1 := by positivity
    have hmul : (1 * (p.β * (z t).2 / satDenom p.b (z t).2 - (p.μ + p.δ + p.γ)) +
        l₂ * p.δ * N₀) * (z t).1 ≤ (L₁ / 2) * (z t).1 := mul_le_mul_of_nonneg_right hrate hI0
    simp only [vd, W, N₀, abs_of_nonneg hI0]; linarith
  have hz_lim : Tendsto z atTop (𝓝 (dfeIN p)) := by
    refine ODE.tendsto_of_lasalle (continuous_sisINFieldCut p) hz_deriv
      (continuous_dfeLyapunovExt 1 l₂ p)
      (isCompact_sublevel_dfeLyapunovExt zero_lt_one hl₂ p (V (z 0)))
      hW_cont hW_nonneg hVd hVd_le ?_
    intro w _ hw_in t ht
    have hWt : W (w t) = 0 := (hw_in t ht).2
    dsimp [W, N₀] at hWt
    have h1 : 0 ≤ (-L₁ / 2) * |(w t).1| := mul_nonneg (by linarith) (abs_nonneg _)
    have h2 : 0 ≤ l₂ * p.μ * ((w t).2 - p.Λ / p.μ) ^ 2 := by positivity
    have hw1 : (w t).1 = 0 := abs_eq_zero.mp
      ((mul_eq_zero.mp (by linarith : (-L₁ / 2) * |(w t).1| = 0)).resolve_left (by linarith))
    have hw2 : (w t).2 = p.Λ / p.μ := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith :
        l₂ * p.μ * ((w t).2 - p.Λ / p.μ) ^ 2 = 0)).resolve_left (by positivity)))
    ext <;> simp [hw1, hw2]
  have hy_lim : Tendsto y atTop (𝓝 (dfeIN p)) := by
    have hshift : Tendsto (fun t : ℝ ↦ t - T) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-T) tendsto_id
    have hcomp : Tendsto (fun t ↦ z (t - T)) atTop (𝓝 (dfeIN p)) := hz_lim.comp hshift
    simpa only [Function.comp_def, z, sub_add_cancel] using hcomp
  have hx_lim : Tendsto (fun t ↦ siToIN.symm (y t)) atTop (𝓝 (siToIN.symm (dfeIN p))) :=
    (siToIN.symm.continuous.tendsto (dfeIN p)).comp hy_lim
  simp only [y, ContinuousLinearEquiv.symm_apply_apply, ← siToIN_dfe] at hx_lim
  exact hx_lim

/-- Lyapunov-function global asymptotic stability of the disease-free equilibrium
`Ê₀ = (0, Λ / μ)` in `feasibleRegionIN p` when `ℛ₀ < 1`. -/
theorem isGloballyAsymptoticallyStableIn_dfe_lyapunov {p : SISParams}
    (hR0 : basicReproNumber p < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (sisINField p) (feasibleRegionIN p) (dfeIN p) := by
  have hmem : dfeIN p ∈ feasibleRegionIN p := by
    rw [← siToIN_dfe, siToIN_mem_feasibleRegionIN_iff]; exact dfe_mem_feasibleRegion p
  refine ⟨hmem, isLyapunovStable_dfeIN hR0, fun y hy hy0 ↦ ?_⟩
  let x : ℝ → ℝ × ℝ := fun t ↦ siToIN.symm (y t)
  have hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x :=
    isGlobalForwardODESol_symm_of_IN hy
  have hx0 : x 0 ∈ nonnegQuadrant := by
    obtain ⟨hI, hIN, _, _⟩ := hy0
    exact ⟨by simp only [x, siToIN_symm_apply]; linarith, by simpa [x] using hI⟩
  have hy_lim : Tendsto (fun t ↦ siToIN (x t)) atTop (𝓝 (siToIN (dfe p))) :=
    (siToIN.continuous.tendsto (dfe p)).comp (tendsto_dfe_of_nonnegQuadrant_lyapunov hR0 hx hx0)
  simp only [x, ContinuousLinearEquiv.apply_symm_apply] at hy_lim
  rwa [siToIN_dfe] at hy_lim

/-- Lyapunov-function global asymptotic stability of the disease-free equilibrium
`E₀ = (Λ / μ, 0)` in `feasibleRegion p` when `ℛ₀ < 1`. -/
theorem isGloballyAsymptoticallyStable_dfe_lyapunov {p : SISParams}
    (hR0 : basicReproNumber p < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (sisField p) (feasibleRegion p) (dfe p) :=
  ⟨dfe_mem_feasibleRegion p, isLyapunovStable_dfe hR0, fun _ hx hx0 ↦
    tendsto_dfe_of_nonnegQuadrant_lyapunov hR0 hx ⟨hx0.1, hx0.2.1⟩⟩

/-- Lyapunov-function global asymptotic stability of the disease-free equilibrium
`E₀ = (Λ / μ, 0)` in `nonnegQuadrant` when `ℛ₀ < 1`. -/
theorem isGloballyAsymptoticallyStable_nonnegQuadrant_dfe_lyapunov {p : SISParams}
    (hR0 : basicReproNumber p < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (sisField p) nonnegQuadrant (dfe p) :=
  ⟨⟨div_nonneg p.Λ_pos.le p.μ_pos.le, le_rfl⟩, isLyapunovStable_dfe hR0,
    fun _ hx hx0 ↦ tendsto_dfe_of_nonnegQuadrant_lyapunov hR0 hx hx0⟩

/-! ### 4. Theorem 2.3, Proof 2: Global Asymptotic Stability via Castillo–Chavez `(H1)`/`(H2)` -/

private lemma tendsto_dfe_of_nonnegQuadrant_castilloChavez {p : SISParams}
    (hR0 : basicReproNumber p < 1) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (sisField p) univ (x 0) x)
    (hx0 : x 0 ∈ nonnegQuadrant) :
    Tendsto x atTop (𝓝 (dfe p)) := by
  have hnonneg := nonneg_of_isGlobalForwardODESol hx hx0.1 hx0.2
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx.2.2 s hs).continuousWithinAt
  have hμ := p.μ_pos; have hδ := p.δ_pos; have hβ := p.β_pos
  let N₀ := p.Λ / p.μ
  have hA_neg : castilloChavezA p < 0 := (castilloChavez_H2_decomposition hR0).2.1
  let a : ℝ := -castilloChavezA p
  have ha_pos : 0 < a := neg_pos.mpr hA_neg
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    ((continuousAt_beta_satRatio p).sub (continuous_const (y := p.μ + p.δ + p.γ)).continuousAt)
    (a / 2) (by positivity)
  have hlim_expN : Tendsto (fun t : ℝ ↦ (((x 0).1 + (x 0).2) - N₀) * Real.exp (-p.μ * t))
      atTop (𝓝 0) := by
    simpa using tendsto_mul_exp_neg_shift (((x 0).1 + (x 0).2) - N₀) p.μ 0 hμ
  have hT₁_ev := (tendsto_order.mp hlim_expN).2 (η / 2) (by positivity)
  rw [eventually_atTop] at hT₁_ev
  obtain ⟨T₁_raw, hT₁⟩ := hT₁_ev
  let T₁ : ℝ := max T₁_raw 0
  have hT₁_nonneg : 0 ≤ T₁ := le_max_right T₁_raw 0
  have hI_tendsto : Tendsto (fun t ↦ (x t).2) atTop (𝓝 0) := by
    have hI_bound : ∀ t ≥ T₁, (x t).2 ≤ (x T₁).2 * Real.exp (-(a / 2) * (t - T₁)) := by
      intro t ht
      have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := a / 2)
        (continuous_snd.comp_continuousOn
          (hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT₁_nonneg))))
        (fun s hs ↦ by
          have hd0 : HasDerivWithinAt (fun τ ↦ (x τ).2) (sisField p (x s)).2 (Ici 0) s :=
            (hx.2.2 s (hT₁_nonneg.trans hs.1)).snd
          exact hd0.mono (Ici_subset_Ici.mpr (hT₁_nonneg.trans hs.1)))
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := hT₁_nonneg.trans hs.1
          have hnn := hnonneg s hs0
          have hNs_nonneg : 0 ≤ (x s).1 + (x s).2 := by linarith [hnn.1, hnn.2]
          have hden_pos := satDenom_pos p.b_pos hNs_nonneg
          have hNs_ub : (x s).1 + (x s).2 ≤ N₀ + η / 2 := by
            have htb := (totalPop_bounds hx hx0.1 hx0.2 s hs0).2
            have hexp := hT₁ s (le_trans (le_max_left T₁_raw 0) hs.1)
            dsimp [N₀] at htb hexp ⊢; linarith
          have hrat_le := satRatio_le_satRatio p.b_pos hNs_nonneg hNs_ub
          have hd_r := hη (x := N₀ + η / 2) (by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
          rw [Real.dist_eq, abs_lt] at hd_r
          dsimp only [Pi.sub_apply] at hd_r
          have hval0 : p.β * satRatio p.b N₀ - (p.μ + p.δ + p.γ) = -a := by
            dsimp [a, N₀]; ring
          have hcoeff : p.β * satRatio p.b ((x s).1 + (x s).2) - (p.μ + p.δ + p.γ) ≤ -(a / 2) := by
            have h1 := mul_le_mul_of_nonneg_left hrat_le hβ.le; linarith
          have hdecomp : (sisField p (x s)).2 =
              (p.β * satRatio p.b ((x s).1 + (x s).2) - (p.μ + p.δ + p.γ)) * (x s).2 -
                p.β * (x s).2 ^ 2 / satDenom p.b ((x s).1 + (x s).2) := by
            rw [sisField_snd p (x s).1 (x s).2, satRatio_apply]; ring
          have hquad_nonneg : 0 ≤ p.β * (x s).2 ^ 2 / satDenom p.b ((x s).1 + (x s).2) := by
            positivity
          change (sisField p (x s)).2 ≤ -(a / 2) * (x s).2
          rw [hdecomp]; nlinarith [hnn.2])
        ⟨ht, le_rfl⟩
      simpa [neg_mul] using hgr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (a := (0 : ℝ))
      (g := fun _ ↦ (0 : ℝ)) (f := fun t ↦ (x t).2)
      (h := fun t ↦ (x T₁).2 * Real.exp (-(a / 2) * (t - T₁)))
      tendsto_const_nhds (tendsto_mul_exp_neg_shift (x T₁).2 (a / 2) T₁ (by positivity))
      ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hnonneg t ht).2
    · filter_upwards [eventually_ge_atTop T₁] with t ht; exact hI_bound t ht
  have hN_tendsto : Tendsto (fun t ↦ (x t).1 + (x t).2) atTop (𝓝 N₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hT₂_hi_ev := (tendsto_order.mp hlim_expN).2 (ε / 2) (by positivity)
    rw [eventually_atTop] at hT₂_hi_ev
    obtain ⟨T₂_hi, hT₂_hi⟩ := hT₂_hi_ev
    have hT₂_lo_ev := (tendsto_order.mp
      (by simpa using tendsto_const_nhds.mul hI_tendsto :
        Tendsto (fun t ↦ p.δ * (x t).2) atTop (𝓝 0))).2 (p.μ * (ε / 2)) (by positivity)
    rw [eventually_atTop] at hT₂_lo_ev
    obtain ⟨T₂_lo, hT₂_lo⟩ := hT₂_lo_ev
    let T₂ : ℝ := max (max T₂_hi T₂_lo) 0
    have hT₂_nonneg : 0 ≤ T₂ := le_max_right _ 0
    let M₂ : ℝ := |(N₀ - ε / 2) - ((x T₂).1 + (x T₂).2)| + 1
    have hM₂_pos : 0 < M₂ := by positivity
    have hT₃_ev := (tendsto_order.mp
      (tendsto_mul_exp_neg_shift M₂ p.μ T₂ hμ)).2 (ε / 2) (by positivity)
    rw [eventually_atTop] at hT₃_ev
    obtain ⟨T₃, hT₃⟩ := hT₃_ev
    refine ⟨max T₂ T₃, fun t ht ↦ ?_⟩
    have ht_T₂ : T₂ ≤ t := le_trans (le_max_left T₂ T₃) ht
    have ht_T₃ : T₃ ≤ t := le_trans (le_max_right T₂ T₃) ht
    have hN_hi : (x t).1 + (x t).2 < N₀ + ε := by
      have htb := (totalPop_bounds hx hx0.1 hx0.2 t (hT₂_nonneg.trans ht_T₂)).2
      have hexp := hT₂_hi t (le_trans ((le_max_left T₂_hi T₂_lo).trans (le_max_left _ 0)) ht_T₂)
      dsimp [N₀] at htb hexp ⊢; linarith
    have hN_lo : N₀ - ε < (x t).1 + (x t).2 := by
      let w : ℝ → ℝ := fun τ ↦ (N₀ - ε / 2) - ((x τ).1 + (x τ).2)
      have hw_cont : ContinuousOn w (Icc T₂ t) :=
        continuousOn_const.sub ((continuous_fst.add continuous_snd).comp_continuousOn
          (hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT₂_nonneg))))
      have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := p.μ)
        hw_cont
        (fun s hs ↦ ((hasDerivWithinAt_totalPop (hx.2.2 s (hT₂_nonneg.trans hs.1))).const_sub
          _).mono (Ici_subset_Ici.mpr (hT₂_nonneg.trans hs.1)))
        (fun s hs ↦ by
          have hδI := hT₂_lo s
            (le_trans ((le_max_right T₂_hi T₂_lo).trans (le_max_left _ 0)) hs.1)
          have hΛ : p.Λ = p.μ * N₀ := (mul_div_cancel₀ _ hμ.ne').symm
          change -(p.Λ - p.μ * ((x s).1 + (x s).2) - p.δ * (x s).2) ≤
            -p.μ * ((N₀ - ε / 2) - ((x s).1 + (x s).2))
          nlinarith)
        ⟨ht_T₂, le_rfl⟩
      rw [← neg_mul] at hgr
      have hwT₂_le : w T₂ ≤ M₂ := by
        dsimp [w, M₂]; linarith [le_abs_self ((N₀ - ε / 2) - ((x T₂).1 + (x T₂).2))]
      have hbound : w t ≤ M₂ * Real.exp (-p.μ * (t - T₂)) :=
        hgr.trans (mul_le_mul_of_nonneg_right hwT₂_le (Real.exp_pos _).le)
      have hexp3 := hT₃ t ht_T₃
      dsimp [w] at hbound; linarith
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hS_tendsto : Tendsto (fun t ↦ (x t).1) atTop (𝓝 (p.Λ / p.μ)) := by
    simpa [N₀] using hN_tendsto.sub hI_tendsto
  exact hS_tendsto.prodMk_nhds hI_tendsto

/-- Castillo–Chavez `(H1)`/`(H2)` global asymptotic stability of the disease-free equilibrium
`E₀ = (Λ / μ, 0)` in `feasibleRegion p` when `ℛ₀ < 1`. -/
theorem isGloballyAsymptoticallyStable_dfe_castilloChavez {p : SISParams}
    (hR0 : basicReproNumber p < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (sisField p) (feasibleRegion p) (dfe p) :=
  ⟨dfe_mem_feasibleRegion p, isLyapunovStable_dfe hR0, fun _ hx hx0 ↦
    tendsto_dfe_of_nonnegQuadrant_castilloChavez hR0 hx ⟨hx0.1, hx0.2.1⟩⟩

/-- Castillo–Chavez `(H1)`/`(H2)` global asymptotic stability of the disease-free equilibrium
`E₀ = (Λ / μ, 0)` in `nonnegQuadrant` when `ℛ₀ < 1`. -/
theorem isGloballyAsymptoticallyStable_nonnegQuadrant_dfe_castilloChavez {p : SISParams}
    (hR0 : basicReproNumber p < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (sisField p) nonnegQuadrant (dfe p) :=
  ⟨⟨div_nonneg p.Λ_pos.le p.μ_pos.le, le_rfl⟩, isLyapunovStable_dfe hR0,
    fun _ hx hx0 ↦ tendsto_dfe_of_nonnegQuadrant_castilloChavez hR0 hx hx0⟩

end Papers.arxiv_2609_29567
