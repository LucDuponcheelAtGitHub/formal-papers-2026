module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20103.Decoupling

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Primal–Dual Second-Order Limits and Decoupling
(`thm:soa:mdvX-dmvS-def`, `thm:soa:primal-dual-decouple`)

Formalizes Sections 5.2–5.3 (`sections/second_order_analysis.tex`, lines 1389–1673) of Kang & Yang
(`arXiv:2602.20103v3`) under standard Lean axioms:

1. Convergence of PSD cone projection differences (**Lemma 5**,
   `lem:soa:psdcone-difference-converge`, `tendsto_posPart_sub_of_tendsto_sub`,
   `tendsto_negPart_sub_of_tendsto_sub`) and primal/dual
   second-order limits $\phi_{\mathsf{P}}$, $\phi_{\mathsf{D}}$ (**Theorem 6**,
   `thm:soa:mdvX-dmvS-def`, `eq:soa:mdvX`, `eq:soa:mdvS`).
2. Primal–dual decoupling of $\phi(\bar{Z}; \bar{H})$ (**Theorem 7**,
   `thm:soa:primal-dual-decouple`, `eq:soa:primal-dual-decoupling`).
-/

public section

namespace Papers.arxiv_2602_20103

open Filter Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix Pointwise

/-! ### 1. Second-order limits of primal and dual increments (Lemma 5, Theorem 6) -/

section PrimalDualIncrements
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Lemma 5 (`lem:soa:psdcone-difference-converge`)**: if $X_{k+1} - X_k \to \Delta$, then
$\Pi_+(X_{k+1}) - \Pi_+(X_k) \to \Pi_+(\Delta)$. -/
theorem tendsto_posPart_sub_of_tendsto_sub {α : Type*} [Fintype α]
    {X : ℕ → SymmFrobenius α} {Δ : SymmFrobenius α}
    (hX : Tendsto (fun k ↦ X (k + 1) - X k) atTop (𝓝 Δ)) :
    Tendsto (fun k ↦ (X (k + 1)).posPart - (X k).posPart) atTop (𝓝 Δ.posPart) := by
  simpa only [← ProperCone.psdCone_proj_eq_posPart] using
    MonotoneOperator.tendsto_proj_sub_of_tendsto_sub (ProperCone.psdCone α) hX

/-- Dual form of **Lemma 5**: if $X_{k+1} - X_k \to \Delta$, then
$\Pi_-(X_{k+1}) - \Pi_-(X_k) \to \Pi_-(\Delta)$. -/
theorem tendsto_negPart_sub_of_tendsto_sub {α : Type*} [Fintype α]
    {X : ℕ → SymmFrobenius α} {Δ : SymmFrobenius α}
    (hX : Tendsto (fun k ↦ X (k + 1) - X k) atTop (𝓝 Δ)) :
    Tendsto (fun k ↦ (X (k + 1)).negPart - (X k).negPart) atTop (𝓝 Δ.negPart) := by
  simpa only [← ProperCone.polar_psdCone_proj_eq_negPart] using
    MonotoneOperator.tendsto_proj_sub_of_tendsto_sub (ProperCone.psdCone α).polar hX

/-- Primal second-order limit map
$\phi_{\mathsf{P}}(\bar{Z}; H) = \Theta(\bar{Z}, H; \phi(\bar{Z}; H))$ (`eq:soa:mdvX`). -/
noncomputable def StandardSdp.mdvX (P : StandardSdp n m)
    (Zbar H : SymmFrobenius n) : SymmFrobenius n :=
  thetaPos Zbar H (P.mdvZ Zbar H)

lemma StandardSdp.mdvX_def (P : StandardSdp n m) (Zbar H : SymmFrobenius n) :
    P.mdvX Zbar H = thetaPos Zbar H (P.mdvZ Zbar H) := by rfl

/-- Dual second-order limit map $\phi_{\mathsf{D}}(\bar{Z}; H) =
-\sigma^{-1} \Theta^\perp(\bar{Z}, H; \phi(\bar{Z}; H))$ (`eq:soa:mdvS`). -/
noncomputable def StandardSdp.mdvS (P : StandardSdp n m) (σ : ℝ)
    (Zbar H : SymmFrobenius n) : SymmFrobenius n :=
  -σ⁻¹ • thetaNeg Zbar H (P.mdvZ Zbar H)

lemma StandardSdp.mdvS_def (P : StandardSdp n m) (σ : ℝ) (Zbar H : SymmFrobenius n) :
    P.mdvS σ Zbar H = -σ⁻¹ • thetaNeg Zbar H (P.mdvZ Zbar H) := by rfl

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_of_toMatrix_tendsto {α : Type*} [Fintype α]
    {A : ℕ → SymmFrobenius α} {B : SymmFrobenius α}
    (h : ∀ i j : α, Tendsto (fun k ↦ (A k).toMatrix i j) atTop (𝓝 (B.toMatrix i j))) :
    Tendsto A atTop (𝓝 B) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun k ↦ ∑ i : α, ∑ j : α, ((A k).toMatrix i j - B.toMatrix i j) ^ 2)
      atTop (𝓝 0) := by
    have h0 : (∑ _i : α, ∑ _j : α, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine tendsto_finset_sum_real Finset.univ fun i _ ↦
      tendsto_finset_sum_real Finset.univ fun j _ ↦ ?_
    simpa using ((h i j).sub_const (B.toMatrix i j)).pow 2
  refine (by simpa using hsum.sqrt : Tendsto (fun k ↦ √(∑ i, ∑ j,
      ((A k).toMatrix i j - B.toMatrix i j) ^ 2)) atTop (𝓝 0)).congr fun k ↦ ?_
  rw [SymmFrobenius.norm_eq_sqrt_sum_sq]; congr 1

private lemma tendsto_principalSubmatrix_sub {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] {X : ℕ → SymmFrobenius α} {Δ : SymmFrobenius α}
    (hX : Tendsto (fun k ↦ X (k + 1) - X k) atTop (𝓝 Δ)) :
    Tendsto (fun k ↦ principalSubmatrix p (X (k + 1)) - principalSubmatrix p (X k))
      atTop (𝓝 (principalSubmatrix p Δ)) := by
  refine tendsto_of_toMatrix_tendsto fun a b ↦ ?_
  have hc := ((SymmFrobenius.continuous_toMatrix_apply a.1 b.1).tendsto Δ).comp hX
  exact hc.congr fun k ↦ by
    simp only [Function.comp_apply, map_sub, Matrix.sub_apply, toMatrix_principalSubmatrix_apply]

private lemma tendsto_conjOrth_sub {α : Type*} [Fintype α] [DecidableEq α]
    (Q : orthogonalGroup α ℝ) {X : ℕ → SymmFrobenius α} {Δ : SymmFrobenius α}
    (hX : Tendsto (fun k ↦ X (k + 1) - X k) atTop (𝓝 Δ)) :
    Tendsto (fun k ↦ conjOrth Q (X (k + 1)) - conjOrth Q (X k))
      atTop (𝓝 (conjOrth Q Δ)) := by
  have hc := ((conjOrthLinearIsometryEquiv Q).continuous.tendsto Δ).comp hX
  exact hc.congr fun k ↦ by simp [conjOrth_sub]

private lemma tendsto_posPartFirstDerivDiag_sub {α : Type*} [Fintype α]
    (e : α → ℝ) {X : ℕ → SymmFrobenius α} {Δ : SymmFrobenius α}
    (hX : Tendsto (fun k ↦ X (k + 1) - X k) atTop (𝓝 Δ)) :
    Tendsto (fun k ↦ posPartFirstDerivDiag e (X (k + 1)) - posPartFirstDerivDiag e (X k))
      atTop (𝓝 (posPartFirstDerivDiag e Δ)) := by
  refine tendsto_of_toMatrix_tendsto fun i j ↦ ?_
  have hent : Tendsto (fun k ↦ (X (k + 1)).toMatrix i j - (X k).toMatrix i j)
      atTop (𝓝 (Δ.toMatrix i j)) := by
    have hc := ((SymmFrobenius.continuous_toMatrix_apply i j).tendsto Δ).comp hX
    exact hc.congr fun k ↦ by simp
  rcases lt_trichotomy (e i) 0 with hi | hi | hi <;>
    rcases lt_trichotomy (e j) 0 with hj | hj | hj
  · simp only [map_sub, Matrix.sub_apply,
      toMatrix_posPartFirstDerivDiag_neg_nonpos e _ hi hj.le, sub_self, tendsto_const_nhds]
  · simp only [map_sub, Matrix.sub_apply,
      toMatrix_posPartFirstDerivDiag_neg_nonpos e _ hi hj.le, sub_self, tendsto_const_nhds]
  · simp only [map_sub, Matrix.sub_apply, toMatrix_posPartFirstDerivDiag_neg_pos e _ hi hj]
    exact (hent.const_mul (e j / (e j - e i))).congr fun k ↦ by ring
  · simp only [map_sub, Matrix.sub_apply,
      toMatrix_posPartFirstDerivDiag_zero_neg e _ hi hj, sub_self, tendsto_const_nhds]
  · simp only [map_sub, Matrix.sub_apply, toMatrix_posPartFirstDerivDiag_zero_zero e _ hi hj]
    have h0 : Tendsto (fun k ↦
        principalSubmatrix (fun m ↦ e m = 0) (X (k + 1)) -
          principalSubmatrix (fun m ↦ e m = 0) (X k))
        atTop (𝓝 (principalSubmatrix (fun m ↦ e m = 0) Δ)) := by
      refine tendsto_of_toMatrix_tendsto fun a b ↦ ?_
      simp only [map_sub, Matrix.sub_apply, toMatrix_principalSubmatrix_apply]
      exact (((SymmFrobenius.continuous_toMatrix_apply a.1 b.1).tendsto Δ).comp hX).congr
        fun k ↦ by simp only [Function.comp_apply, map_sub, Matrix.sub_apply]
    have h1 := tendsto_posPart_sub_of_tendsto_sub
      (X := fun k ↦ principalSubmatrix (fun m ↦ e m = 0) (X k)) h0
    exact (((SymmFrobenius.continuous_toMatrix_apply ⟨i, hi⟩ ⟨j, hj⟩).tendsto _).comp h1).congr
      fun k ↦ by simp only [Function.comp_apply, map_sub, Matrix.sub_apply]
  · simp only [map_sub, Matrix.sub_apply, toMatrix_posPartFirstDerivDiag_zero_pos e _ hi hj]
    exact hent
  · simp only [map_sub, Matrix.sub_apply, toMatrix_posPartFirstDerivDiag_pos_neg e _ hi hj]
    exact (hent.const_mul (e i / (e i - e j))).congr fun k ↦ by ring
  · simp only [map_sub, Matrix.sub_apply,
      toMatrix_posPartFirstDerivDiag_pos_nonneg e _ hi hj.ge]
    exact hent
  · simp only [map_sub, Matrix.sub_apply,
      toMatrix_posPartFirstDerivDiag_pos_nonneg e _ hi hj.le]
    exact hent

private lemma tendsto_thetaPos_sub_of_tendsto_sub (Zbar H : SymmFrobenius n)
    {W : ℕ → SymmFrobenius n} {Δ : SymmFrobenius n}
    (hW : Tendsto (fun k ↦ W (k + 1) - W k) atTop (𝓝 Δ)) :
    Tendsto (fun k ↦ thetaPos Zbar H (W (k + 1)) - thetaPos Zbar H (W k))
      atTop (𝓝 (thetaPos Zbar H Δ)) := by
  let _ := Classical.decEq n
  obtain ⟨Q, d, rfl⟩ := exists_conjOrth_eq_diagSymm Zbar
  let H' := conjOrth Q⁻¹ H
  let W' : ℕ → SymmFrobenius n := fun k ↦ conjOrth Q⁻¹ (W k)
  let Δ' := conjOrth Q⁻¹ Δ
  have hW' : Tendsto (fun k ↦ W' (k + 1) - W' k) atTop (𝓝 Δ') :=
    tendsto_conjOrth_sub Q⁻¹ hW
  have hdiag : Tendsto (fun k ↦ thetaPos (diagSymm d) H' (W' (k + 1)) -
      thetaPos (diagSymm d) H' (W' k)) atTop (𝓝 (thetaPos (diagSymm d) H' Δ')) := by
    refine tendsto_of_toMatrix_tendsto fun i j ↦ ?_
    have hent : Tendsto (fun k ↦ (W' (k + 1)).toMatrix i j - (W' k).toMatrix i j)
        atTop (𝓝 (Δ'.toMatrix i j)) := by
      have hc := ((SymmFrobenius.continuous_toMatrix_apply i j).tendsto Δ').comp hW'
      exact hc.congr fun k ↦ by simp
    rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
      rcases lt_trichotomy (d j) 0 with hj | hj | hj
    · simp only [map_sub, Matrix.sub_apply,
        toMatrix_thetaPos_diag_neg_neg d _ _ hi hj, sub_self, tendsto_const_nhds]
    · simp only [map_sub, Matrix.sub_apply,
        toMatrix_thetaPos_diag_neg_zero d _ _ hi hj, sub_self, tendsto_const_nhds]
    · simp only [map_sub, Matrix.sub_apply, toMatrix_thetaPos_diag_neg_pos d _ _ hi hj]
      exact (hent.const_mul (d j / (d j - d i))).congr fun k ↦ by ring
    · simp only [map_sub, Matrix.sub_apply,
        toMatrix_thetaPos_diag_zero_neg d _ _ hi hj, sub_self, tendsto_const_nhds]
    · simp only [map_sub, Matrix.sub_apply, toMatrix_thetaPos_diag_zero_zero d H' _ hi hj]
      obtain ⟨Q0, e0, hH0⟩ :=
        exists_conjOrth_eq_diagSymm (principalSubmatrix (fun m ↦ d m = 0) H')
      simp only [hH0, firstDirDeriv_posPart_conjOrth, firstDirDeriv_posPart_diag]
      have h0 : Tendsto (fun k ↦
          principalSubmatrix (fun m ↦ d m = 0) (W' (k + 1)) -
            principalSubmatrix (fun m ↦ d m = 0) (W' k))
          atTop (𝓝 (principalSubmatrix (fun m ↦ d m = 0) Δ')) := by
        refine tendsto_of_toMatrix_tendsto fun a b ↦ ?_
        simp only [map_sub, Matrix.sub_apply, toMatrix_principalSubmatrix_apply]
        exact (((SymmFrobenius.continuous_toMatrix_apply a.1 b.1).tendsto Δ').comp hW').congr
          fun k ↦ by simp only [Function.comp_apply, map_sub, Matrix.sub_apply]
      have h1 := tendsto_conjOrth_sub Q0⁻¹
        (X := fun k ↦ principalSubmatrix (fun m ↦ d m = 0) (W' k)) h0
      have h2 := tendsto_posPartFirstDerivDiag_sub e0
        (X := fun k ↦ conjOrth Q0⁻¹ (principalSubmatrix (fun m ↦ d m = 0) (W' k))) h1
      have h3 := tendsto_conjOrth_sub Q0
        (X := fun k ↦ posPartFirstDerivDiag e0
          (conjOrth Q0⁻¹ (principalSubmatrix (fun m ↦ d m = 0) (W' k)))) h2
      exact (((SymmFrobenius.continuous_toMatrix_apply ⟨i, hi⟩ ⟨j, hj⟩).tendsto _).comp h3).congr
        fun k ↦ by simp only [Function.comp_apply, map_sub, Matrix.sub_apply]
    · simp only [map_sub, Matrix.sub_apply, toMatrix_thetaPos_diag_zero_pos d _ _ hi hj]
      exact hent
    · simp only [map_sub, Matrix.sub_apply, toMatrix_thetaPos_diag_pos_neg d _ _ hi hj]
      exact (hent.const_mul (d i / (d i - d j))).congr fun k ↦ by ring
    · simp only [map_sub, Matrix.sub_apply, toMatrix_thetaPos_diag_pos_zero d _ _ hi hj]
      exact hent
    · simp only [map_sub, Matrix.sub_apply, toMatrix_thetaPos_diag_pos_pos d _ _ hi hj]
      exact hent
  have hlim : conjOrth Q (thetaPos (diagSymm d) H' Δ') =
      thetaPos (conjOrth Q (diagSymm d)) H Δ := by
    rw [← thetaPos_conjOrth Q, conjOrth_conjOrth_inv, conjOrth_conjOrth_inv]
  rw [← hlim]
  refine (tendsto_conjOrth_sub Q (X := fun k ↦ thetaPos (diagSymm d) H' (W' k)) hdiag).congr
    fun k ↦ ?_
  simp only [← thetaPos_conjOrth Q, conjOrth_conjOrth_inv, H', W']

/-- **Theorem 6 (`thm:soa:mdvX-dmvS-def`, `eq:soa:mdvX`)**: primal second-order increments
$\Pi_+''(\bar{Z}; \bar{H}, W^{(k+1)}) - \Pi_+''(\bar{Z}; \bar{H}, W^{(k)})$ converge to
`P.mdvX Zbar Hbar`. -/
theorem StandardSdp.tendsto_secondDirDeriv_posPart_sub (P : StandardSdp n m)
    (Zbar Hbar W₀ : SymmFrobenius n) :
    let W := fun k ↦ (P.secondOrderStep Zbar Hbar)^[k] W₀
    Tendsto (fun k ↦ secondDirDeriv SymmFrobenius.posPart Zbar Hbar (W (k + 1)) -
      secondDirDeriv SymmFrobenius.posPart Zbar Hbar (W k)) atTop (𝓝 (P.mdvX Zbar Hbar)) := by
  dsimp only
  let Wt : ℕ → SymmFrobenius n := fun k ↦ (P.secondOrderStep Zbar Hbar)^[k] W₀ - upsilon Zbar Hbar
  have hWt : Tendsto (fun k ↦ Wt (k + 1) - Wt k) atTop (𝓝 (P.mdvZ Zbar Hbar)) :=
    (P.tendsto_secondOrderStep_sub Zbar Hbar W₀).congr fun k ↦ by dsimp [Wt]; abel
  refine (tendsto_thetaPos_sub_of_tendsto_sub Zbar Hbar hWt).congr fun k ↦ ?_
  rw [secondDirDeriv_posPart_eq_thetaPos_add_calE, secondDirDeriv_posPart_eq_thetaPos_add_calE]
  dsimp only [Wt]; abel

/-- **Theorem 6 (`thm:soa:mdvX-dmvS-def`, `eq:soa:mdvS`)**: dual second-order increments
$-\sigma^{-1}(\Pi_-''(\bar{Z}; \bar{H}, W^{(k+1)}) - \Pi_-''(\bar{Z}; \bar{H}, W^{(k)}))$
converge to `P.mdvS σ Zbar Hbar`. -/
theorem StandardSdp.tendsto_secondDirDeriv_negPart_sub (P : StandardSdp n m)
    (σ : ℝ) (Zbar Hbar W₀ : SymmFrobenius n) :
    let W := fun k ↦ (P.secondOrderStep Zbar Hbar)^[k] W₀
    Tendsto (fun k ↦ -σ⁻¹ • (secondDirDeriv SymmFrobenius.negPart Zbar Hbar (W (k + 1)) -
      secondDirDeriv SymmFrobenius.negPart Zbar Hbar (W k)))
      atTop (𝓝 (P.mdvS σ Zbar Hbar)) := by
  dsimp only
  have hW := P.tendsto_secondOrderStep_sub Zbar Hbar W₀
  have hpos := P.tendsto_secondDirDeriv_posPart_sub Zbar Hbar W₀
  have hneg : Tendsto (fun k ↦ secondDirDeriv SymmFrobenius.negPart Zbar Hbar
      ((P.secondOrderStep Zbar Hbar)^[k + 1] W₀) -
      secondDirDeriv SymmFrobenius.negPart Zbar Hbar ((P.secondOrderStep Zbar Hbar)^[k] W₀))
      atTop (𝓝 (thetaNeg Zbar Hbar (P.mdvZ Zbar Hbar))) := by
    have hdiff := hW.sub hpos
    rw [P.mdvX_def, show P.mdvZ Zbar Hbar - thetaPos Zbar Hbar (P.mdvZ Zbar Hbar) =
      thetaNeg Zbar Hbar (P.mdvZ Zbar Hbar) from
      (eq_sub_of_add_eq' (thetaPos_add_thetaNeg Zbar Hbar (P.mdvZ Zbar Hbar))).symm] at hdiff
    refine hdiff.congr fun k ↦ ?_
    dsimp only
    have h1 : (P.secondOrderStep Zbar Hbar)^[k + 1] W₀ -
        secondDirDeriv SymmFrobenius.posPart Zbar Hbar ((P.secondOrderStep Zbar Hbar)^[k + 1] W₀) =
        secondDirDeriv SymmFrobenius.negPart Zbar Hbar ((P.secondOrderStep Zbar Hbar)^[k + 1] W₀) :=
      (eq_sub_of_add_eq' (secondDirDeriv_posPart_add_negPart Zbar Hbar
        ((P.secondOrderStep Zbar Hbar)^[k + 1] W₀))).symm
    have h2 : (P.secondOrderStep Zbar Hbar)^[k] W₀ -
        secondDirDeriv SymmFrobenius.posPart Zbar Hbar ((P.secondOrderStep Zbar Hbar)^[k] W₀) =
        secondDirDeriv SymmFrobenius.negPart Zbar Hbar ((P.secondOrderStep Zbar Hbar)^[k] W₀) :=
      (eq_sub_of_add_eq' (secondDirDeriv_posPart_add_negPart Zbar Hbar
        ((P.secondOrderStep Zbar Hbar)^[k] W₀))).symm
    calc ((P.secondOrderStep Zbar Hbar)^[k + 1] W₀ - (P.secondOrderStep Zbar Hbar)^[k] W₀) -
          (secondDirDeriv SymmFrobenius.posPart Zbar Hbar
              ((P.secondOrderStep Zbar Hbar)^[k + 1] W₀) -
            secondDirDeriv SymmFrobenius.posPart Zbar Hbar
              ((P.secondOrderStep Zbar Hbar)^[k] W₀))
        = ((P.secondOrderStep Zbar Hbar)^[k + 1] W₀ -
            secondDirDeriv SymmFrobenius.posPart Zbar Hbar
              ((P.secondOrderStep Zbar Hbar)^[k + 1] W₀)) -
          ((P.secondOrderStep Zbar Hbar)^[k] W₀ -
            secondDirDeriv SymmFrobenius.posPart Zbar Hbar
              ((P.secondOrderStep Zbar Hbar)^[k] W₀)) := by abel
      _ = _ := by rw [h1, h2]
  simpa only [mdvS_def] using hneg.const_smul (-σ⁻¹)

/-- **Theorem 6 (`thm:soa:mdvX-dmvS-def`)**: primal–dual decomposition
$\phi(\bar{Z}; \bar{H}) = \phi_{\mathsf{P}}(\bar{Z}; \bar{H}) -
\sigma \phi_{\mathsf{D}}(\bar{Z}; \bar{H})$ for $\sigma \ne 0$. -/
theorem StandardSdp.mdvZ_eq_mdvX_sub_smul_mdvS (P : StandardSdp n m) {σ : ℝ} (hσ : σ ≠ 0)
    (Zbar Hbar : SymmFrobenius n) :
    P.mdvZ Zbar Hbar = P.mdvX Zbar Hbar - σ • P.mdvS σ Zbar Hbar := by
  rw [mdvX_def, mdvS_def, neg_smul, smul_neg, smul_inv_smul₀ hσ, sub_neg_eq_add,
    thetaPos_add_thetaNeg]

end PrimalDualIncrements

/-! ### 2. Primal–dual decoupling of $\phi(\bar{Z}; \bar{H})$ (Theorem 7) -/

section PrimalDualDecoupling
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma coneKPX_add_coneKPS_theta [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc Hbar : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (_hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar = conjOrth Q0 (diagSymm e0))
    (_he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (_he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0)
    {U V : SymmFrobenius n} (hU : U ∈ P.coneKPX isP d Q0 e0) (hV : V ∈ P.coneKPS isP d Q0 e0) :
    thetaPos Zbar Hbar (U + V) = U ∧ thetaNeg Zbar Hbar (U + V) = V := by
  obtain ⟨_, hU_neg, hUhat_0, hUhat_psd⟩ := (P.mem_coneKPX_iff isP d Q0 e0 U).mp hU
  obtain ⟨_, hV_pos, hVhat_0, hVhat_nsd⟩ := (P.mem_coneKPS_iff isP d Q0 e0 V).mp hV
  set U0 := principalSubmatrix (fun i ↦ d i = 0) U
  set V0 := principalSubmatrix (fun i ↦ d i = 0) V
  set Uhat := conjOrth Q0⁻¹ U0
  set Vhat := conjOrth Q0⁻¹ V0
  have hUhat_zero : ∀ a b : {i // d i = 0},
      e0 a < 0 ∨ e0 b < 0 ∨ (e0 a = 0 ∧ e0 b = 0 ∧ (¬ isP a.1 ∨ ¬ isP b.1)) →
      Uhat.toMatrix a b = 0 := hUhat_0
  have hVhat_zero : ∀ a b : {i // d i = 0},
      0 < e0 a ∨ 0 < e0 b ∨ (e0 a = 0 ∧ e0 b = 0 ∧ (isP a.1 ∨ isP b.1)) →
      Vhat.toMatrix a b = 0 := hVhat_0
  obtain ⟨Uhat00, hUhat00_entry⟩ : ∃ M : SymmFrobenius {a : {i // d i = 0} // e0 a = 0},
      ∀ a b, M.toMatrix a b = Uhat.toMatrix a.1 b.1 :=
    ⟨principalSubmatrix (fun a ↦ e0 a = 0) Uhat, fun _ _ ↦ rfl⟩
  obtain ⟨Vhat00, hVhat00_entry⟩ : ∃ M : SymmFrobenius {a : {i // d i = 0} // e0 a = 0},
      ∀ a b, M.toMatrix a b = Vhat.toMatrix a.1 b.1 :=
    ⟨principalSubmatrix (fun a ↦ e0 a = 0) Vhat, fun _ _ ↦ rfl⟩
  have hUhat00_psd : Uhat00 ∈ ProperCone.psdCone {a : {i // d i = 0} // e0 a = 0} :=
    ProperCone.mem_psdCone_iff.mpr <| psd_of_zero_outside (fun a ↦ isP a.1.1)
      (fun a b hab ↦ (hUhat00_entry a b).trans
        (hUhat_zero a.1 b.1 (Or.inr (Or.inr ⟨a.2, b.2, hab⟩))))
      (psd_submatrix_of_eq hUhat_psd (fun c ↦ ⟨c.1.1, c.1.2, c.2⟩)
        fun a b ↦ by simp only [hUhat00_entry, toMatrix_principalSubmatrix_apply])
  have hVhat00_pol : Vhat00 ∈ (ProperCone.psdCone {a : {i // d i = 0} // e0 a = 0}).polar :=
    ProperCone.mem_polar_psdCone_iff.mpr <| ProperCone.mem_psdCone_iff.mpr <|
      psd_of_zero_outside (fun a ↦ ¬ isP a.1.1)
        (fun a b hab ↦ by
          rw [map_neg, Matrix.neg_apply, hVhat00_entry a b,
            hVhat_zero a.1 b.1 (Or.inr (Or.inr ⟨a.2, b.2, hab.imp not_not.mp not_not.mp⟩)),
            neg_zero])
        (psd_submatrix_of_eq hVhat_nsd (fun c ↦ ⟨c.1.1, c.1.2, c.2⟩) fun a b ↦ by
          simp only [map_neg, Matrix.neg_apply, hVhat00_entry, toMatrix_principalSubmatrix_apply])
  have hUV00 : inner ℝ Uhat00 Vhat00 = 0 := by
    rw [SymmFrobenius.inner_eq_sum]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases ha : isP a.1.1
    · rw [(hVhat00_entry a b).trans
        (hVhat_zero a.1 b.1 (Or.inr (Or.inr ⟨a.2, b.2, Or.inl ha⟩))), mul_zero]
    · rw [(hUhat00_entry a b).trans
        (hUhat_zero a.1 b.1 (Or.inr (Or.inr ⟨a.2, b.2, Or.inl ha⟩))), zero_mul]
  have hmor := (ProperCone.eq_proj_and_polar_proj_iff
    (K := ProperCone.psdCone {a : {i // d i = 0} // e0 a = 0})
    (z := Uhat00 + Vhat00) (x := Uhat00) (y := Vhat00)).mpr
    ⟨hUhat00_psd, hVhat00_pol, hUV00, rfl⟩
  rw [ProperCone.psdCone_proj_eq_posPart, ProperCone.polar_psdCone_proj_eq_negPart] at hmor
  have hsum00 : principalSubmatrix (fun m ↦ e0 m = 0) (Uhat + Vhat) = Uhat00 + Vhat00 := by
    ext u v
    simp only [map_add, Matrix.add_apply, toMatrix_principalSubmatrix_apply,
      hUhat00_entry, hVhat00_entry]
  have hpos_hat : posPartFirstDerivDiag e0 (Uhat + Vhat) = Uhat := by
    ext a b
    rcases lt_trichotomy (e0 a) 0 with ha | ha | ha <;>
      rcases lt_trichotomy (e0 b) 0 with hb | hb | hb
    · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos e0 _ ha hb.le, hUhat_zero a b (Or.inl ha)]
    · rw [toMatrix_posPartFirstDerivDiag_neg_nonpos e0 _ ha hb.le, hUhat_zero a b (Or.inl ha)]
    · rw [toMatrix_posPartFirstDerivDiag_neg_pos e0 _ ha hb, map_add, Matrix.add_apply,
        hUhat_zero a b (Or.inl ha), hVhat_zero a b (Or.inr (Or.inl hb)), add_zero, mul_zero]
    · rw [toMatrix_posPartFirstDerivDiag_zero_neg e0 _ ha hb,
        hUhat_zero a b (Or.inr (Or.inl hb))]
    · rw [toMatrix_posPartFirstDerivDiag_zero_zero e0 _ ha hb, hsum00, ← hmor.1]
      exact hUhat00_entry ⟨a, ha⟩ ⟨b, hb⟩
    · rw [toMatrix_posPartFirstDerivDiag_zero_pos e0 _ ha hb, map_add, Matrix.add_apply,
        hVhat_zero a b (Or.inr (Or.inl hb)), add_zero]
    · rw [toMatrix_posPartFirstDerivDiag_pos_neg e0 _ ha hb, map_add, Matrix.add_apply,
        hUhat_zero a b (Or.inr (Or.inl hb)), hVhat_zero a b (Or.inl ha), add_zero, mul_zero]
    · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg e0 _ ha hb.ge, map_add, Matrix.add_apply,
        hVhat_zero a b (Or.inl ha), add_zero]
    · rw [toMatrix_posPartFirstDerivDiag_pos_nonneg e0 _ ha hb.le, map_add, Matrix.add_apply,
        hVhat_zero a b (Or.inl ha), add_zero]
  have hp : thetaPos Zbar Hbar (U + V) = U := by
    rw [hAlign.Zbar_eq]; ext i j
    rcases lt_trichotomy (d i) 0 with hi | hi | hi <;>
      rcases lt_trichotomy (d j) 0 with hj | hj | hj
    · rw [toMatrix_thetaPos_diag_neg_neg d _ _ hi hj, hU_neg i j (Or.inl hi)]
    · rw [toMatrix_thetaPos_diag_neg_zero d _ _ hi hj, hU_neg i j (Or.inl hi)]
    · rw [toMatrix_thetaPos_diag_neg_pos d _ _ hi hj, map_add, Matrix.add_apply,
        hU_neg i j (Or.inl hi), hV_pos i j (Or.inr hj), add_zero, mul_zero]
    · rw [toMatrix_thetaPos_diag_zero_neg d _ _ hi hj, hU_neg i j (Or.inr hj)]
    · rw [toMatrix_thetaPos_diag_zero_zero d Hbar (U + V) hi hj,
        show principalSubmatrix (fun m ↦ d m = 0) (U + V) = conjOrth Q0 (Uhat + Vhat) by
          rw [conjOrth_add, conjOrth_conjOrth_inv, conjOrth_conjOrth_inv]
          ext a b; simp only [map_add, Matrix.add_apply, toMatrix_principalSubmatrix_apply]; rfl,
        hH00, firstDirDeriv_posPart_conjOrth, conjOrth_inv_conjOrth, firstDirDeriv_posPart_diag,
        hpos_hat, show conjOrth Q0 Uhat = U0 from conjOrth_conjOrth_inv Q0 U0]; rfl
    · rw [toMatrix_thetaPos_diag_zero_pos d _ _ hi hj, map_add, Matrix.add_apply,
        hV_pos i j (Or.inr hj), add_zero]
    · rw [toMatrix_thetaPos_diag_pos_neg d _ _ hi hj, map_add, Matrix.add_apply,
        hU_neg i j (Or.inr hj), hV_pos i j (Or.inl hi), add_zero, mul_zero]
    · rw [toMatrix_thetaPos_diag_pos_zero d _ _ hi hj, map_add, Matrix.add_apply,
        hV_pos i j (Or.inl hi), add_zero]
    · rw [toMatrix_thetaPos_diag_pos_pos d _ _ hi hj, map_add, Matrix.add_apply,
        hV_pos i j (Or.inl hi), add_zero]
  have hs := thetaPos_add_thetaNeg Zbar Hbar (U + V); rw [hp] at hs
  exact ⟨hp, (eq_sub_of_add_eq' hs).trans (eq_sub_of_add_eq' rfl).symm⟩

/-- **Theorem 7 (`thm:soa:primal-dual-decouple`)**: decoupled projection decomposition of
$\phi(\bar{Z}; \bar{H})$ onto $\mathcal{K}^\circ_{\mathsf{P}}$ and
$\mathcal{K}^\circ_{\mathsf{D}}$. -/
theorem StandardSdp.mdvZ_eq_proj_coneKPX_add_coneKPS [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc Hbar : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar =
      arxiv_2602_20103.conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    P.mdvZ Zbar Hbar = (P.coneKPX isP d Q0 e0).proj (-calEP Zbar Hbar) +
      (P.coneKPS isP d Q0 e0).proj (-calE Zbar Hbar) := by
  let Ubar := (P.coneKPX isP d Q0 e0).proj (-calEP Zbar Hbar)
  let Vbar := (P.coneKPS isP d Q0 e0).proj (-calE Zbar Hbar)
  have hU_mem : Ubar ∈ P.coneKPX isP d Q0 e0 := (P.coneKPX isP d Q0 e0).proj_mem _
  have hV_mem : Vbar ∈ P.coneKPS isP d Q0 e0 := (P.coneKPS isP d Q0 e0).proj_mem _
  have hsplit : ∀ U' V' : SymmFrobenius n,
      U' ∈ P.coneKPX isP d Q0 e0 → V' ∈ P.coneKPS isP d Q0 e0 →
      inner ℝ (P.opeP Zbar Hbar - (Ubar + Vbar)) (U' + V') =
        inner ℝ (-calEP Zbar Hbar - Ubar) U' + inner ℝ (-calE Zbar Hbar - Vbar) V' := by
    intro U' V' hU' hV'
    have hUV_eq : P.opeP Zbar Hbar - (Ubar + Vbar) =
        P.projA (-calE Zbar Hbar - Vbar) + P.projAPerp (-calEP Zbar Hbar - Ubar) := by
      have hVa : P.projA Vbar = Vbar := by
        have h := P.projAPerp_apply Vbar; rw [P.projAPerp_eq_zero_of_mem_coneKPS hV_mem] at h
        exact (sub_eq_zero.mp h.symm).symm
      have hUp : P.projAPerp Ubar = Ubar := by
        rw [P.projAPerp_apply, P.projA_eq_zero_of_mem_coneKPX hU_mem, sub_zero]
      rw [P.opeP_def, map_sub, map_sub, map_neg, map_neg, hVa, hUp]; abel
    have hU'p : P.projAPerp U' = U' := by
      rw [P.projAPerp_apply, P.projA_eq_zero_of_mem_coneKPX hU', sub_zero]
    have hV'a : P.projA V' = V' := by
      have h := P.projAPerp_apply V'; rw [P.projAPerp_eq_zero_of_mem_coneKPS hV'] at h
      exact (sub_eq_zero.mp h.symm).symm
    rw [hUV_eq, inner_add_left, inner_add_right, inner_add_right]
    have h1 : inner ℝ (P.projA (-calE Zbar Hbar - Vbar)) U' = 0 := by
      rw [P.inner_projA_left, P.projA_eq_zero_of_mem_coneKPX hU', inner_zero_right]
    have h2 : inner ℝ (P.projA (-calE Zbar Hbar - Vbar)) V' =
        inner ℝ (-calE Zbar Hbar - Vbar) V' := by
      rw [P.inner_projA_left, hV'a]
    have h3 : inner ℝ (P.projAPerp (-calEP Zbar Hbar - Ubar)) U' =
        inner ℝ (-calEP Zbar Hbar - Ubar) U' := by
      rw [P.inner_projAPerp_left, hU'p]
    have h4 : inner ℝ (P.projAPerp (-calEP Zbar Hbar - Ubar)) V' = 0 := by
      rw [P.inner_projAPerp_left, P.projAPerp_eq_zero_of_mem_coneKPS hV', inner_zero_right]
    rw [h1, h2, h3, h4]; ring
  rw [P.mdvZ_def, eq_comm, ProperCone.eq_proj_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hmem : Ubar + Vbar ∈ (P.coneKPX isP d Q0 e0 : Set (SymmFrobenius n)) +
        (P.coneKPS isP d Q0 e0 : Set (SymmFrobenius n)) := ⟨Ubar, hU_mem, Vbar, hV_mem, rfl⟩
    rwa [← P.coneKP_eq_coneKPX_add_coneKPS hAlign hQ0_blk hH00 he0_P he0_D] at hmem
  · rw [hsplit Ubar Vbar hU_mem hV_mem, (P.coneKPX isP d Q0 e0).inner_sub_proj_self,
      (P.coneKPS isP d Q0 e0).inner_sub_proj_self, add_zero]
  · rw [ProperCone.mem_polar_iff]; intro Y hY
    rw [← SetLike.mem_coe, P.coneKP_eq_coneKPX_add_coneKPS hAlign hQ0_blk hH00 he0_P he0_D] at hY
    obtain ⟨U', hU', V', hV', rfl⟩ := hY
    rw [real_inner_comm, hsplit U' V' hU' hV']
    have h1 : inner ℝ (-calEP Zbar Hbar - Ubar) U' ≤ 0 := by
      rw [real_inner_comm]
      exact ProperCone.mem_polar_iff.mp ((P.coneKPX isP d Q0 e0).sub_proj_mem_polar _) U' hU'
    have h2 : inner ℝ (-calE Zbar Hbar - Vbar) V' ≤ 0 := by
      rw [real_inner_comm]
      exact ProperCone.mem_polar_iff.mp ((P.coneKPS isP d Q0 e0).sub_proj_mem_polar _) V' hV'
    linarith

/-- **Theorem 7 (`thm:soa:primal-dual-decouple`, `eq:soa:primal-dual-decoupling`)**, primal part:
$\phi_{\mathsf{P}}(\bar{Z}; \bar{H}) = \Pi_{\mathcal{K}^\circ_{\mathsf{P}}}(-\mathcal{E}^\perp)$. -/
theorem StandardSdp.mdvX_eq_proj_coneKPX [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc Hbar : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar =
      arxiv_2602_20103.conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    P.mdvX Zbar Hbar = (P.coneKPX isP d Q0 e0).proj (-calEP Zbar Hbar) := by
  rw [P.mdvX_def, P.mdvZ_eq_proj_coneKPX_add_coneKPS hAlign hQ0_blk hH00 he0_P he0_D]
  exact (coneKPX_add_coneKPS_theta hAlign hQ0_blk hH00 he0_P he0_D
    ((P.coneKPX isP d Q0 e0).proj_mem _) ((P.coneKPS isP d Q0 e0).proj_mem _)).1

/-- **Theorem 7 (`thm:soa:primal-dual-decouple`, `eq:soa:primal-dual-decoupling`)**, dual part:
$\phi_{\mathsf{D}}(\bar{Z}; \bar{H}) =
  -\sigma^{-1} \Pi_{\mathcal{K}^\circ_{\mathsf{D}}}(-\mathcal{E})$. -/
theorem StandardSdp.mdvS_eq_smul_proj_coneKPS [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc Hbar : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar =
      arxiv_2602_20103.conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    P.mdvS σ Zbar Hbar = -σ⁻¹ • (P.coneKPS isP d Q0 e0).proj (-calE Zbar Hbar) := by
  rw [P.mdvS_def, P.mdvZ_eq_proj_coneKPX_add_coneKPS hAlign hQ0_blk hH00 he0_P he0_D,
    (coneKPX_add_coneKPS_theta hAlign hQ0_blk hH00 he0_P he0_D
      ((P.coneKPX isP d Q0 e0).proj_mem _) ((P.coneKPS isP d Q0 e0).proj_mem _)).2]

private lemma norm_sq_proj_optimality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : ProperCone ℝ E) (z W : E) (hW : W ∈ K) :
    ‖K.proj z - z‖ ^ 2 + ‖W - K.proj z‖ ^ 2 ≤ ‖W - z‖ ^ 2 := by
  have hineq : inner ℝ (z - K.proj z) (W - K.proj z) ≤ 0 := K.inner_sub_proj_le_zero hW
  have h1 : W - z = (W - K.proj z) + (K.proj z - z) := by abel
  have hinner : inner ℝ (W - K.proj z) (K.proj z - z) =
      -inner ℝ (z - K.proj z) (W - K.proj z) := by
    rw [real_inner_comm, ← inner_neg_left, neg_sub]
  rw [h1, norm_add_sq_real, hinner]
  linarith

/-- **Theorem 7 (`thm:soa:primal-dual-decouple`, `eq:soa:primal-dual-decoupling`)**, `argmin` /
norm-squared optimality for $\phi_{\mathsf{P}}$. -/
theorem StandardSdp.mdvX_isMinOn_norm_sq [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc Hbar : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar =
      arxiv_2602_20103.conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    P.mdvX Zbar Hbar ∈ P.coneKPX isP d Q0 e0 ∧
      IsMinOn (fun W ↦ ‖W + calEP Zbar Hbar‖ ^ 2)
        (P.coneKPX isP d Q0 e0 : Set (SymmFrobenius n)) (P.mdvX Zbar Hbar) ∧
      (∀ W ∈ P.coneKPX isP d Q0 e0,
        ‖W + calEP Zbar Hbar‖ ^ 2 ≤ ‖P.mdvX Zbar Hbar + calEP Zbar Hbar‖ ^ 2 →
        W = P.mdvX Zbar Hbar) := by
  have heq := P.mdvX_eq_proj_coneKPX hAlign hQ0_blk hH00 he0_P he0_D
  refine ⟨heq ▸ (P.coneKPX isP d Q0 e0).proj_mem _, fun W hW ↦ ?_, fun W hW hle ↦ ?_⟩
  · have h := norm_sq_proj_optimality (P.coneKPX isP d Q0 e0) (-calEP Zbar Hbar) W hW
    rw [← heq, sub_neg_eq_add, sub_neg_eq_add] at h
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h
  · have h := norm_sq_proj_optimality (P.coneKPX isP d Q0 e0) (-calEP Zbar Hbar) W hW
    rw [← heq, sub_neg_eq_add, sub_neg_eq_add] at h
    have h0 : ‖W - P.mdvX Zbar Hbar‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

/-- **Theorem 7 (`thm:soa:primal-dual-decouple`, `eq:soa:primal-dual-decoupling`)**, `argmin` /
norm-squared optimality for $-\sigma \phi_{\mathsf{D}}$. -/
theorem StandardSdp.mdvS_isMinOn_norm_sq [DecidableEq n] {P : StandardSdp n m} {σ : ℝ}
    {Zbar Xsc Ssc Hbar : SymmFrobenius n} {isP : n → Prop} {d : n → ℝ}
    (hAlign : P.IsAlignedDiag σ Zbar Xsc Ssc isP d)
    {Q0 : orthogonalGroup {i // d i = 0} ℝ} {e0 : {i // d i = 0} → ℝ}
    (hQ0_blk : ∀ a b, isP a.1 ≠ isP b.1 → Q0.1 a b = 0)
    (hH00 : principalSubmatrix (fun i ↦ d i = 0) Hbar =
      arxiv_2602_20103.conjOrth Q0 (diagSymm e0))
    (he0_P : ∀ a, isP a.1 → 0 ≤ e0 a) (he0_D : ∀ a, ¬ isP a.1 → e0 a ≤ 0) :
    -σ • P.mdvS σ Zbar Hbar ∈ P.coneKPS isP d Q0 e0 ∧
      IsMinOn (fun W ↦ ‖W + calE Zbar Hbar‖ ^ 2)
        (P.coneKPS isP d Q0 e0 : Set (SymmFrobenius n)) (-σ • P.mdvS σ Zbar Hbar) ∧
      (∀ W ∈ P.coneKPS isP d Q0 e0,
        ‖W + calE Zbar Hbar‖ ^ 2 ≤ ‖-σ • P.mdvS σ Zbar Hbar + calE Zbar Hbar‖ ^ 2 →
        W = -σ • P.mdvS σ Zbar Hbar) := by
  have heq : -σ • P.mdvS σ Zbar Hbar = (P.coneKPS isP d Q0 e0).proj (-calE Zbar Hbar) := by
    rw [P.mdvS_eq_smul_proj_coneKPS hAlign hQ0_blk hH00 he0_P he0_D, neg_smul, neg_smul, smul_neg,
      neg_neg, smul_inv_smul₀ hAlign.sigma_pos.ne']
  refine ⟨heq ▸ (P.coneKPS isP d Q0 e0).proj_mem _, fun W hW ↦ ?_, fun W hW hle ↦ ?_⟩
  · have h := norm_sq_proj_optimality (P.coneKPS isP d Q0 e0) (-calE Zbar Hbar) W hW
    rw [← heq, sub_neg_eq_add, sub_neg_eq_add] at h
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h
  · have h := norm_sq_proj_optimality (P.coneKPS isP d Q0 e0) (-calE Zbar Hbar) W hW
    rw [← heq, sub_neg_eq_add, sub_neg_eq_add] at h
    have h0 : ‖W - (-σ • P.mdvS σ Zbar Hbar)‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

end PrimalDualDecoupling

end Papers.arxiv_2602_20103
