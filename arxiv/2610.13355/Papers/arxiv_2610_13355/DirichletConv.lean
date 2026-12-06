module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.DirichletWellPosed
public import Papers.arxiv_2610_13355.TimeDiscretization
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Semi-Discrete and Fully Discrete Dirichlet Convergence

Formalizes the remaining Section 7 convergence and stability results with homogeneous Dirichlet
volume constraints from Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the Convergence of the
Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic Model with a Bond-Breakage
Criterion* (`arXiv:2610.13355`), verified under standard Lean axioms.

## Main declarations

- Corollary 7.3 (`cnt/Dirichlet.tex:90–100`):
  `Papers.arxiv_2610_13355.tendsto_dirichletSemiDiscreteSol_c1`,
  `Papers.arxiv_2610_13355.isBigO_dirichletSemiDiscreteSol_c1`,
  `Papers.arxiv_2610_13355.tendsto_dirichletSemiDiscreteReducedSol_c0`,
  `Papers.arxiv_2610_13355.isBigO_dirichletSemiDiscreteReducedSol_c0`,
  together with `IsOpen` convenience wrappers.
- Section 7 fully discrete Dirichlet system and Lemma 7.4 (`cnt/Dirichlet.tex:48–55, 102–125`):
  `Papers.arxiv_2610_13355.dirichletFullDiscrStepOp`,
  `Papers.arxiv_2610_13355.dirichletFullDiscrResidual`,
  `Papers.arxiv_2610_13355.dirichletFullDiscrNegOne`,
  `Papers.arxiv_2610_13355.dirichletFullDiscrSeq`,
  `Papers.arxiv_2610_13355.dirichletFullDiscrReduced`,
  `Papers.arxiv_2610_13355.stability_ineq_dirichletFullDiscr`.
- Corollary 7.5 (`cnt/Dirichlet.tex:129–143`):
  `Papers.arxiv_2610_13355.tendsto_dirichletSemiDiscrete_sub_fullDiscr`,
  `Papers.arxiv_2610_13355.isBigO_dirichletSemiDiscrete_sub_fullDiscr`,
  `Papers.arxiv_2610_13355.tendsto_dirichletFullDiscrReduced_c0`,
  `Papers.arxiv_2610_13355.tendsto_dirichletFullDiscrSeq_c0`,
  `Papers.arxiv_2610_13355.tendsto_dirichletFullDiscrReduced_c0_of_secondOrder`,
  `Papers.arxiv_2610_13355.tendsto_dirichletFullDiscrSeq_c0_of_secondOrder`,
  `Papers.arxiv_2610_13355.isBigO_dirichletFullDiscrReduced_c0`,
  `Papers.arxiv_2610_13355.isBigO_dirichletFullDiscrSeq_c0`,
  `Papers.arxiv_2610_13355.isBigO_dirichletFullDiscrReduced_c0_of_secondOrder`,
  `Papers.arxiv_2610_13355.isBigO_dirichletFullDiscrSeq_c0_of_secondOrder`.

## Source correspondence

- Corollary 7.3 (semi-discrete Dirichlet convergence and $O(\kappa)$ rate): Section 7
  (`cnt/Dirichlet.tex`, lines 90–100; `\label{eqn:conteqdirich}`,
  `\label{eqn:semidiscrprobldirich}`).
- Fully discrete Dirichlet system, $\hat{G}_h^D$, consistency residual $\hat{K}_\kappa^{N,n}$, and
  Lemma 7.4 (`\label{eqn:discrprobdirich}`, `\label{eqn:defstabresdirich}`,
  `\label{lemm:stabineqdirich}`): Section 7 (`cnt/Dirichlet.tex`, lines 48–55 and 102–125).
- Corollary 7.5 (fully discrete Dirichlet convergence and $O(1/N_k + \kappa_k)$ rate,
  `\label{corol:fullconvdirich}`): Section 7 (`cnt/Dirichlet.tex`, lines 129–143).
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Corollary 7.3: Semi-Discrete Dirichlet Convergence -/

section Corollary73

private theorem embedOpC0_eq_comp {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o)) :
    embedOpC0 hΩ_meas hΩ_bdd hκ o T b_d =
      (⟨embedOp hΩ_meas hΩ_bdd hκ o,
        (embedOp hΩ_meas hΩ_bdd hκ o).continuous⟩ :
        C(DiscrSpace hΩ_bdd hκ o, SpatialLp d Ω)).comp b_d :=
  ContinuousMap.ext fun t ↦ embedOpC0_apply hΩ_meas hΩ_bdd hκ o T b_d t

private theorem embedOpProd_eq_prodMap {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) :
    embedOpProd hΩ_meas hΩ_bdd hκ o =
      (embedOp hΩ_meas hΩ_bdd hκ o).prodMap (embedOp hΩ_meas hΩ_bdd hκ o) :=
  ContinuousLinearMap.ext fun uv ↦ embedOpProd_apply hΩ_meas hΩ_bdd hκ o uv

private theorem tendsto_dirichlet_gronwall_bound {T ρ β : ℝ} {e₁ e₂ eb α : ℕ → ℝ}
    (he₁ : Tendsto e₁ atTop (nhds 0)) (he₂ : Tendsto e₂ atTop (nhds 0))
    (heb : Tendsto eb atTop (nhds 0)) (hα : Tendsto α atTop (nhds 0)) :
    Tendsto (fun n ↦ (max (e₁ n) (e₂ n) + (T / ρ) * eb n + (T / ρ) * α n) *
      Real.exp (T * max 1 (β / ρ))) atTop (nhds 0) :=
  (show ((max (0 : ℝ) 0 + (T / ρ) * 0 + (T / ρ) * 0) * Real.exp (T * max 1 (β / ρ))) = 0 by
    simp) ▸ (((he₁.max he₂).add (tendsto_const_nhds.mul heb)).add
    (tendsto_const_nhds.mul hα)).mul_const _

private theorem isBigO_dirichlet_gronwall_bound {T ρ β : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ)
    {e₁ e₂ eb α κ_seq : ℕ → ℝ} (he₁_nn : ∀ n, 0 ≤ e₁ n) (he₂_nn : ∀ n, 0 ≤ e₂ n)
    (heb_nn : ∀ n, 0 ≤ eb n) (hα_nn : ∀ n, 0 ≤ α n) (he₁ : e₁ =O[atTop] κ_seq)
    (he₂ : e₂ =O[atTop] κ_seq) (heb : eb =O[atTop] κ_seq) (hα : α =O[atTop] κ_seq) :
    (fun n ↦ (max (e₁ n) (e₂ n) + (T / ρ) * eb n + (T / ρ) * α n) *
      Real.exp (T * max 1 (β / ρ))) =O[atTop] κ_seq := by
  refine (Asymptotics.isBigO_of_le atTop fun n ↦ ?_).trans ((((he₁.add he₂).add
    (heb.const_mul_left (T / ρ))).add (hα.const_mul_left (T / ρ))).const_mul_left
      (Real.exp (T * max 1 (β / ρ))))
  have := he₁_nn n; have := he₂_nn n; have := heb_nn n; have := hα_nn n
  rw [Real.norm_of_nonneg (by positivity)]
  exact ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (max_le
    (le_add_of_nonneg_right (he₂_nn n)) (le_add_of_nonneg_left (he₁_nn n))) le_rfl) le_rfl)
    (Real.exp_pos _).le)).trans (le_abs_self _)

private theorem tendsto_dirichletTotalAlpha_seq {d : ℕ} (th : StretchThresholds) (ω : ℝ → ℝ)
    {κ_seq : ℕ → ℝ} (hκ_tend : Tendsto κ_seq atTop (nhds 0)) :
    Tendsto (fun n ↦ discrRhsAlpha d th ω (κ_seq n) + dirichletRhsAlpha d th ω (κ_seq n))
      atTop (nhds 0) := by
  simp only [discrRhsAlpha_def, dirichletRhsAlpha_def]
  simpa using (tendsto_const_nhds.mul hκ_tend).add (tendsto_const_nhds.mul hκ_tend)

private theorem isBigO_dirichletTotalAlpha_seq {d : ℕ} (th : StretchThresholds) (ω : ℝ → ℝ)
    (κ_seq : ℕ → ℝ) :
    (fun n ↦ discrRhsAlpha d th ω (κ_seq n) + dirichletRhsAlpha d th ω (κ_seq n)) =O[atTop]
      κ_seq := by
  simp only [discrRhsAlpha_def, dirichletRhsAlpha_def]
  exact ((isBigO_refl κ_seq atTop).const_mul_left _).add
    ((isBigO_refl κ_seq atTop).const_mul_left _)

variable {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsConvergentKernel d δ ω)
  {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (th : StretchThresholds)
  {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
  (hΩI_meas : MeasurableSet Ω_I) (hΩ_bdd : Bornology.IsBounded Ω)
  (hΩI_bdd : Bornology.IsBounded Ω_I) (hdisj : Disjoint Ω Ω_I)
  {κ_seq : ℕ → ℝ} (hκ_seq : ∀ n, 0 < κ_seq n) (o_seq : ℕ → EuclideanSpace ℝ (Fin d))
  (b : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)) (u₀ v₀ : SpatialLp d Ω)
  (b_d : ∀ n, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
  (u₀_d v₀_d : ∀ n, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n))
include hd hρ hdisj

section SemiDiscrC1

variable (u : C2Space T (SpatialLp d Ω))
  (hu : IsSecondOrderMemorySol hT.le ρ
    (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b u₀ v₀ u)
  (u_d : ∀ n, C2Space T (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
  (hu_d : ∀ n, IsSecondOrderMemorySol hT.le ρ
    (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq n) (o_seq n))
    (b_d n) (u₀_d n) (v₀_d n) (u_d n))
include hu hu_d

/-- Convergence in $C^1([0, T], L^\infty(\Omega)^d)$ of the semi-discrete second-order solutions
with homogeneous Dirichlet boundary conditions as $\kappa_n \to 0^+$ (Corollary 7.3). -/
theorem tendsto_dirichletSemiDiscreteSol_c1 (hκ_tend : Tendsto κ_seq atTop (nhds 0))
    (hu₀_tend : Tendsto (fun n ↦ ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖)
      atTop (nhds 0))
    (hv₀_tend : Tendsto (fun n ↦ ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖)
      atTop (nhds 0))
    (hb_tend : Tendsto (fun n ↦ ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖)
      atTop (nhds 0)) :
    Tendsto (fun n ↦
        ‖u.toC1Space - embedOpC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (u_d n).toC1Space‖)
      atTop (nhds 0) := by
  simp_rw [embedOpC1_def]
  exact tendsto_c1_sub_embed_of_discrRhsErr hT hρ
    (fun n ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n)) hu hu_d
    (add_nonneg (discrRhsBeta_nonneg th hω.toIsKernelIntegrable)
      (dirichletRhsBeta_nonneg th hω.toIsKernelIntegrable))
    (fun n ↦ add_nonneg (discrRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le)
      (dirichletRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le))
    (fun n t ↦ norm_dirichletContSumOp_historyShift_sub_embed_le hd th hω hT hΩ_meas hΩI_meas
      hΩ_bdd hΩI_bdd hdisj (hκ_seq n) (o_seq n) _ _ t)
    hu₀_tend hv₀_tend (by simpa only [← embedOpC0_eq_comp] using hb_tend)
    (tendsto_dirichletTotalAlpha_seq th ω hκ_tend)

/-- Linear $O(\kappa_n)$ convergence rate in $C^1([0, T], L^\infty(\Omega)^d)$ of the semi-discrete
second-order solutions with homogeneous Dirichlet boundary conditions (Corollary 7.3). -/
theorem isBigO_dirichletSemiDiscreteSol_c1
    (hu₀_O : (fun n ↦ ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun n ↦ ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun n ↦ ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖)
      =O[atTop] κ_seq) :
    (fun n ↦
        ‖u.toC1Space - embedOpC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (u_d n).toC1Space‖)
      =O[atTop] κ_seq := by
  simp_rw [embedOpC1_def]
  exact isBigO_c1_sub_embed_of_discrRhsErr hT hρ
    (fun n ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n)) hu hu_d
    (add_nonneg (discrRhsBeta_nonneg th hω.toIsKernelIntegrable)
      (dirichletRhsBeta_nonneg th hω.toIsKernelIntegrable))
    (fun n ↦ add_nonneg (discrRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le)
      (dirichletRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le))
    (fun n t ↦ norm_dirichletContSumOp_historyShift_sub_embed_le hd th hω hT hΩ_meas hΩI_meas
      hΩ_bdd hΩI_bdd hdisj (hκ_seq n) (o_seq n) _ _ t)
    hu₀_O hv₀_O (by simpa only [← embedOpC0_eq_comp] using hb_O)
    (isBigO_dirichletTotalAlpha_seq th ω κ_seq)

end SemiDiscrC1

section SemiDiscrReducedC0

variable (U : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
  (hU : IsReducedMemorySol hT.le ρ
    (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b u₀ v₀ U)
  (U_d : ∀ n, C1Space T (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n) ×
    DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
  (hU_d : ∀ n, IsReducedMemorySol hT.le ρ
    (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq n) (o_seq n))
    (b_d n) (u₀_d n) (v₀_d n) (U_d n))
include hU hU_d

private theorem norm_dirichletReduced_c0_le (n : ℕ) :
    ‖U.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T
        (U_d n)).toContinuousMap‖ ≤
      (max ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖
          ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖ +
        (T / ρ) * ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖ +
        (T / ρ) * (discrRhsAlpha d th ω (κ_seq n) + dirichletRhsAlpha d th ω (κ_seq n))) *
      Real.exp (T * max 1 ((discrRhsBeta d th ω + dirichletRhsBeta d th ω) / ρ)) := by
  rw [embedOpProdC1_def, embedOpProd_eq_prodMap, embedOpC0_eq_comp]
  exact norm_reduced_c0_sub_embed_le_of_discrRhsErr hT hρ
    (embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n)) hU (hU_d n)
    (add_nonneg (discrRhsBeta_nonneg th hω.toIsKernelIntegrable)
      (dirichletRhsBeta_nonneg th hω.toIsKernelIntegrable))
    (add_nonneg (discrRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le)
      (dirichletRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le))
    (fun t ↦ norm_dirichletContSumOp_historyShift_sub_embed_le hd th hω hT hΩ_meas hΩI_meas
      hΩ_bdd hΩI_bdd hdisj (hκ_seq n) (o_seq n) _ _ t)

/-- Convergence in $C^0([0, T], L^\infty(\Omega)^d \times L^\infty(\Omega)^d)$ of the
semi-discrete order-reduced Dirichlet solutions as $\kappa_n \to 0^+$ (Corollary 7.3). -/
theorem tendsto_dirichletSemiDiscreteReducedSol_c0 (hκ_tend : Tendsto κ_seq atTop (nhds 0))
    (hu₀_tend : Tendsto (fun n ↦ ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖)
      atTop (nhds 0))
    (hv₀_tend : Tendsto (fun n ↦ ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖)
      atTop (nhds 0))
    (hb_tend : Tendsto (fun n ↦ ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖)
      atTop (nhds 0)) :
    Tendsto (fun n ↦ ‖U.toContinuousMap -
        (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (U_d n)).toContinuousMap‖)
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_dirichlet_gronwall_bound (β := discrRhsBeta d th ω + dirichletRhsBeta d th ω)
      hu₀_tend hv₀_tend hb_tend (tendsto_dirichletTotalAlpha_seq th ω hκ_tend))
    (fun _ ↦ norm_nonneg _)
    (norm_dirichletReduced_c0_le hd hω hT hρ th hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hdisj hκ_seq
      o_seq b u₀ v₀ b_d u₀_d v₀_d U hU U_d hU_d)

/-- Linear $O(\kappa_n)$ convergence rate in
$C^0([0, T], L^\infty(\Omega)^d \times L^\infty(\Omega)^d)$ of the semi-discrete order-reduced
Dirichlet solutions (Corollary 7.3). -/
theorem isBigO_dirichletSemiDiscreteReducedSol_c0
    (hu₀_O : (fun n ↦ ‖u₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun n ↦ ‖v₀ - embedOp hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun n ↦ ‖b - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖)
      =O[atTop] κ_seq) :
    (fun n ↦ ‖U.toContinuousMap -
        (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq n) (o_seq n) T (U_d n)).toContinuousMap‖)
      =O[atTop] κ_seq :=
  (Asymptotics.isBigO_of_le atTop fun n ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_dirichletReduced_c0_le hd hω hT hρ th hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hdisj
      hκ_seq o_seq b u₀ v₀ b_d u₀_d v₀_d U hU U_d hU_d n).trans (le_abs_self _)).trans
    (isBigO_dirichlet_gronwall_bound (β := discrRhsBeta d th ω + dirichletRhsBeta d th ω) hT.le hρ
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (fun n ↦ add_nonneg (discrRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le)
        (dirichletRhsAlpha_nonneg th hω.toIsKernelIntegrable (hκ_seq n).le))
      hu₀_O hv₀_O hb_O (isBigO_dirichletTotalAlpha_seq th ω κ_seq))

end SemiDiscrReducedC0

end Corollary73

section Corollary73Open

/-- Open-domain wrapper for `tendsto_dirichletSemiDiscreteSol_c1` when $\Omega$ and $\Omega_I$
are open, bounded, and disjoint (Corollary 7.3). -/
theorem tendsto_dirichletSemiDiscreteSol_c1_of_isOpen {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (th : StretchThresholds)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩI_open : IsOpen Ω_I)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I)
    (hdisj : Disjoint Ω Ω_I) {κ_seq : ℕ → ℝ} (hκ_seq : ∀ n, 0 < κ_seq n)
    (o_seq : ℕ → EuclideanSpace ℝ (Fin d)) (b : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω))
    (u₀ v₀ : SpatialLp d Ω)
    (b_d : ∀ n, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
    (u₀_d v₀_d : ∀ n, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)) (u : C2Space T (SpatialLp d Ω))
    (hu : IsSecondOrderMemorySol hT.le ρ (dirichletContSumOp th hω.toIsAdmissibleKernel hT
      hΩ_open.measurableSet hΩI_open.measurableSet) b u₀ v₀ u)
    (u_d : ∀ n, C2Space T (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
    (hu_d : ∀ n, IsSecondOrderMemorySol hT.le ρ
      (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq n) (o_seq n))
      (b_d n) (u₀_d n) (v₀_d n) (u_d n))
    (hκ_tend : Tendsto κ_seq atTop (nhds 0))
    (hu₀_tend : Tendsto (fun n ↦ ‖u₀ -
      embedOp hΩ_open.measurableSet hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖) atTop (nhds 0))
    (hv₀_tend : Tendsto (fun n ↦ ‖v₀ -
      embedOp hΩ_open.measurableSet hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖) atTop (nhds 0))
    (hb_tend : Tendsto (fun n ↦ ‖b -
      embedOpC0 hΩ_open.measurableSet hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖) atTop (nhds 0)) :
    Tendsto (fun n ↦ ‖u.toC1Space -
      embedOpC1 hΩ_open.measurableSet hΩ_bdd (hκ_seq n) (o_seq n) T (u_d n).toC1Space‖)
      atTop (nhds 0) :=
  tendsto_dirichletSemiDiscreteSol_c1 hd hω hT hρ th hΩ_open.measurableSet hΩI_open.measurableSet
    hΩ_bdd hΩI_bdd hdisj hκ_seq o_seq b u₀ v₀ b_d u₀_d v₀_d u hu u_d hu_d hκ_tend hu₀_tend
    hv₀_tend hb_tend

/-- Open-domain wrapper for `isBigO_dirichletSemiDiscreteSol_c1` when $\Omega$ and $\Omega_I$
are open, bounded, and disjoint (Corollary 7.3). -/
theorem isBigO_dirichletSemiDiscreteSol_c1_of_isOpen {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (th : StretchThresholds)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩI_open : IsOpen Ω_I)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I)
    (hdisj : Disjoint Ω Ω_I) {κ_seq : ℕ → ℝ} (hκ_seq : ∀ n, 0 < κ_seq n)
    (o_seq : ℕ → EuclideanSpace ℝ (Fin d)) (b : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω))
    (u₀ v₀ : SpatialLp d Ω)
    (b_d : ∀ n, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
    (u₀_d v₀_d : ∀ n, DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)) (u : C2Space T (SpatialLp d Ω))
    (hu : IsSecondOrderMemorySol hT.le ρ (dirichletContSumOp th hω.toIsAdmissibleKernel hT
      hΩ_open.measurableSet hΩI_open.measurableSet) b u₀ v₀ u)
    (u_d : ∀ n, C2Space T (DiscrSpace hΩ_bdd (hκ_seq n) (o_seq n)))
    (hu_d : ∀ n, IsSecondOrderMemorySol hT.le ρ
      (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq n) (o_seq n))
      (b_d n) (u₀_d n) (v₀_d n) (u_d n))
    (hu₀_O : (fun n ↦ ‖u₀ -
      embedOp hΩ_open.measurableSet hΩ_bdd (hκ_seq n) (o_seq n) (u₀_d n)‖) =O[atTop] κ_seq)
    (hv₀_O : (fun n ↦ ‖v₀ -
      embedOp hΩ_open.measurableSet hΩ_bdd (hκ_seq n) (o_seq n) (v₀_d n)‖) =O[atTop] κ_seq)
    (hb_O : (fun n ↦ ‖b -
      embedOpC0 hΩ_open.measurableSet hΩ_bdd (hκ_seq n) (o_seq n) T (b_d n)‖) =O[atTop] κ_seq) :
    (fun n ↦ ‖u.toC1Space -
      embedOpC1 hΩ_open.measurableSet hΩ_bdd (hκ_seq n) (o_seq n) T (u_d n).toC1Space‖)
      =O[atTop] κ_seq :=
  isBigO_dirichletSemiDiscreteSol_c1 hd hω hT hρ th hΩ_open.measurableSet hΩI_open.measurableSet
    hΩ_bdd hΩI_bdd hdisj hκ_seq o_seq b u₀ v₀ b_d u₀_d v₀_d u hu u_d hu_d hu₀_O hv₀_O hb_O

end Corollary73Open

/-! ### 2. Fully Discrete Dirichlet Scheme and Stability Inequality (Lemma 7.4) -/

section DirichletFullDiscr

section DirichletFullDiscrDefs

variable {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (th : StretchThresholds) (ω : ℝ → ℝ)
  {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
  (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
  (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))

/-- Discrete one-step Dirichlet operator $\hat{G}_h^D((\phi, \psi), t) =
(\psi(0), \vec{F}_\kappa(\tau_{-h}\phi) + \vec{\mathbf{b}}_\kappa^D(\tau_{-h}\phi) +
\vec{\mathbf{b}}_\kappa(t))$. -/
noncomputable def dirichletFullDiscrStepOp {h : ℝ} (hh : 0 ≤ h)
    (Φ : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o))
    (t : Set.Icc (0 : ℝ) T) : DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o :=
  centralDiffStepOp hT hh (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b Φ t

/-- Explicit unfolding formula for `dirichletFullDiscrStepOp`. -/
theorem dirichletFullDiscrStepOp_def {h : ℝ} (hh : 0 ≤ h)
    (Φ : LinftyPtw (Set.Icc (-T) (0 : ℝ)) (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o))
    (t : Set.Icc (0 : ℝ) T) :
    dirichletFullDiscrStepOp hT th ω hΩ_bdd hΩI_bdd hκ o b hh Φ t =
      centralDiffStepOp hT hh (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b Φ t := by rfl

variable {N : ℕ} (hN : 1 ≤ N)

/-- Consistency residual $\hat{K}_\kappa^{N, n}$ for the semi-discrete Dirichlet solution
(`eqn:defstabresdirich`). -/
noncomputable def dirichletFullDiscrResidual
    (U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) (n : ℕ) :
    DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o :=
  centralDiffResidual hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b U n

/-- Explicit unfolding formula for `dirichletFullDiscrResidual`. -/
theorem dirichletFullDiscrResidual_def
    (U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) (n : ℕ) :
    dirichletFullDiscrResidual hT th ω hΩ_bdd hΩI_bdd hκ o b hN U n =
      centralDiffResidual hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b U n := by rfl

variable (u₀ v₀ : DiscrSpace hΩ_bdd hκ o)

/-- Ghost initial displacement $\vec{\mathbf{u}}_\kappa^{-1, N}$ for the fully discrete
Dirichlet central-difference scheme (`eqn:discrprobdirich`). -/
noncomputable def dirichletFullDiscrNegOne : DiscrSpace hΩ_bdd hκ o :=
  centralDiffNegOne hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀

/-- Explicit formula for `dirichletFullDiscrNegOne`. -/
theorem dirichletFullDiscrNegOne_def :
    dirichletFullDiscrNegOne hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ =
      centralDiffNegOne hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀ := by
  rfl

/-- Fully discrete peridynamic displacement sequence $(\vec{\mathbf{u}}_\kappa^{n, N})$ with
homogeneous Dirichlet boundary conditions (`eqn:discrprobdirich`). -/
noncomputable def dirichletFullDiscrSeq (n : ℕ) : DiscrSpace hΩ_bdd hκ o :=
  centralDiffSeq hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀ n

/-- Explicit formula for `dirichletFullDiscrSeq`. -/
theorem dirichletFullDiscrSeq_def (n : ℕ) :
    dirichletFullDiscrSeq hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ n =
      centralDiffSeq hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀ n := by rfl

/-- Initial value $\vec{\mathbf{u}}_\kappa^{0, N} = \vec{u}_0^\kappa$ of
`dirichletFullDiscrSeq`. -/
@[simp] theorem dirichletFullDiscrSeq_zero :
    dirichletFullDiscrSeq hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ 0 = u₀ :=
  centralDiffSeq_zero hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀

/-- First step $\vec{\mathbf{u}}_\kappa^{1, N}$ of the fully discrete Dirichlet scheme. -/
theorem dirichletFullDiscrSeq_one :
    dirichletFullDiscrSeq hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ 1 =
      (2 : ℝ) • u₀ - dirichletFullDiscrNegOne hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ +
        ((T / N) ^ 2) • (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o
          (interpHistory hT (T / N) 1
            (dirichletFullDiscrSeq hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀)) +
          b (gridTime hT hN 0)) :=
  centralDiffSeq_one hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀

/-- General step recurrence for `dirichletFullDiscrSeq` (`eqn:discrprobdirich`). -/
theorem dirichletFullDiscrSeq_add_two (m : ℕ) :
    dirichletFullDiscrSeq hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ (m + 2) =
      (2 : ℝ) • dirichletFullDiscrSeq hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ (m + 1) -
        dirichletFullDiscrSeq hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ m +
        ((T / N) ^ 2) • (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o
          (interpHistory hT (T / N) (m + 2)
            (dirichletFullDiscrSeq hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀)) +
          b (gridTime hT hN (m + 1))) :=
  centralDiffSeq_add_two hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀ m

/-- First-order reduced fully discrete Dirichlet state $\hat{\mathbf{u}}_\kappa^{n, N}$. -/
noncomputable def dirichletFullDiscrReduced (n : ℕ) :
    DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o :=
  centralDiffReduced hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀ n

/-- Explicit formula for `dirichletFullDiscrReduced`. -/
theorem dirichletFullDiscrReduced_def (n : ℕ) :
    dirichletFullDiscrReduced hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ n =
      centralDiffReduced hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀ n := by
  rfl

/-- First component of `dirichletFullDiscrReduced` equals `dirichletFullDiscrSeq`. -/
@[simp] theorem dirichletFullDiscrReduced_fst (n : ℕ) :
    (dirichletFullDiscrReduced hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ n).1 =
      dirichletFullDiscrSeq hT th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ n :=
  centralDiffReduced_fst hT hN (dirichletDiscrSumOp hT th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀ n

end DirichletFullDiscrDefs

/-- Stability inequality with the Dirichlet boundary force term for all $N \ge 1$,
$1 \le n \le N$, and $\kappa > 0$ (Lemma 7.4). -/
theorem stability_ineq_dirichletFullDiscr {d : ℕ} {T δ : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (th : StretchThresholds) {ω : ℝ → ℝ}
    (hω : IsMonotoneKernel d δ ω) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀ v₀ : DiscrSpace hΩ_bdd hκ o)
    (U : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) :
    let h := T / N
    (1 - h) * ‖U (gridTime hT.le hN n) -
        dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ n‖ ≤
      h * ‖dirichletFullDiscrResidual hT.le th ω hΩ_bdd hΩI_bdd hκ o b hN U n‖ +
        ‖U (gridTime hT.le hN (n - 1)) -
          dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ (n - 1)‖ +
        h * (discrLipConst d th (discrKernelBound d ω) +
            discrLipConst d th (discrKernelBound d ω)) *
          ‖interpHistory hT.le h n
              (dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀) -
            LinftyPtw.ofContinuousMapCLM (historyShift (ContinuousMap.fst.comp U.toContinuousMap)
              (gridTime hT.le hN (n - 1)))‖ := by
  have h := stability_ineq_centralDiff hT hN hn1 hnN
    (lipschitzWith_dirichletDiscrSumOp hT.le th hω hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hκ o)
    b u₀ v₀ U
  have hseq : dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀ =
      centralDiffSeq hT.le hN (dirichletDiscrSumOp hT.le th ω hΩ_bdd hΩI_bdd hκ o) b u₀ v₀ :=
    funext (dirichletFullDiscrSeq_def hT.le th ω hΩ_bdd hΩI_bdd hκ o b hN u₀ v₀)
  simp only [centralDiffError_def, dirichletFullDiscrReduced_def, dirichletFullDiscrResidual_def,
    hseq] at h ⊢
  simpa only [two_mul] using
    (show _ ≤ _ + _ + (T / ↑N) * ((2 * discrLipConst d th (discrKernelBound d ω) : ℝ)) * _ from h)

end DirichletFullDiscr

/-! ### 3. Corollary 7.5: Fully Discrete Dirichlet Convergence and Rates -/

section Corollary75

section Helpers

private theorem dirichlet_discr_norm_sub_via_embed {d : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (b : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)) (t t' : Set.Icc (0 : ℝ) T) :
    ‖b t - b t'‖ ≤ ‖embedOpC0 hΩ_meas hΩ_bdd hκ o T b - b_cont‖ +
      ‖b_cont t - b_cont t'‖ + ‖embedOpC0 hΩ_meas hΩ_bdd hκ o T b - b_cont‖ := by
  have hb_e : ∀ s, ‖embedOp hΩ_meas hΩ_bdd hκ o (b s) - b_cont s‖ ≤
      ‖embedOpC0 hΩ_meas hΩ_bdd hκ o T b - b_cont‖ := fun s ↦ by
    simpa only [ContinuousMap.sub_apply, embedOpC0_apply] using
      ContinuousMap.norm_coe_le_norm (embedOpC0 hΩ_meas hΩ_bdd hκ o T b - b_cont) s
  rw [← norm_embedOp (hΩ_meas := hΩ_meas) (hΩ_bdd := hΩ_bdd) (hκ := hκ) (o := o), map_sub,
    show embedOp hΩ_meas hΩ_bdd hκ o (b t) - embedOp hΩ_meas hΩ_bdd hκ o (b t') =
      (embedOp hΩ_meas hΩ_bdd hκ o (b t) - b_cont t) + (b_cont t - b_cont t') +
        (b_cont t' - embedOp hΩ_meas hΩ_bdd hκ o (b t')) by abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (hb_e t) le_rfl) ((norm_sub_rev _ _).trans_le (hb_e t')))

private theorem norm_dirichletFullDiscrReduced_sub_embed_le {d : ℕ} {T : ℝ} (hT : 0 < T)
    (th : StretchThresholds) (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (hN : 1 ≤ N) (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o) (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (U_d : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) (n : ℕ) :
    ‖U_cont (gridTime hT.le hN n) - embedOpProd hΩ_meas hΩ_bdd hκ o
        (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)‖ ≤
      ‖U_cont.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap‖ +
        ‖U_d (gridTime hT.le hN n) -
          dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n‖ := by
  let t := gridTime hT.le hN n
  let u_full := dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n
  have h1 : ‖U_cont t - embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t)‖ ≤
      ‖U_cont.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap‖ := by
    have heq : embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t) =
        (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap t := by
      rw [embedOpProdC1_apply, embedOpProd_apply]
    rw [heq]
    exact ContinuousMap.norm_coe_le_norm
      (U_cont.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap) t
  have h2 : ‖embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t) - embedOpProd hΩ_meas hΩ_bdd hκ o u_full‖ =
      ‖U_d t - u_full‖ := by
    rw [← map_sub, norm_embedOpProd]
  calc ‖U_cont t - embedOpProd hΩ_meas hΩ_bdd hκ o u_full‖
      = ‖(U_cont t - embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t)) +
          (embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t) -
            embedOpProd hΩ_meas hΩ_bdd hκ o u_full)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖U_cont t - embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t)‖ +
          ‖embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t) -
            embedOpProd hΩ_meas hΩ_bdd hκ o u_full‖ := norm_add_le _ _
    _ ≤ ‖U_cont.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap‖ +
          ‖U_d t - u_full‖ := add_le_add h1 h2.le

private theorem sup_dirichletFullDiscrReduced_sub_embed_le {d : ℕ} {T : ℝ} (hT : 0 < T)
    (th : StretchThresholds) (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (hN : 1 ≤ N) (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o) (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (U_d : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) :
    Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le hN n) - embedOpProd hΩ_meas hΩ_bdd hκ o
          (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)‖) ≤
      ‖U_cont.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap‖ +
        Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
          ‖U_d (gridTime hT.le hN n) -
            dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n‖) :=
  Finset.sup'_le _ _ fun n hn ↦
    (norm_dirichletFullDiscrReduced_sub_embed_le hT th ω hΩ_meas hΩ_bdd hΩI_bdd hκ o hN b_d
      u₀_d v₀_d U_cont U_d n).trans (add_le_add le_rfl (Finset.le_sup' (f := fun m ↦
        ‖U_d (gridTime hT.le hN m) -
          dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d m‖) hn))

private theorem sup_dirichletFullDiscrReduced_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    (th : StretchThresholds) (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (hN : 1 ≤ N) (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o) (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω)) :
    0 ≤ Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le hN n) - embedOpProd hΩ_meas hΩ_bdd hκ o
          (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)‖) :=
  (norm_nonneg _).trans (Finset.le_sup' (f := fun n ↦
    ‖U_cont (gridTime hT.le hN n) - embedOpProd hΩ_meas hΩ_bdd hκ o
      (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)‖)
    (Finset.mem_range.mpr (Nat.zero_lt_succ N)))

private theorem sup_dirichletFullDiscrSeq_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    (th : StretchThresholds) (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (hN : 1 ≤ N) (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o) (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω)) :
    0 ≤ Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
        ‖(U_cont (gridTime hT.le hN n)).1 - embedOp hΩ_meas hΩ_bdd hκ o
          (dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)‖) :=
  (norm_nonneg _).trans (Finset.le_sup' (f := fun n ↦
    ‖(U_cont (gridTime hT.le hN n)).1 - embedOp hΩ_meas hΩ_bdd hκ o
      (dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)‖)
    (Finset.mem_range.mpr (Nat.zero_lt_succ N)))

private theorem sup_dirichletFullDiscrSeq_le_sup_reduced {d : ℕ} {T : ℝ} (hT : 0 < T)
    (th : StretchThresholds) (ω : ℝ → ℝ) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩI_bdd : Bornology.IsBounded Ω_I) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (hN : 1 ≤ N) (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o) (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω)) :
    Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
        ‖(U_cont (gridTime hT.le hN n)).1 - embedOp hΩ_meas hΩ_bdd hκ o
          (dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)‖) ≤
      Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le hN n) - embedOpProd hΩ_meas hΩ_bdd hκ o
          (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)‖) := by
  refine Finset.sup'_le _ _ fun n hn ↦ ?_
  have hsub : (U_cont (gridTime hT.le hN n)).1 - embedOp hΩ_meas hΩ_bdd hκ o
        (dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n) =
      (U_cont (gridTime hT.le hN n) - embedOpProd hΩ_meas hΩ_bdd hκ o
        (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)).1 := by
    rw [← dirichletFullDiscrReduced_fst hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n,
      Prod.fst_sub, embedOpProd_apply]
  have hfst : ‖(U_cont (gridTime hT.le hN n)).1 - embedOp hΩ_meas hΩ_bdd hκ o
        (dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)‖ ≤
      ‖U_cont (gridTime hT.le hN n) - embedOpProd hΩ_meas hΩ_bdd hκ o
        (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d n)‖ := by
    rw [hsub]; exact norm_fst_le _
  exact hfst.trans (Finset.le_sup' (f := fun m ↦
    ‖U_cont (gridTime hT.le hN m) - embedOpProd hΩ_meas hΩ_bdd hκ o
      (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd hκ o b_d hN u₀_d v₀_d m)‖) hn)

end Helpers

section TemporalDirichlet

variable {d : ℕ} {T δ : ℝ} (hT : 0 < T) (th : StretchThresholds) {ω : ℝ → ℝ}
  (hω : IsMonotoneKernel d δ ω) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
  (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
  (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I)
  {κ_seq : ℕ → ℝ} (hκ_seq : ∀ k, 0 < κ_seq k) (o_seq : ℕ → EuclideanSpace ℝ (Fin d))
  (N : ℕ → ℕ) (hN_pos : ∀ k, 1 ≤ N k) (hN_tendsto : Tendsto N atTop atTop)
  (u₀ : ∀ k, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
  (v₀ : ∀ k, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
  (b : ∀ k, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
include hω hΩ_meas hΩI_meas hN_tendsto

/-- Uniform temporal convergence
$\max_{0 \le n \le N_k} \|\vec{\mathbf{u}}_{\mathrm{Red}}^{\kappa_k}(t_n^{N_k}) -
\hat{\mathbf{u}}_{\kappa_k}^{n, N_k}\|_\infty \to 0$ as $N_k \to \infty$ for the Dirichlet
semi-discrete and fully discrete schemes. -/
theorem tendsto_dirichletSemiDiscrete_sub_fullDiscr {u₀_cont v₀_cont : SpatialLp d Ω}
    {b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)}
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀ k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀ k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b k))
      atTop (nhds b_cont))
    (U : ∀ k, C1Space T
      (DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k) × DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
    (hU : ∀ k, IsReducedMemorySol hT.le 1
      (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k))
      (b k) (u₀ k) (v₀ k) (U k)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U k (gridTime hT.le (hN_pos k) n) - dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd
          (hκ_seq k) (o_seq k) (b k) (hN_pos k) (u₀ k) (v₀ k) n‖))
      atTop (nhds 0) := by
  have hbdd := bddAbove_range_semiDiscreteInput hΩ_bdd hκ_seq o_seq u₀ v₀ b hΩ_meas hu₀ hv₀ hb
  have hb_equi : ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ t t' : Set.Icc (0 : ℝ) T,
      |t.1 - t'.1| ≤ T / N k → ‖b k t - b k t'‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous b_cont.continuous) (ε / 3) (by positivity)
    have hb_ev : ∀ᶠ k in atTop,
        ‖embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b k) - b_cont‖ < ε / 3 :=
      eventually_atTop.mpr (by simpa only [dist_eq_norm] using
        Metric.tendsto_atTop.mp hb (ε / 3) (by positivity))
    have ht : Tendsto (fun k ↦ T / (N k : ℝ)) atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN_tendsto)).const_mul T)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hb_ev.and (ht.eventually_lt_const hδ'_pos))
    refine ⟨k₀, fun k hk t t' htt' ↦ ?_⟩; obtain ⟨hb_k, hTN_k⟩ := hk₀ k hk
    have htri := dirichlet_discr_norm_sub_via_embed hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (b k)
      b_cont t t'
    have h2 : ‖b_cont t - b_cont t'‖ < ε / 3 := by
      rw [← dist_eq_norm]; exact hδ' (a := t) (b := t')
        (by rw [Subtype.dist_eq, Real.dist_eq]; exact lt_of_le_of_lt htt' hTN_k)
    linarith
  simp only [dirichletFullDiscrReduced_def, ← centralDiffError_def]
  exact tendsto_centralDiffError_of_equicont hT (fun k ↦ DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
    N hN_pos hN_tendsto (fun k ↦ dirichletDiscrSumOp hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k))
    (fun k ↦ lipschitzWith_dirichletDiscrSumOp hT.le th hω hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd
      (hκ_seq k) (o_seq k))
    (fun k ↦ dirichletDiscrSumOp_zero hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k))
    b u₀ v₀ U (fun k ↦ by
      rw [show dirichletDiscrSumOp hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) ∘
          LinftyPtw.ofContinuousMapCLM =
          dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) from
        funext fun u ↦ by
          rw [dirichletDiscrSumOpC0_def, Function.comp_apply, dirichletDiscrSumOp_def,
            discrOperatorC0_def, dirichletDiscrForceC0_def]]
      exact hU k)
    (fun k ↦ (le_csSup hbdd ⟨k, rfl⟩).trans_eq (semiDiscreteInputSup_def _ _ _ _ _ _).symm)
    hb_equi

/-- Quantitative temporal convergence rate $\mathcal{O}(1/N_k + r_k)$ between the Dirichlet
semi-discrete and fully discrete solutions when the continuum forcing is time-Lipschitz and the
discrete forcing converges at rate $\mathcal{O}(r_k)$. -/
theorem isBigO_dirichletSemiDiscrete_sub_fullDiscr
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖u₀ k‖ + ‖v₀ k‖ + ‖b k‖))
    {b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)} {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    {r : ℕ → ℝ} (hr_nn : ∀ᶠ k in atTop, 0 ≤ r k)
    (hb_rate :
      (fun k ↦ ‖embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b k) - b_cont‖) =O[atTop] r)
    (U : ∀ k, C1Space T
      (DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k) × DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
    (hU : ∀ k, IsReducedMemorySol hT.le 1
      (dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k))
      (b k) (u₀ k) (v₀ k) (U k)) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U k (gridTime hT.le (hN_pos k) n) - dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd
          (hκ_seq k) (o_seq k) (b k) (hN_pos k) (u₀ k) (v₀ k) n‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + r k) := by
  obtain ⟨C, hC_ev⟩ := hb_rate.bound; let C_pos := max C 0; let C_b := max (L_b : ℝ) (2 * C_pos)
  have hb_osc : ∀ᶠ k in atTop, ∀ t t' : Set.Icc (0 : ℝ) T,
      |t.1 - t'.1| ≤ T / N k → ‖b k t - b k t'‖ ≤ C_b * (T / N k + r k) := by
    filter_upwards [hC_ev, hr_nn] with k hk hkr t t' htt'
    have hbound_k : ‖embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b k) - b_cont‖ ≤
        C_pos * r k := by
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hkr] at hk
      exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hkr)
    have h2 : ‖b_cont t - b_cont t'‖ ≤ (L_b : ℝ) * (T / N k) := by
      have hlip := hb_lip.dist_le_mul t t'
      rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left htt' L_b.coe_nonneg)
    have htri := dirichlet_discr_norm_sub_via_embed hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (b k)
      b_cont t t'
    have hNk_pos : (0 : ℝ) < N k := (by exact_mod_cast hN_pos k)
    calc ‖b k t - b k t'‖ ≤ (L_b : ℝ) * (T / N k) + (2 * C_pos) * r k := by linarith
      _ ≤ C_b * (T / N k + r k) := by
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (div_pos hT hNk_pos).le) (mul_le_mul_of_nonneg_right (le_max_right _ _) hkr)
  simp only [dirichletFullDiscrReduced_def, ← centralDiffError_def]
  exact isBigO_centralDiffError hT (fun k ↦ DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
    N hN_pos hN_tendsto (fun k ↦ dirichletDiscrSumOp hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k))
    (fun k ↦ lipschitzWith_dirichletDiscrSumOp hT.le th hω hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd
      (hκ_seq k) (o_seq k))
    (fun k ↦ dirichletDiscrSumOp_zero hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k))
    b u₀ v₀ U (fun k ↦ by
      rw [show dirichletDiscrSumOp hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) ∘
          LinftyPtw.ofContinuousMapCLM =
          dirichletDiscrSumOpC0 hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) from
        funext fun u ↦ by
          rw [dirichletDiscrSumOpC0_def, Function.comp_apply, dirichletDiscrSumOp_def,
            discrOperatorC0_def, dirichletDiscrForceC0_def]]
      exact hU k)
    (fun k ↦ (le_csSup hbdd ⟨k, rfl⟩).trans_eq (semiDiscreteInputSup_def _ _ _ _ _ _).symm)
    hr_nn (le_trans (by positivity) (le_max_right (L_b : ℝ) _)) hb_osc

end TemporalDirichlet

section SpaceTimeDirichlet

variable {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsConvergentKernel d δ ω)
  {T : ℝ} (hT : 0 < T) (th : StretchThresholds) {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))}
  (hΩ_meas : MeasurableSet Ω) (hΩI_meas : MeasurableSet Ω_I)
  (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I) (hdisj : Disjoint Ω Ω_I)
  {κ_seq : ℕ → ℝ} (hκ_seq : ∀ k, 0 < κ_seq k) (hκ_tend : Tendsto κ_seq atTop (nhds 0))
  (o_seq : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ → ℕ) (hN_pos : ∀ k, 1 ≤ N k)
  (hN_tendsto : Tendsto N atTop atTop) {b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)}
  {u₀_cont v₀_cont : SpatialLp d Ω}
  (b_d : ∀ k, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
  (u₀_d v₀_d : ∀ k, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
include hd hω hΩ_meas hΩI_meas hdisj hκ_tend hN_tendsto

/-- Convergence of the fully discrete first-order reduced Dirichlet scheme to the continuum
reduced Dirichlet solution ($\rho = 1$) in the uniform discrete time norm over $[0, T]$ as
$N_k \to \infty$ and $\kappa_k \to 0^+$ (Corollary 7.5). -/
theorem tendsto_dirichletFullDiscrReduced_c0
    (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (hU_cont : IsReducedMemorySol hT.le 1
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      U_cont)
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le (hN_pos k) n) -
          embedOpProd hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖))
      atTop (nhds 0) := by
  choose U_d hU_d using fun k ↦
    (existsUnique_dirichletSemiDiscreteReducedSol hT one_pos th hω.toIsMonotoneKernel hΩ_meas
      hΩI_meas hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k) (u₀_d k) (v₀_d k)).exists
  have hsemi : Tendsto (fun k ↦ ‖U_cont.toContinuousMap -
      (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (U_d k)).toContinuousMap‖)
      atTop (nhds 0) := by
    refine tendsto_dirichletSemiDiscreteReducedSol_c0 hd hω hT one_pos th hΩ_meas hΩI_meas hΩ_bdd
      hΩI_bdd hdisj hκ_seq o_seq b_cont u₀_cont v₀_cont b_d u₀_d v₀_d U_cont hU_cont U_d hU_d
      hκ_tend ?_ ?_ ?_
    · exact (tendsto_iff_norm_sub_tendsto_zero.mp hu₀).congr fun k ↦ norm_sub_rev _ _
    · exact (tendsto_iff_norm_sub_tendsto_zero.mp hv₀).congr fun k ↦ norm_sub_rev _ _
    · exact (tendsto_iff_norm_sub_tendsto_zero.mp hb).congr fun k ↦ norm_sub_rev _ _
  have hfull : Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
      ‖U_d k (gridTime hT.le (hN_pos k) n) - dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd
        (hκ_seq k) (o_seq k) (b_d k) (hN_pos k) (u₀_d k) (v₀_d k) n‖))
      atTop (nhds 0) :=
    tendsto_dirichletSemiDiscrete_sub_fullDiscr hT th hω.toIsMonotoneKernel hΩ_meas hΩI_meas
      hΩ_bdd hΩI_bdd hκ_seq o_seq N hN_pos hN_tendsto u₀_d v₀_d b_d hu₀ hv₀ hb U_d hU_d
  have hsum : Tendsto (fun k ↦ ‖U_cont.toContinuousMap -
        (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (U_d k)).toContinuousMap‖ +
      Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U_d k (gridTime hT.le (hN_pos k) n) - dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd
          (hκ_seq k) (o_seq k) (b_d k) (hN_pos k) (u₀_d k) (v₀_d k) n‖))
      atTop (nhds 0) := by
    simpa only [add_zero] using hsemi.add hfull
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k ↦ sup_dirichletFullDiscrReduced_nonneg hT th ω hΩ_meas hΩ_bdd hΩI_bdd (hκ_seq k)
      (o_seq k) (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont)
    (fun k ↦ sup_dirichletFullDiscrReduced_sub_embed_le hT th ω hΩ_meas hΩ_bdd hΩI_bdd (hκ_seq k)
      (o_seq k) (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont (U_d k))

/-- Convergence of the fully discrete Dirichlet displacement sequence
$\mathcal{K}_{\kappa_k} \vec{\mathbf{u}}_{\kappa_k}^{n, N_k}$ to the first component of the
continuum reduced Dirichlet solution ($\rho = 1$) (Corollary 7.5). -/
theorem tendsto_dirichletFullDiscrSeq_c0
    (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (hU_cont : IsReducedMemorySol hT.le 1
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      U_cont)
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖(U_cont (gridTime hT.le (hN_pos k) n)).1 -
          embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖))
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_dirichletFullDiscrReduced_c0 hd hω hT th hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hdisj hκ_seq
      hκ_tend o_seq N hN_pos hN_tendsto b_d u₀_d v₀_d U_cont hU_cont hu₀ hv₀ hb)
    (fun k ↦ sup_dirichletFullDiscrSeq_nonneg hT th ω hΩ_meas hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k)
      (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont)
    (fun k ↦ sup_dirichletFullDiscrSeq_le_sup_reduced hT th ω hΩ_meas hΩ_bdd hΩI_bdd (hκ_seq k)
      (o_seq k) (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont)

/-- Convergence of the fully discrete first-order reduced Dirichlet scheme to the reduced lift
`u_cont.toReduced` of a second-order continuum Dirichlet solution ($\rho = 1$) (Corollary 7.5). -/
theorem tendsto_dirichletFullDiscrReduced_c0_of_secondOrder
    (u_cont : C2Space T (SpatialLp d Ω))
    (hu_cont : IsSecondOrderMemorySol hT.le 1
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      u_cont)
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖u_cont.toReduced (gridTime hT.le (hN_pos k) n) -
          embedOpProd hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖))
      atTop (nhds 0) :=
  tendsto_dirichletFullDiscrReduced_c0 hd hω hT th hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hdisj hκ_seq
    hκ_tend o_seq N hN_pos hN_tendsto b_d u₀_d v₀_d u_cont.toReduced
    ((isReducedMemorySol_toReduced_iff hT.le one_pos
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      u_cont).mpr hu_cont)
    hu₀ hv₀ hb

/-- Convergence of the fully discrete Dirichlet displacement sequence
$\mathcal{K}_{\kappa_k} \vec{\mathbf{u}}_{\kappa_k}^{n, N_k}$ to a second-order continuum
Dirichlet solution ($\rho = 1$) (Corollary 7.5). -/
theorem tendsto_dirichletFullDiscrSeq_c0_of_secondOrder
    (u_cont : C2Space T (SpatialLp d Ω))
    (hu_cont : IsSecondOrderMemorySol hT.le 1
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      u_cont)
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖u_cont (gridTime hT.le (hN_pos k) n) -
          embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖))
      atTop (nhds 0) := by
  have h := tendsto_dirichletFullDiscrSeq_c0 hd hω hT th hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hdisj
    hκ_seq hκ_tend o_seq N hN_pos hN_tendsto b_d u₀_d v₀_d u_cont.toReduced
    ((isReducedMemorySol_toReduced_iff hT.le one_pos
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      u_cont).mpr hu_cont)
    hu₀ hv₀ hb
  simpa only [C2Space.toReduced_apply] using h

/-- Quantitative $\mathcal{O}(1 / N_k + \kappa_k)$ convergence rate of the fully discrete
first-order reduced Dirichlet scheme toward the continuum reduced Dirichlet solution ($\rho = 1$)
when the continuum forcing is time-Lipschitz and the discrete input data converge at rate
$\mathcal{O}(\kappa_k)$ (Corollary 7.5). -/
theorem isBigO_dirichletFullDiscrReduced_c0
    (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (hU_cont : IsReducedMemorySol hT.le 1
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      U_cont)
    {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    (hu₀_O : (fun k ↦ ‖u₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun k ↦ ‖v₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖)
      =O[atTop] κ_seq) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le (hN_pos k) n) -
          embedOpProd hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) := by
  choose U_d hU_d using fun k ↦
    (existsUnique_dirichletSemiDiscreteReducedSol hT one_pos th hω.toIsMonotoneKernel hΩ_meas
      hΩI_meas hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k) (u₀_d k) (v₀_d k)).exists
  have hu₀_tend : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      ((hu₀_O.trans_tendsto hκ_tend).congr fun k ↦ norm_sub_rev _ _)
  have hv₀_tend : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      ((hv₀_O.trans_tendsto hκ_tend).congr fun k ↦ norm_sub_rev _ _)
  have hb_tend : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      ((hb_O.trans_tendsto hκ_tend).congr fun k ↦ norm_sub_rev _ _)
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖u₀_d k‖ + ‖v₀_d k‖ + ‖b_d k‖) :=
    bddAbove_range_semiDiscreteInput hΩ_bdd hκ_seq o_seq u₀_d v₀_d b_d hΩ_meas
      hu₀_tend hv₀_tend hb_tend
  have hκ_le : κ_seq =O[atTop] (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
    Asymptotics.isBigO_of_le atTop fun k ↦ by
      rw [Real.norm_of_nonneg (hκ_seq k).le,
        Real.norm_of_nonneg (add_nonneg (by positivity) (hκ_seq k).le)]
      exact le_add_of_nonneg_left (by positivity)
  have hsemi_O : (fun k ↦ ‖U_cont.toContinuousMap -
        (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (U_d k)).toContinuousMap‖)
      =O[atTop] (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
    (isBigO_dirichletSemiDiscreteReducedSol_c0 hd hω hT one_pos th hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd
      hdisj hκ_seq o_seq b_cont u₀_cont v₀_cont b_d u₀_d v₀_d U_cont hU_cont U_d hU_d
      hu₀_O hv₀_O hb_O).trans hκ_le
  have hb_O' : (fun k ↦ ‖embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k) - b_cont‖)
      =O[atTop] κ_seq :=
    (show (fun k ↦ ‖embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k) - b_cont‖) =
        (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖) from
      funext fun k ↦ norm_sub_rev _ _) ▸ hb_O
  have hfull_O : (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U_d k (gridTime hT.le (hN_pos k) n) - dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd
          (hκ_seq k) (o_seq k) (b_d k) (hN_pos k) (u₀_d k) (v₀_d k) n‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
    isBigO_dirichletSemiDiscrete_sub_fullDiscr hT th hω.toIsMonotoneKernel hΩ_meas hΩI_meas hΩ_bdd
      hΩI_bdd hκ_seq o_seq N hN_pos hN_tendsto u₀_d v₀_d b_d hbdd hb_lip
      (Eventually.of_forall fun k ↦ (hκ_seq k).le) hb_O' U_d hU_d
  refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le atTop fun k ↦ ?_)
    (hsemi_O.add hfull_O)
  rw [Real.norm_of_nonneg (sup_dirichletFullDiscrReduced_nonneg hT th ω hΩ_meas hΩ_bdd hΩI_bdd
      (hκ_seq k) (o_seq k) (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (Finset.le_sup' (f := fun n ↦
      ‖U_d k (gridTime hT.le (hN_pos k) n) - dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd
        (hκ_seq k) (o_seq k) (b_d k) (hN_pos k) (u₀_d k) (v₀_d k) n‖)
      (Finset.mem_range.mpr (Nat.zero_lt_succ (N k))) |>.trans' (norm_nonneg _)))]
  exact sup_dirichletFullDiscrReduced_sub_embed_le hT th ω hΩ_meas hΩ_bdd hΩI_bdd (hκ_seq k)
    (o_seq k) (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont (U_d k)

/-- Quantitative $\mathcal{O}(1 / N_k + \kappa_k)$ convergence rate of the fully discrete
Dirichlet displacement sequence $\mathcal{K}_{\kappa_k} \vec{\mathbf{u}}_{\kappa_k}^{n, N_k}$
toward the first component of the continuum reduced Dirichlet solution ($\rho = 1$)
(Corollary 7.5). -/
theorem isBigO_dirichletFullDiscrSeq_c0
    (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (hU_cont : IsReducedMemorySol hT.le 1
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      U_cont)
    {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    (hu₀_O : (fun k ↦ ‖u₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun k ↦ ‖v₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖)
      =O[atTop] κ_seq) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖(U_cont (gridTime hT.le (hN_pos k) n)).1 -
          embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) := by
  refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le atTop fun k ↦ ?_)
    (isBigO_dirichletFullDiscrReduced_c0 hd hω hT th hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hdisj hκ_seq
      hκ_tend o_seq N hN_pos hN_tendsto b_d u₀_d v₀_d U_cont hU_cont hb_lip hu₀_O hv₀_O hb_O)
  rw [Real.norm_of_nonneg (sup_dirichletFullDiscrSeq_nonneg hT th ω hΩ_meas hΩ_bdd hΩI_bdd
      (hκ_seq k) (o_seq k) (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont),
    Real.norm_of_nonneg (sup_dirichletFullDiscrReduced_nonneg hT th ω hΩ_meas hΩ_bdd hΩI_bdd
      (hκ_seq k) (o_seq k) (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont)]
  exact sup_dirichletFullDiscrSeq_le_sup_reduced hT th ω hΩ_meas hΩ_bdd hΩI_bdd (hκ_seq k)
    (o_seq k) (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont

/-- Quantitative $\mathcal{O}(1 / N_k + \kappa_k)$ convergence rate of the fully discrete
first-order reduced Dirichlet scheme toward the reduced lift `u_cont.toReduced` of a second-order
continuum Dirichlet solution ($\rho = 1$) (Corollary 7.5). -/
theorem isBigO_dirichletFullDiscrReduced_c0_of_secondOrder
    (u_cont : C2Space T (SpatialLp d Ω))
    (hu_cont : IsSecondOrderMemorySol hT.le 1
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      u_cont)
    {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    (hu₀_O : (fun k ↦ ‖u₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun k ↦ ‖v₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖)
      =O[atTop] κ_seq) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖u_cont.toReduced (gridTime hT.le (hN_pos k) n) -
          embedOpProd hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
  isBigO_dirichletFullDiscrReduced_c0 hd hω hT th hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hdisj hκ_seq
    hκ_tend o_seq N hN_pos hN_tendsto b_d u₀_d v₀_d u_cont.toReduced
    ((isReducedMemorySol_toReduced_iff hT.le one_pos
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      u_cont).mpr hu_cont)
    hb_lip hu₀_O hv₀_O hb_O

/-- Quantitative $\mathcal{O}(1 / N_k + \kappa_k)$ convergence rate of the fully discrete
Dirichlet displacement sequence $\mathcal{K}_{\kappa_k} \vec{\mathbf{u}}_{\kappa_k}^{n, N_k}$
toward a second-order continuum Dirichlet solution ($\rho = 1$) (Corollary 7.5). -/
theorem isBigO_dirichletFullDiscrSeq_c0_of_secondOrder
    (u_cont : C2Space T (SpatialLp d Ω))
    (hu_cont : IsSecondOrderMemorySol hT.le 1
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      u_cont)
    {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    (hu₀_O : (fun k ↦ ‖u₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun k ↦ ‖v₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖)
      =O[atTop] κ_seq) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖u_cont (gridTime hT.le (hN_pos k) n) -
          embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (dirichletFullDiscrSeq hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) := by
  have h := isBigO_dirichletFullDiscrSeq_c0 hd hω hT th hΩ_meas hΩI_meas hΩ_bdd hΩI_bdd hdisj
    hκ_seq hκ_tend o_seq N hN_pos hN_tendsto b_d u₀_d v₀_d u_cont.toReduced
    ((isReducedMemorySol_toReduced_iff hT.le one_pos
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_meas hΩI_meas) b_cont u₀_cont v₀_cont
      u_cont).mpr hu_cont)
    hb_lip hu₀_O hv₀_O hb_O
  simpa only [C2Space.toReduced_apply] using h

end SpaceTimeDirichlet

section Corollary75Open

/-- Open-domain wrapper for `tendsto_dirichletFullDiscrReduced_c0` when $\Omega$ and $\Omega_I$
are open, bounded, and disjoint (Corollary 7.5). -/
theorem tendsto_dirichletFullDiscrReduced_c0_of_isOpen {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) {T : ℝ} (hT : 0 < T) (th : StretchThresholds)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩI_open : IsOpen Ω_I)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I)
    (hdisj : Disjoint Ω Ω_I) {κ_seq : ℕ → ℝ} (hκ_seq : ∀ k, 0 < κ_seq k)
    (hκ_tend : Tendsto κ_seq atTop (nhds 0)) (o_seq : ℕ → EuclideanSpace ℝ (Fin d))
    (N : ℕ → ℕ) (hN_pos : ∀ k, 1 ≤ N k) (hN_tendsto : Tendsto N atTop atTop)
    {b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)} {u₀_cont v₀_cont : SpatialLp d Ω}
    (b_d : ∀ k, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
    (u₀_d v₀_d : ∀ k, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
    (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (hU_cont : IsReducedMemorySol hT.le 1
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_open.measurableSet
        hΩI_open.measurableSet) b_cont u₀_cont v₀_cont U_cont)
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_open.measurableSet hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_open.measurableSet hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_open.measurableSet hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le (hN_pos k) n) -
          embedOpProd hΩ_open.measurableSet hΩ_bdd (hκ_seq k) (o_seq k)
            (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖))
      atTop (nhds 0) :=
  tendsto_dirichletFullDiscrReduced_c0 hd hω hT th hΩ_open.measurableSet hΩI_open.measurableSet
    hΩ_bdd hΩI_bdd hdisj hκ_seq hκ_tend o_seq N hN_pos hN_tendsto b_d u₀_d v₀_d U_cont hU_cont
    hu₀ hv₀ hb

/-- Open-domain wrapper for `isBigO_dirichletFullDiscrReduced_c0` when $\Omega$ and $\Omega_I$
are open, bounded, and disjoint (Corollary 7.5). -/
theorem isBigO_dirichletFullDiscrReduced_c0_of_isOpen {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsConvergentKernel d δ ω) {T : ℝ} (hT : 0 < T) (th : StretchThresholds)
    {Ω Ω_I : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩI_open : IsOpen Ω_I)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩI_bdd : Bornology.IsBounded Ω_I)
    (hdisj : Disjoint Ω Ω_I) {κ_seq : ℕ → ℝ} (hκ_seq : ∀ k, 0 < κ_seq k)
    (hκ_tend : Tendsto κ_seq atTop (nhds 0)) (o_seq : ℕ → EuclideanSpace ℝ (Fin d))
    (N : ℕ → ℕ) (hN_pos : ∀ k, 1 ≤ N k) (hN_tendsto : Tendsto N atTop atTop)
    {b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)} {u₀_cont v₀_cont : SpatialLp d Ω}
    (b_d : ∀ k, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
    (u₀_d v₀_d : ∀ k, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
    (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (hU_cont : IsReducedMemorySol hT.le 1
      (dirichletContSumOp th hω.toIsAdmissibleKernel hT hΩ_open.measurableSet
        hΩI_open.measurableSet) b_cont u₀_cont v₀_cont U_cont)
    {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    (hu₀_O : (fun k ↦ ‖u₀_cont -
      embedOp hΩ_open.measurableSet hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k)‖) =O[atTop] κ_seq)
    (hv₀_O : (fun k ↦ ‖v₀_cont -
      embedOp hΩ_open.measurableSet hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k)‖) =O[atTop] κ_seq)
    (hb_O : (fun k ↦ ‖b_cont -
      embedOpC0 hΩ_open.measurableSet hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖) =O[atTop] κ_seq) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le (hN_pos k) n) -
          embedOpProd hΩ_open.measurableSet hΩ_bdd (hκ_seq k) (o_seq k)
            (dirichletFullDiscrReduced hT.le th ω hΩ_bdd hΩI_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
  isBigO_dirichletFullDiscrReduced_c0 hd hω hT th hΩ_open.measurableSet hΩI_open.measurableSet
    hΩ_bdd hΩI_bdd hdisj hκ_seq hκ_tend o_seq N hN_pos hN_tendsto b_d u₀_d v₀_d U_cont hU_cont
    hb_lip hu₀_O hv₀_O hb_O

end Corollary75Open

end Corollary75

end Papers.arxiv_2610_13355
