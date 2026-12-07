module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13631.WassersteinStrongDuality

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Federated Distributionally Robust Formulation and ADMM Updates

Formalizes the client subproblem equivalence (Proposition 1), closed-form server update
(Proposition 2), and Non-Private Fed DRO ADMM algorithm (Algorithm 1) from Section 3 of
`arXiv:2610.13631v1` (*"Private and Distributionally Robust
Federated Multiclass Classification"*):

1. **Client subproblem equivalence (Proposition 1)**: exact reformulation of the client augmented
   Lagrangian subproblem via epigraph slack variables
   (`localAugmentedLagrangian_eq_sInf_subproblem`, `clientUpdate_eq_sInf_subproblem`), global
   minimizer characterization (`isClientSubproblemMinimizer_iff`), and existence of global
   minimizers (`exists_clientSubproblemPairMinimizer`).
2. **Closed-form server update (Proposition 2)**: `serverUpdate`, global optimality equivalence
   (`serverUpdate_min_iff`), uniqueness (`serverUpdate_unique_min`), and weighted dual-variable
   conservation (`sum_alpha_smul_dualUpdate_eq_zero`).
3. **Non-Private Fed DRO algorithm (Algorithm 1)**: `NonPrivateFedDROState`, `nonPrivateFedDROStep`,
   `nonPrivateFedDROTrace`, dual sum invariance (`nonPrivateFedDROTrace_dual_sum_eq_zero`),
   client-update optimality along trajectories (`nonPrivateFedDROTrace_clientUpdate_isMin`), and
   non-vacuity verification (`federatedFormulation_nonvacuity_witness`).

## Main declarations

- `Papers.arxiv_2610_13631.localAugmentedLagrangian_eq_sInf_subproblem`,
  `Papers.arxiv_2610_13631.clientUpdate_eq_sInf_subproblem`,
  `Papers.arxiv_2610_13631.isClientSubproblemMinimizer_iff`,
  `Papers.arxiv_2610_13631.exists_clientSubproblemPairMinimizer`.
- `Papers.arxiv_2610_13631.serverUpdate`,
  `Papers.arxiv_2610_13631.serverUpdate_min_iff`,
  `Papers.arxiv_2610_13631.serverUpdate_unique_min`,
  `Papers.arxiv_2610_13631.sum_alpha_smul_dualUpdate_eq_zero`.
- `Papers.arxiv_2610_13631.NonPrivateFedDROState`,
  `Papers.arxiv_2610_13631.nonPrivateFedDROStep`,
  `Papers.arxiv_2610_13631.nonPrivateFedDROTrace`,
  `Papers.arxiv_2610_13631.nonPrivateFedDROTrace_dual_sum_eq_zero`,
  `Papers.arxiv_2610_13631.nonPrivateFedDROTrace_clientUpdate_isMin`,
  `Papers.arxiv_2610_13631.federatedFormulation_nonvacuity_witness`.

## Source correspondence

- `main.tex`, Section 3 (lines 250–314):
  - Proposition 1: `localAugmentedLagrangian_eq_sInf_subproblem`,
    `clientUpdate_eq_sInf_subproblem`, `isClientSubproblemMinimizer_iff`,
    `exists_clientSubproblemPairMinimizer`.
  - Proposition 2: `serverUpdate`, `serverUpdate_min_iff`,
    `serverUpdate_unique_min`, `sum_alpha_smul_dualUpdate_eq_zero`.
  - Algorithm 1: `NonPrivateFedDROState`, `nonPrivateFedDROStep`,
    `nonPrivateFedDROTrace`, `nonPrivateFedDROTrace_dual_sum_eq_zero`,
    `nonPrivateFedDROTrace_clientUpdate_isMin`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2610_13631

/-! ### 1. Client subproblem equivalence (Proposition 1) -/

section ClientSubproblemEquivalence

/-- Fixed-`M_g` equivalence between `localAugmentedLagrangian` and the epigraph infimum of
`clientSubproblemObjective` over `IsClientSubproblemFeasible`. -/
theorem localAugmentedLagrangian_eq_sInf_subproblem {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {r_g κ : ℝ} (hr : 0 ≤ r_g) (hκ : 0 < κ) (ρ : ℝ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M_g M μ_g : Matrix (Fin K) (Fin P) ℝ) :
    localAugmentedLagrangian e r_g κ ρ (uniformProbMeasure samples) M_g M μ_g =
      sInf {v : ℝ | ∃ (lam_g : ℝ) (s : Fin N_g → ℝ),
        IsClientSubproblemFeasible e κ samples M_g lam_g s ∧
        clientSubproblemObjective r_g ρ M μ_g M_g lam_g s = v} := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  let c : ℝ := (ρ / 2) * ‖M_g - M + μ_g‖ ^ 2
  let dualSet := (fun lam : ℝ ↦ lam * r_g +
    (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam) ''
    {lam : ℝ | dualNormPenalty e M_g ≤ lam}
  let epiSet : Set ℝ := {v : ℝ | ∃ (lam_g : ℝ) (s : Fin N_g → ℝ),
    IsClientSubproblemFeasible e κ samples M_g lam_g s ∧
    clientSubproblemObjective r_g ρ M μ_g M_g lam_g s = v}
  obtain ⟨lam_star, hlam_ge, hleast⟩ :=
    exists_dualMin_wassersteinDRO e hr hκ hy M_g
  have hdual_ne : dualSet.Nonempty := ⟨_, lam_star, hlam_ge, rfl⟩
  have hdual_bdd : BddBelow dualSet := ⟨_, hleast.2⟩
  have hepi_ne : epiSet.Nonempty :=
    ⟨_, lam_star, fun n ↦ localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star,
      (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g lam_star _).mpr
        ⟨fun _ ↦ le_rfl, hlam_ge⟩, rfl⟩
  have hepi_bdd : BddBelow epiSet := by
    obtain ⟨m, hm⟩ := hdual_bdd
    refine ⟨m + c, ?_⟩
    rintro _ ⟨lam', s', hfeas, rfl⟩
    obtain ⟨hs', hlam'⟩ :=
      (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g lam' s').mp hfeas
    have hsum : (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
        localRobustLoss e κ M_g (samples n).1 (samples n).2 lam' ≤
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, s' n :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hs' n) (inv_nonneg.mpr hNpos.le)
    have hm' := hm ⟨lam', hlam', rfl⟩
    rw [clientSubproblemObjective_def]
    dsimp only [c] at hm' ⊢
    linarith
  have hepi_eq : sInf epiSet = sInf dualSet + c := by
    refine le_antisymm ?_ ?_
    · have hle_sub : sInf epiSet - c ≤ sInf dualSet := by
        refine le_csInf hdual_ne ?_
        rintro _ ⟨lam, hlam, rfl⟩
        have hmem : (lam * r_g + (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam) + c ∈ epiSet :=
          ⟨lam, fun n ↦ localRobustLoss e κ M_g (samples n).1 (samples n).2 lam,
            (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g lam _).mpr
              ⟨fun _ ↦ le_rfl, hlam⟩,
            by rw [clientSubproblemObjective_def]⟩
        linarith [csInf_le hepi_bdd hmem]
      linarith
    · refine le_csInf hepi_ne ?_
      rintro _ ⟨lam', s', hfeas, rfl⟩
      obtain ⟨hs', hlam'⟩ :=
        (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g lam' s').mp hfeas
      have hsum : (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
          localRobustLoss e κ M_g (samples n).1 (samples n).2 lam' ≤
          (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, s' n :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hs' n) (inv_nonneg.mpr hNpos.le)
      have hle1 : sInf dualSet ≤ lam' * r_g + (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
          localRobustLoss e κ M_g (samples n).1 (samples n).2 lam' :=
        csInf_le hdual_bdd ⟨lam', hlam', rfl⟩
      rw [clientSubproblemObjective_def]
      dsimp only [c]
      linarith
  rw [localAugmentedLagrangian_def,
    sSup_crammerSingerLoss_wassersteinAmbiguitySet_eq_inf e hr hκ hy M_g]
  exact hepi_eq.symm

/-- **Proposition 1 (Client update subproblem equivalence)**: the infimum over `M_g` of the
local augmented Lagrangian equals the infimum of `clientSubproblemObjective` over all
feasible triples `(M_g, lam_g, s)` satisfying `IsClientSubproblemFeasible`. -/
theorem clientUpdate_eq_sInf_subproblem {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {r_g κ ρ : ℝ} (hr : 0 ≤ r_g) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M μ_g : Matrix (Fin K) (Fin P) ℝ) :
    (⨅ M_g : Matrix (Fin K) (Fin P) ℝ,
        localAugmentedLagrangian e r_g κ ρ (uniformProbMeasure samples) M_g M μ_g) =
      sInf {v : ℝ | ∃ (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) (s : Fin N_g → ℝ),
        IsClientSubproblemFeasible e κ samples M_g lam_g s ∧
        clientSubproblemObjective r_g ρ M μ_g M_g lam_g s = v} := by
  have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  let F : Matrix (Fin K) (Fin P) ℝ → Set ℝ := fun M_g ↦
    {v : ℝ | ∃ (lam_g : ℝ) (s : Fin N_g → ℝ),
      IsClientSubproblemFeasible e κ samples M_g lam_g s ∧
      clientSubproblemObjective r_g ρ M μ_g M_g lam_g s = v}
  have hF_ne : ∀ M_g, (F M_g).Nonempty := fun M_g ↦
    ⟨_, dualNormPenalty e M_g,
      fun n ↦ localRobustLoss e κ M_g (samples n).1 (samples n).2 (dualNormPenalty e M_g),
      (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g _ _).mpr
        ⟨fun _ ↦ le_rfl, le_rfl⟩, rfl⟩
  have hF_nonneg : ∀ M_g v, v ∈ F M_g → 0 ≤ v := by
    rintro M_g _ ⟨lam_g, s, hfeas, rfl⟩
    obtain ⟨_, hlam'⟩ :=
      (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g lam_g s).mp hfeas
    have hlam0 : 0 ≤ lam_g := (dualNormPenalty_nonneg e M_g).trans hlam'
    have hs0 : ∀ n, 0 ≤ s n := fun n ↦
      (crammerSingerLoss_nonneg M_g (e (samples n).1) (hy n)).trans (hfeas.1 n)
    have hsum0 : 0 ≤ ∑ n : Fin N_g, s n := Finset.sum_nonneg fun n _ ↦ hs0 n
    rw [clientSubproblemObjective_def]
    positivity
  have hS_eq : {v : ℝ | ∃ (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) (s : Fin N_g → ℝ),
      IsClientSubproblemFeasible e κ samples M_g lam_g s ∧
      clientSubproblemObjective r_g ρ M μ_g M_g lam_g s = v} = ⋃ M_g, F M_g := by
    ext v
    simp [F]
  rw [hS_eq]
  simp_rw [localAugmentedLagrangian_eq_sInf_subproblem e hr hκ ρ hy _ M μ_g]
  change sInf (Set.range fun M_g ↦ sInf (F M_g)) = sInf (⋃ M_g, F M_g)
  have hbdd_union : BddBelow (⋃ M_g, F M_g) := ⟨0, by
    rintro v hv
    obtain ⟨M_g, hvM⟩ := Set.mem_iUnion.mp hv
    exact hF_nonneg M_g v hvM⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · obtain ⟨v, hv⟩ := hF_ne 0
      exact ⟨v, Set.mem_iUnion.mpr ⟨0, hv⟩⟩
    · rintro v hv
      obtain ⟨M_g, hvM⟩ := Set.mem_iUnion.mp hv
      have hbddM : BddBelow (F M_g) := ⟨0, fun u hu ↦ hF_nonneg M_g u hu⟩
      have hbddR : BddBelow (Set.range fun M_g' ↦ sInf (F M_g')) := ⟨0, by
        rintro _ ⟨M_g', rfl⟩
        exact le_csInf (hF_ne M_g') fun u hu ↦ hF_nonneg M_g' u hu⟩
      exact (csInf_le hbddR ⟨M_g, rfl⟩).trans (csInf_le hbddM hvM)
  · refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨M_g, rfl⟩
    exact le_csInf (hF_ne M_g) fun v hv ↦ csInf_le hbdd_union (Set.mem_iUnion.mpr ⟨M_g, hv⟩)

/-- Exact characterization of global minimizers `(M_g_star, lam_g_star, s_star)` of
`clientSubproblemObjective` over `IsClientSubproblemFeasible`: the slack variables satisfy
`s_star n = localRobustLoss e κ M_g_star x_n y_n lam_g_star` for every `n`, and
`(M_g_star, lam_g_star)` minimizes `clientReformulatedObjective` subject to
`dualNormPenalty e M_g ≤ lam_g`. -/
theorem isClientSubproblemMinimizer_iff {K P N_g : ℕ} [NeZero K] [NeZero N_g] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ ρ : ℝ) {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M μ_g M_g_star : Matrix (Fin K) (Fin P) ℝ) (lam_g_star : ℝ) (s_star : Fin N_g → ℝ) :
    (IsClientSubproblemFeasible e κ samples M_g_star lam_g_star s_star ∧
      ∀ M_g lam_g s, IsClientSubproblemFeasible e κ samples M_g lam_g s →
        clientSubproblemObjective r_g ρ M μ_g M_g_star lam_g_star s_star ≤
          clientSubproblemObjective r_g ρ M μ_g M_g lam_g s) ↔
    ((∀ n : Fin N_g,
        s_star n = localRobustLoss e κ M_g_star (samples n).1 (samples n).2 lam_g_star) ∧
      dualNormPenalty e M_g_star ≤ lam_g_star ∧
      ∀ M_g lam_g, dualNormPenalty e M_g ≤ lam_g →
        clientReformulatedObjective e r_g κ ρ samples M μ_g M_g_star lam_g_star ≤
          clientReformulatedObjective e r_g κ ρ samples M μ_g M_g lam_g) := by
  have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hs_ge, hlam_ge⟩ :=
      (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g_star lam_g_star s_star).mp hfeas
    let s_opt : Fin N_g → ℝ :=
      fun n ↦ localRobustLoss e κ M_g_star (samples n).1 (samples n).2 lam_g_star
    have hfeas_opt : IsClientSubproblemFeasible e κ samples M_g_star lam_g_star s_opt :=
      (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g_star lam_g_star s_opt).mpr
        ⟨fun _ ↦ le_rfl, hlam_ge⟩
    have hle_opt := hmin M_g_star lam_g_star s_opt hfeas_opt
    have hsum_le : ∑ n : Fin N_g, s_star n ≤ ∑ n : Fin N_g, s_opt n := by
      rw [clientSubproblemObjective_def, clientSubproblemObjective_def] at hle_opt
      have hmul : (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, s_star n ≤
          (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, s_opt n := by linarith
      exact le_of_mul_le_mul_left hmul (inv_pos.mpr hNpos)
    have hs_eq : ∀ n : Fin N_g, s_star n = s_opt n := by
      have hsum_eq : ∑ n : Fin N_g, s_opt n = ∑ n : Fin N_g, s_star n :=
        le_antisymm (Finset.sum_le_sum fun n _ ↦ hs_ge n) hsum_le
      intro n
      exact ((Finset.sum_eq_sum_iff_of_le (fun m _ ↦ hs_ge m)).mp
        hsum_eq n (Finset.mem_univ n)).symm
    refine ⟨hs_eq, hlam_ge, fun M_g lam_g hlam ↦ ?_⟩
    let s_g : Fin N_g → ℝ := fun n ↦ localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g
    have hfeas_g : IsClientSubproblemFeasible e κ samples M_g lam_g s_g :=
      (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g lam_g s_g).mpr
        ⟨fun _ ↦ le_rfl, hlam⟩
    have hle_g := hmin M_g lam_g s_g hfeas_g
    simpa only [clientReformulatedObjective_def, clientSubproblemObjective_def,
      hs_eq, s_opt, s_g] using hle_g
  · rintro ⟨hs_eq, hlam_ge, hmin⟩
    have hfeas : IsClientSubproblemFeasible e κ samples M_g_star lam_g_star s_star :=
      (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g_star lam_g_star s_star).mpr
        ⟨fun n ↦ (hs_eq n).ge, hlam_ge⟩
    refine ⟨hfeas, fun M_g lam_g s hfeas_g ↦ ?_⟩
    obtain ⟨hs_g, hlam_g⟩ :=
      (isClientSubproblemFeasible_iff_localRobustLoss e κ hy M_g lam_g s).mp hfeas_g
    have hle_ref := hmin M_g lam_g hlam_g
    have hsum_le : (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
        localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g ≤
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, s n :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hs_g n) (inv_nonneg.mpr hNpos.le)
    have hobj_eq : clientSubproblemObjective r_g ρ M μ_g M_g_star lam_g_star s_star =
        clientReformulatedObjective e r_g κ ρ samples M μ_g M_g_star lam_g_star := by
      simp only [clientSubproblemObjective_def, clientReformulatedObjective_def, hs_eq]
    rw [hobj_eq]
    rw [clientReformulatedObjective_def, clientReformulatedObjective_def] at hle_ref
    rw [clientReformulatedObjective_def, clientSubproblemObjective_def]
    linarith

private lemma continuous_dualNormPenalty_equiv {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) :
    Continuous (fun v : EuclideanSpace ℝ (Fin K × Fin P) ↦
      dualNormPenalty e (matrixFrobeniusEquiv (K := K) (P := P) v)) := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have heq : (fun v : EuclideanSpace ℝ (Fin K × Fin P) ↦
      dualNormPenalty e (matrixFrobeniusEquiv (K := K) (P := P) v)) =
      fun v : EuclideanSpace ℝ (Fin K × Fin P) ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin K × Fin K ↦
          ‖Optimization.coordDotFunctional e
            (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2)
              (matrixFrobeniusEquiv (K := K) (P := P) v))‖ := by
    ext v
    refine le_antisymm ?_ ?_
    · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun p : Fin K × Fin K ↦
          ‖Optimization.coordDotFunctional e
            (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2)
              (matrixFrobeniusEquiv (K := K) (P := P) v))‖)
      have hle_p : dualNormPenalty e (matrixFrobeniusEquiv (K := K) (P := P) v) ≤
          ‖Optimization.coordDotFunctional e
            (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2)
              (matrixFrobeniusEquiv (K := K) (P := P) v))‖ :=
        (dualNormPenalty_le_iff e (matrixFrobeniusEquiv (K := K) (P := P) v)).mpr
          fun i j ↦ (Finset.le_sup' (fun q : Fin K × Fin K ↦
            ‖Optimization.coordDotFunctional e
              (Matrix.vecMul (oneHotLabel q.1 - oneHotLabel q.2)
                (matrixFrobeniusEquiv (K := K) (P := P) v))‖)
            (Finset.mem_univ (i, j))).trans_eq hp
      exact hle_p.trans_eq hp.symm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦
        (dualNormPenalty_le_iff e (matrixFrobeniusEquiv (K := K) (P := P) v)).mp le_rfl p.1 p.2
  rw [heq]
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦ Continuous.norm ?_
  let L : EuclideanSpace ℝ (Fin K × Fin P) →ₗ[ℝ] StrongDual ℝ E :=
    { toFun := fun v ↦ Optimization.coordDotFunctional e
        (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2)
          (matrixFrobeniusEquiv (K := K) (P := P) v))
      map_add' := fun A B ↦ by
        ext x
        simp [Matrix.vecMul_add, add_dotProduct]
      map_smul' := fun c A ↦ by
        ext x
        simp [Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul] }
  exact L.continuous_of_finiteDimensional

private lemma continuous_crammerSingerLoss_equiv {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (x_n : E) (y : EuclideanSpace ℝ (Fin K)) :
    Continuous (fun v : EuclideanSpace ℝ (Fin K × Fin P) ↦
      crammerSingerLoss (matrixFrobeniusEquiv (K := K) (P := P) v) (e x_n) y) := by
  have h1 : @Continuous
      (Matrix (Fin K) (Fin P) ℝ × (Fin P → ℝ) × EuclideanSpace ℝ (Fin K)) ℝ
      (@instTopologicalSpaceProd _ _ Pi.topologicalSpace _) _
      (fun p ↦ crammerSingerLoss p.1 p.2.1 p.2.2) :=
    continuous_crammerSingerLoss
  have hmat : @Continuous (EuclideanSpace ℝ (Fin K × Fin P)) (Matrix (Fin K) (Fin P) ℝ)
      _ Pi.topologicalSpace (fun v ↦ matrixFrobeniusEquiv (K := K) (P := P) v) :=
    @continuous_pi _ _ _ _ (fun _ ↦ Pi.topologicalSpace) _ fun i ↦
      continuous_pi fun j ↦
        PiLp.continuous_apply 2 (fun _ : Fin K × Fin P ↦ ℝ) (i, j)
  have hpair : Continuous (fun _ : EuclideanSpace ℝ (Fin K × Fin P) ↦ (e x_n, y)) :=
    continuous_const.prodMk continuous_const
  have h2 : @Continuous (EuclideanSpace ℝ (Fin K × Fin P))
      (Matrix (Fin K) (Fin P) ℝ × (Fin P → ℝ) × EuclideanSpace ℝ (Fin K))
      _ (@instTopologicalSpaceProd _ _ Pi.topologicalSpace _)
      (fun v ↦ (matrixFrobeniusEquiv (K := K) (P := P) v, e x_n, y)) :=
    hmat.prodMk hpair
  have heq : (fun v : EuclideanSpace ℝ (Fin K × Fin P) ↦
      crammerSingerLoss (matrixFrobeniusEquiv (K := K) (P := P) v) (e x_n) y) =
      (fun p : Matrix (Fin K) (Fin P) ℝ × (Fin P → ℝ) × EuclideanSpace ℝ (Fin K) ↦
        crammerSingerLoss p.1 p.2.1 p.2.2) ∘
      (fun v : EuclideanSpace ℝ (Fin K × Fin P) ↦
        (matrixFrobeniusEquiv (K := K) (P := P) v, e x_n, y)) := rfl
  rw [heq]
  exact @Continuous.comp _ _ _ _ (@instTopologicalSpaceProd _ _ Pi.topologicalSpace _) _
    _ _ h1 h2

private lemma continuous_localRobustLoss_equiv {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (x_n : E) (y_n : EuclideanSpace ℝ (Fin K)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin K × Fin P) × ℝ ↦
      localRobustLoss e κ (matrixFrobeniusEquiv (K := K) (P := P) p.1) x_n y_n p.2) := by
  change Continuous (fun p : EuclideanSpace ℝ (Fin K × Fin P) × ℝ ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
      crammerSingerLoss (matrixFrobeniusEquiv (K := K) (P := P) p.1) (e x_n) (oneHotLabel k) -
        if oneHotLabel k = y_n then 0 else κ * p.2)
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦ Continuous.sub
    ((continuous_crammerSingerLoss_equiv e x_n (oneHotLabel k)).comp continuous_fst) ?_
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul continuous_snd

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Existence of a global minimizer `(M_g_star, lam_g_star)` of `clientReformulatedObjective`
on `{p | dualNormPenalty e p.1 ≤ p.2}` whenever `0 ≤ r_g`, `0 < κ`, `0 < ρ`, and sample labels
are one-hot. -/
theorem exists_clientSubproblemPairMinimizer {K P N_g : ℕ} [NeZero K] [NeZero N_g] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    {r_g κ ρ : ℝ} (hr : 0 ≤ r_g) (hκ : 0 < κ) (hρ : 0 < ρ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M μ_g : Matrix (Fin K) (Fin P) ℝ) :
    ∃ (M_g_star : Matrix (Fin K) (Fin P) ℝ) (lam_g_star : ℝ),
      dualNormPenalty e M_g_star ≤ lam_g_star ∧
      ∀ M_g lam_g, dualNormPenalty e M_g ≤ lam_g →
        clientReformulatedObjective e r_g κ ρ samples M μ_g M_g_star lam_g_star ≤
          clientReformulatedObjective e r_g κ ρ samples M μ_g M_g lam_g := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  let eqv := matrixFrobeniusEquiv (K := K) (P := P)
  let f : EuclideanSpace ℝ (Fin K × Fin P) × ℝ → ℝ :=
    fun p ↦ clientReformulatedObjective e r_g κ ρ samples M μ_g (eqv p.1) p.2
  let lamBound : EuclideanSpace ℝ (Fin K × Fin P) → ℝ := fun v ↦
    max (dualNormPenalty e (eqv v))
      (Finset.univ.sup' Finset.univ_nonempty fun n : Fin N_g ↦
        Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
          (crammerSingerLoss (eqv v) (e (samples n).1) (oneHotLabel k) -
            crammerSingerLoss (eqv v) (e (samples n).1) (samples n).2) / κ)
  have hcont_lamBound : Continuous lamBound := by
    refine Continuous.max (continuous_dualNormPenalty_equiv e)
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun n _ ↦
        Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦ ?_)
    exact ((continuous_crammerSingerLoss_equiv e (samples n).1 (oneHotLabel k)).sub
      (continuous_crammerSingerLoss_equiv e (samples n).1 (samples n).2)).div_const κ
  let v_target : EuclideanSpace ℝ (Fin K × Fin P) := eqv.symm (M - μ_g)
  have hnorm_eq : ∀ v : EuclideanSpace ℝ (Fin K × Fin P),
      ‖eqv v - M + μ_g‖ = ‖v - v_target‖ := fun v ↦ by
    have hrew : eqv v - M + μ_g = eqv (v - v_target) := by
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
      abel
    rw [hrew, eqv.norm_map]
  have hcont_f : Continuous f := by
    have hf_rew : f = fun p : EuclideanSpace ℝ (Fin K × Fin P) × ℝ ↦
        p.2 * r_g + (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
          localRobustLoss e κ (eqv p.1) (samples n).1 (samples n).2 p.2 +
        (ρ / 2) * ‖p.1 - v_target‖ ^ 2 := by
      ext ⟨v, lam⟩
      simp only [f, clientReformulatedObjective_def, hnorm_eq v]
    rw [hf_rew]
    refine Continuous.add (Continuous.add (continuous_snd.mul continuous_const)
      (continuous_const.mul (continuous_sum_finset Finset.univ _ fun n _ ↦
        continuous_localRobustLoss_equiv e κ (samples n).1 (samples n).2)))
      (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
  have hlamBound_ge : ∀ v, dualNormPenalty e (eqv v) ≤ lamBound v := fun v ↦ le_max_left _ _
  have hf_min_lam : ∀ v lam_g, dualNormPenalty e (eqv v) ≤ lam_g →
      f (v, min lam_g (lamBound v)) ≤ f (v, lam_g) := by
    intro v lam_g hlam
    rcases le_or_gt lam_g (lamBound v) with hle | hgt
    · rw [min_eq_left hle]
    · rw [min_eq_right hgt.le]
      have hL_eq : ∀ n : Fin N_g,
          localRobustLoss e κ (eqv v) (samples n).1 (samples n).2 (lamBound v) =
            crammerSingerLoss (eqv v) (e (samples n).1) (samples n).2 := fun n ↦ by
        refine le_antisymm ?_
          (crammerSingerLoss_le_localRobustLoss e κ (eqv v) (samples n).1 (hy n) (lamBound v))
        rw [localRobustLoss_eq_sup']
        refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
        split_ifs with hk
        · rw [sub_zero, hk]
        · have hle1 : (crammerSingerLoss (eqv v) (e (samples n).1) (oneHotLabel k) -
              crammerSingerLoss (eqv v) (e (samples n).1) (samples n).2) / κ ≤ lamBound v :=
            (Finset.le_sup' (fun c : Fin K ↦
              (crammerSingerLoss (eqv v) (e (samples n).1) (oneHotLabel c) -
                crammerSingerLoss (eqv v) (e (samples n).1) (samples n).2) / κ)
              (Finset.mem_univ k)).trans
              ((Finset.le_sup' (fun m : Fin N_g ↦
                Finset.univ.sup' Finset.univ_nonempty fun c : Fin K ↦
                  (crammerSingerLoss (eqv v) (e (samples m).1) (oneHotLabel c) -
                    crammerSingerLoss (eqv v) (e (samples m).1) (samples m).2) / κ)
                (Finset.mem_univ n)).trans (le_max_right _ _))
          have hmul := (div_le_iff₀ hκ).mp hle1
          linarith
      dsimp only [f]
      rw [clientReformulatedObjective_def, clientReformulatedObjective_def]
      have h1 : lamBound v * r_g ≤ lam_g * r_g := mul_le_mul_of_nonneg_right hgt.le hr
      have h2 : (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
          localRobustLoss e κ (eqv v) (samples n).1 (samples n).2 (lamBound v) ≤
          (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
            localRobustLoss e κ (eqv v) (samples n).1 (samples n).2 lam_g := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (inv_nonneg.mpr hNpos.le)
        rw [hL_eq n]
        exact crammerSingerLoss_le_localRobustLoss e κ (eqv v) (samples n).1 (hy n) lam_g
      linarith
  let v₀ : ℝ := f (0, lamBound 0)
  have hf_lower : ∀ v lam_g, dualNormPenalty e (eqv v) ≤ lam_g →
      (ρ / 2) * ‖v - v_target‖ ^ 2 ≤ f (v, lam_g) := by
    intro v lam_g hlam
    have hlam0 : 0 ≤ lam_g := (dualNormPenalty_nonneg e (eqv v)).trans hlam
    have hL0 : ∀ n : Fin N_g,
        0 ≤ localRobustLoss e κ (eqv v) (samples n).1 (samples n).2 lam_g := fun n ↦
      (crammerSingerLoss_nonneg (eqv v) (e (samples n).1) (hy n)).trans
        (crammerSingerLoss_le_localRobustLoss e κ (eqv v) (samples n).1 (hy n) lam_g)
    dsimp only [f]
    rw [clientReformulatedObjective_def]
    rw [hnorm_eq v]
    have h1 : 0 ≤ lam_g * r_g := mul_nonneg hlam0 hr
    have h2 : 0 ≤ (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
        localRobustLoss e κ (eqv v) (samples n).1 (samples n).2 lam_g :=
      mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun n _ ↦ hL0 n)
    linarith
  have hv₀_ge : (ρ / 2) * ‖(0 : EuclideanSpace ℝ (Fin K × Fin P)) - v_target‖ ^ 2 ≤ v₀ :=
    hf_lower 0 (lamBound 0) (hlamBound_ge 0)
  have hv₀_nonneg : 0 ≤ v₀ := (mul_nonneg (by positivity) (sq_nonneg _)).trans hv₀_ge
  let R : ℝ := Real.sqrt (2 * v₀ / ρ) + 1
  have hR_pos : 0 < R := by positivity
  let K_set : Set (EuclideanSpace ℝ (Fin K × Fin P) × ℝ) :=
    {p | dualNormPenalty e (eqv p.1) ≤ p.2 ∧ p.2 ≤ lamBound p.1 ∧ ‖p.1 - v_target‖ ≤ R}
  have h0_mem : (0, lamBound 0) ∈ K_set := by
    refine ⟨hlamBound_ge 0, le_rfl, ?_⟩
    have hsq : ‖(0 : EuclideanSpace ℝ (Fin K × Fin P)) - v_target‖ ^ 2 ≤ 2 * v₀ / ρ := by
      rw [le_div_iff₀ hρ]
      linarith
    have hrt : ‖(0 : EuclideanSpace ℝ (Fin K × Fin P)) - v_target‖ ≤ Real.sqrt (2 * v₀ / ρ) :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  have hK_closed : IsClosed K_set := by
    have h1 : IsClosed {p : EuclideanSpace ℝ (Fin K × Fin P) × ℝ |
        dualNormPenalty e (eqv p.1) ≤ p.2} :=
      isClosed_le ((continuous_dualNormPenalty_equiv e).comp continuous_fst) continuous_snd
    have h2 : IsClosed {p : EuclideanSpace ℝ (Fin K × Fin P) × ℝ | p.2 ≤ lamBound p.1} :=
      isClosed_le continuous_snd (hcont_lamBound.comp continuous_fst)
    have h3 : IsClosed {p : EuclideanSpace ℝ (Fin K × Fin P) × ℝ | ‖p.1 - v_target‖ ≤ R} :=
      isClosed_le (continuous_fst.sub continuous_const).norm continuous_const
    exact h1.inter (h2.inter h3)
  have hK_compact : IsCompact K_set := by
    let B_mat : Set (EuclideanSpace ℝ (Fin K × Fin P)) := Metric.closedBall v_target R
    have hB_compact : IsCompact B_mat := isCompact_closedBall v_target R
    obtain ⟨L_max, hL_max⟩ := hB_compact.bddAbove_image hcont_lamBound.continuousOn
    have hsub : K_set ⊆ B_mat ×ˢ Set.Icc (0 : ℝ) L_max := by
      rintro ⟨v, lam_g⟩ ⟨h1, h2, h3⟩
      have hv_mem : v ∈ B_mat := by
        rwa [Metric.mem_closedBall, dist_eq_norm]
      refine ⟨hv_mem, (dualNormPenalty_nonneg e (eqv v)).trans h1,
        h2.trans (hL_max ⟨v, hv_mem, rfl⟩)⟩
    exact (hB_compact.prod isCompact_Icc).of_isClosed_subset hK_closed hsub
  obtain ⟨⟨v_star, lam_g_star⟩, hstar_mem, hstar_min⟩ :=
    hK_compact.exists_isMinOn ⟨(0, lamBound 0), h0_mem⟩ hcont_f.continuousOn
  refine ⟨eqv v_star, lam_g_star, hstar_mem.1, fun M_g lam_g hlam ↦ ?_⟩
  let v := eqv.symm M_g
  have hv_eq : eqv v = M_g := eqv.apply_symm_apply M_g
  rw [← hv_eq] at hlam ⊢
  let lam' := min lam_g (lamBound v)
  have hlam'_ge : dualNormPenalty e (eqv v) ≤ lam' := le_min hlam (hlamBound_ge v)
  have hf_le1 : f (v, lam') ≤ f (v, lam_g) := hf_min_lam v lam_g hlam
  by_cases hnorm : ‖v - v_target‖ ≤ R
  · have hmem' : (v, lam') ∈ K_set := ⟨hlam'_ge, min_le_right _ _, hnorm⟩
    exact (isMinOn_iff.mp hstar_min (v, lam') hmem').trans hf_le1
  · push Not at hnorm
    have hstar_le_v0 : f (v_star, lam_g_star) ≤ v₀ :=
      isMinOn_iff.mp hstar_min (0, lamBound 0) h0_mem
    have hR_gt : Real.sqrt (2 * v₀ / ρ) < ‖v - v_target‖ := by linarith
    have hsq_gt : 2 * v₀ / ρ < ‖v - v_target‖ ^ 2 := by
      have hnonneg : 0 ≤ 2 * v₀ / ρ := by positivity
      calc
        2 * v₀ / ρ = Real.sqrt (2 * v₀ / ρ) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ < ‖v - v_target‖ ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * v₀ / ρ)]) hR_gt
    have hv0_lt : v₀ < (ρ / 2) * ‖v - v_target‖ ^ 2 := by
      rw [div_lt_iff₀ hρ] at hsq_gt
      linarith
    exact (hstar_le_v0.trans_lt (hv0_lt.trans_le (hf_lower v lam' hlam'_ge))).le.trans hf_le1

end ClientSubproblemEquivalence

/-! ### 5. Closed-form server update (Proposition 2) -/

section ServerUpdate

/-- Closed-form global server model update `M^* = ∑ g, α g • (M_g g + μ_g g)`. -/
@[expose]
noncomputable def serverUpdate {K P G : ℕ} (α : Fin G → ℝ)
    (M_g μ_g : Fin G → Matrix (Fin K) (Fin P) ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  ∑ g : Fin G, α g • (M_g g + μ_g g)

/-- Definitional unfolding of `serverUpdate`. -/
theorem serverUpdate_def {K P G : ℕ} (α : Fin G → ℝ)
    (M_g μ_g : Fin G → Matrix (Fin K) (Fin P) ℝ) :
    serverUpdate α M_g μ_g = ∑ g : Fin G, α g • (M_g g + μ_g g) :=
  rfl

/-- Weighted dual-variable conservation after the server update:
`∑ g, α g • (μ_g g + M_g g - serverUpdate α M_g μ_g) = 0`. -/
theorem sum_alpha_smul_dualUpdate_eq_zero {K P G : ℕ} {α : Fin G → ℝ}
    (hα : ∑ g : Fin G, α g = 1) (M_g μ_g : Fin G → Matrix (Fin K) (Fin P) ℝ) :
    ∑ g : Fin G, α g • (μ_g g + M_g g - serverUpdate α M_g μ_g) = 0 := by
  have hrew : ∀ g : Fin G, α g • (μ_g g + M_g g - serverUpdate α M_g μ_g) =
      α g • (M_g g + μ_g g) - α g • serverUpdate α M_g μ_g := fun g ↦ by
    rw [add_comm (μ_g g) (M_g g), smul_sub]
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_smul, hα, one_smul, ← serverUpdate_def,
    sub_self]

/-- Exact quadratic expansion of `globalAugmentedLagrangian` around `serverUpdate α M_g μ_g`. -/
theorem globalAugmentedLagrangian_eq_add_norm_sq {K P G : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {α : Fin G → ℝ} (hα : ∑ g : Fin G, α g = 1)
    (r : Fin G → ℝ) (κ ρ : ℝ)
    (P₀ : Fin G → Measure (E × EuclideanSpace ℝ (Fin K)))
    (M_g : Fin G → Matrix (Fin K) (Fin P) ℝ) (M : Matrix (Fin K) (Fin P) ℝ)
    (μ_g : Fin G → Matrix (Fin K) (Fin P) ℝ) :
    globalAugmentedLagrangian e α r κ ρ P₀ M_g M μ_g =
      globalAugmentedLagrangian e α r κ ρ P₀ M_g (serverUpdate α M_g μ_g) μ_g +
        (ρ / 2) * ‖M - serverUpdate α M_g μ_g‖ ^ 2 := by
  let M_star := serverUpdate α M_g μ_g
  let Δ : Matrix (Fin K) (Fin P) ℝ := M_star - M
  have hnorm_exp : ∀ g : Fin G,
      ‖M_g g - M + μ_g g‖ ^ 2 =
        ‖M_g g - M_star + μ_g g‖ ^ 2 +
          2 * ⟪M_g g - M_star + μ_g g, Δ⟫ + ‖Δ‖ ^ 2 := fun g ↦ by
    have hsplit : M_g g - M + μ_g g = (M_g g - M_star + μ_g g) + Δ := by
      dsimp [Δ]
      abel
    rw [hsplit, norm_add_sq_real]
  simp only [globalAugmentedLagrangian_def, localAugmentedLagrangian_def, hnorm_exp]
  have hterm : ∀ g : Fin G,
      α g * (sSup ((fun Q ↦ ∫ ξ, crammerSingerLoss (M_g g) (e ξ.1) ξ.2 ∂Q) ''
          wassersteinAmbiguitySet (r g) κ (P₀ g)) +
        (ρ / 2) * (‖M_g g - M_star + μ_g g‖ ^ 2 +
          2 * ⟪M_g g - M_star + μ_g g, Δ⟫ + ‖Δ‖ ^ 2)) =
      α g * (sSup ((fun Q ↦ ∫ ξ, crammerSingerLoss (M_g g) (e ξ.1) ξ.2 ∂Q) ''
          wassersteinAmbiguitySet (r g) κ (P₀ g)) +
        (ρ / 2) * ‖M_g g - M_star + μ_g g‖ ^ 2) +
      ρ * ⟪α g • (μ_g g + M_g g - M_star), Δ⟫ +
      α g * ((ρ / 2) * ‖Δ‖ ^ 2) := fun g ↦ by
    have hrew : M_g g - M_star + μ_g g = μ_g g + M_g g - M_star := by abel
    rw [hrew, Matrix.frobenius_inner_smul_left, conj_trivial]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hcross : ∑ g : Fin G, ρ * ⟪α g • (μ_g g + M_g g - M_star), Δ⟫ = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, sum_alpha_smul_dualUpdate_eq_zero hα, inner_zero_left,
      mul_zero]
  have hquad : ∑ g : Fin G, α g * ((ρ / 2) * ‖Δ‖ ^ 2) =
      (ρ / 2) * ‖M - M_star‖ ^ 2 := by
    rw [← Finset.sum_mul, hα, one_mul]
    have hrev : ‖Δ‖ = ‖M - M_star‖ := norm_sub_rev M_star M
    rw [hrev]
  rw [hcross, add_zero, hquad]

/-- **Proposition 2 (Server update optimality equivalence)**: for `0 < ρ` and `∑ g, α g = 1`,
`M_star` globally minimizes `M ↦ globalAugmentedLagrangian e α r κ ρ P₀ M_g M μ_g` if and
only if `M_star = serverUpdate α M_g μ_g`. -/
theorem serverUpdate_min_iff {K P G : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {α : Fin G → ℝ} (hα1 : ∑ g : Fin G, α g = 1)
    (r : Fin G → ℝ) (κ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (P₀ : Fin G → Measure (E × EuclideanSpace ℝ (Fin K)))
    (M_g : Fin G → Matrix (Fin K) (Fin P) ℝ) (μ_g : Fin G → Matrix (Fin K) (Fin P) ℝ)
    (M_star : Matrix (Fin K) (Fin P) ℝ) :
    (∀ M : Matrix (Fin K) (Fin P) ℝ,
      globalAugmentedLagrangian e α r κ ρ P₀ M_g M_star μ_g ≤
        globalAugmentedLagrangian e α r κ ρ P₀ M_g M μ_g) ↔
    M_star = serverUpdate α M_g μ_g := by
  constructor
  · intro hmin
    have hle := hmin (serverUpdate α M_g μ_g)
    rw [globalAugmentedLagrangian_eq_add_norm_sq e hα1 r κ ρ P₀ M_g M_star μ_g] at hle
    have hnonpos : (ρ / 2) * ‖M_star - serverUpdate α M_g μ_g‖ ^ 2 ≤ 0 := by linarith
    have hnonneg : 0 ≤ (ρ / 2) * ‖M_star - serverUpdate α M_g μ_g‖ ^ 2 := by positivity
    have hzero : (ρ / 2) * ‖M_star - serverUpdate α M_g μ_g‖ ^ 2 = 0 := le_antisymm hnonpos hnonneg
    have hsq : ‖M_star - serverUpdate α M_g μ_g‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by linarith)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl M
    rw [globalAugmentedLagrangian_eq_add_norm_sq e hα1 r κ ρ P₀ M_g M μ_g]
    have hnonneg : 0 ≤ (ρ / 2) * ‖M - serverUpdate α M_g μ_g‖ ^ 2 := by positivity
    linarith

/-- **Proposition 2 (Uniqueness of the server update minimizer)**: `serverUpdate α M_g μ_g` is the
unique global minimizer of `M ↦ globalAugmentedLagrangian e α r κ ρ P₀ M_g M μ_g`. -/
theorem serverUpdate_unique_min {K P G : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {α : Fin G → ℝ} (hα1 : ∑ g : Fin G, α g = 1)
    (r : Fin G → ℝ) (κ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (P₀ : Fin G → Measure (E × EuclideanSpace ℝ (Fin K)))
    (M_g : Fin G → Matrix (Fin K) (Fin P) ℝ) (μ_g : Fin G → Matrix (Fin K) (Fin P) ℝ) :
    IsLeast
      (Set.range fun M : Matrix (Fin K) (Fin P) ℝ ↦
        globalAugmentedLagrangian e α r κ ρ P₀ M_g M μ_g)
      (globalAugmentedLagrangian e α r κ ρ P₀ M_g (serverUpdate α M_g μ_g) μ_g) ∧
    ∀ M : Matrix (Fin K) (Fin P) ℝ,
      globalAugmentedLagrangian e α r κ ρ P₀ M_g M μ_g ≤
        globalAugmentedLagrangian e α r κ ρ P₀ M_g (serverUpdate α M_g μ_g) μ_g →
      M = serverUpdate α M_g μ_g := by
  refine ⟨⟨⟨serverUpdate α M_g μ_g, rfl⟩, ?_⟩, fun M hle ↦ ?_⟩
  · rintro _ ⟨M, rfl⟩
    exact (serverUpdate_min_iff e hα1 r κ hρ P₀ M_g μ_g (serverUpdate α M_g μ_g)).mpr rfl M
  · rw [globalAugmentedLagrangian_eq_add_norm_sq e hα1 r κ ρ P₀ M_g M μ_g] at hle
    have hnonpos : (ρ / 2) * ‖M - serverUpdate α M_g μ_g‖ ^ 2 ≤ 0 := by linarith
    have hnonneg : 0 ≤ (ρ / 2) * ‖M - serverUpdate α M_g μ_g‖ ^ 2 := by positivity
    have hzero : (ρ / 2) * ‖M - serverUpdate α M_g μ_g‖ ^ 2 = 0 := le_antisymm hnonpos hnonneg
    have hsq : ‖M - serverUpdate α M_g μ_g‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by linarith)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

end ServerUpdate

/-! ### 6. Non-Private Fed DRO algorithm (Algorithm 1) -/

section NonPrivateFedDRO

/-- State of the Non-Private Fed DRO ADMM iteration at round `t`, storing the global model `M`,
client local models `Mg`, client DRO dual multipliers `lamG`, and scaled dual variables `μg`.
-/
@[ext]
structure NonPrivateFedDROState (K P G : ℕ) where
  /-- Global model `M^(t)`. -/
  M : Matrix (Fin K) (Fin P) ℝ
  /-- Client local models `M_g^(t)` for `g : Fin G`. -/
  Mg : Fin G → Matrix (Fin K) (Fin P) ℝ
  /-- Client local DRO multipliers `λ_g^(t)` for `g : Fin G`. -/
  lamG : Fin G → ℝ
  /-- Scaled ADMM consensus dual variables `μ_g^(t)` for `g : Fin G`. -/
  μg : Fin G → Matrix (Fin K) (Fin P) ℝ

/-- Canonical minimizer selection `(M_g^*, λ_g^*)` for client `g`'s subproblem `𝒥_g(M, μ_g)` when
the problem parameters satisfy `0 ≤ r_g`, `0 < κ`, `0 < ρ`, and one-hot sample labels. -/
@[expose]
noncomputable def clientSubproblemChoice {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ ρ : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M μ_g : Matrix (Fin K) (Fin P) ℝ) : Matrix (Fin K) (Fin P) ℝ × ℝ := by
  classical
  exact if h : 0 ≤ r_g ∧ 0 < κ ∧ 0 < ρ ∧ ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K then
    let hex := exists_clientSubproblemPairMinimizer e h.1 h.2.1 h.2.2.1 h.2.2.2 M μ_g
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  else
    (0, 0)

private lemma clientSubproblemChoice_spec {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    {r_g κ ρ : ℝ} (hr : 0 ≤ r_g) (hκ : 0 < κ) (hρ : 0 < ρ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M μ_g : Matrix (Fin K) (Fin P) ℝ) :
    dualNormPenalty e (clientSubproblemChoice e r_g κ ρ samples M μ_g).1 ≤
        (clientSubproblemChoice e r_g κ ρ samples M μ_g).2 ∧
      ∀ M_g lam_g, dualNormPenalty e M_g ≤ lam_g →
        clientReformulatedObjective e r_g κ ρ samples M μ_g
            (clientSubproblemChoice e r_g κ ρ samples M μ_g).1
            (clientSubproblemChoice e r_g κ ρ samples M μ_g).2 ≤
          clientReformulatedObjective e r_g κ ρ samples M μ_g M_g lam_g := by
  classical
  unfold clientSubproblemChoice
  split_ifs with h
  · exact Classical.choose_spec (Classical.choose_spec
      (exists_clientSubproblemPairMinimizer e h.1 h.2.1 h.2.2.1 h.2.2.2 M μ_g))
  · exact absurd ⟨hr, hκ, hρ, hy⟩ h

/-- Single ADMM round of Algorithm 1 (Non-Private Fed DRO):
1. Each client `g` solves its local subproblem `𝒥_g(M^(t-1), μ_g^(t-1))` for `(M_g^(t), λ_g^(t))`.
2. The server aggregates `M^(t) = ∑ g, α g • (M_g^(t) + μ_g^(t-1))`.
3. Each client `g` updates `μ_g^(t) = μ_g^(t-1) + M_g^(t) - M^(t)`. -/
@[expose]
noncomputable def nonPrivateFedDROStep {K P G : ℕ} [NeZero K]
    {N_g : Fin G → ℕ} [∀ g, NeZero (N_g g)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (α r : Fin G → ℝ) (κ ρ : ℝ)
    (samples : ∀ g : Fin G, Fin (N_g g) → E × EuclideanSpace ℝ (Fin K))
    (st : NonPrivateFedDROState K P G) : NonPrivateFedDROState K P G :=
  let sol := fun g : Fin G ↦ clientSubproblemChoice e (r g) κ ρ (samples g) st.M (st.μg g)
  let M_g_new : Fin G → Matrix (Fin K) (Fin P) ℝ := fun g ↦ (sol g).1
  let lam_g_new : Fin G → ℝ := fun g ↦ (sol g).2
  let M_new : Matrix (Fin K) (Fin P) ℝ := serverUpdate α M_g_new st.μg
  let μ_g_new : Fin G → Matrix (Fin K) (Fin P) ℝ := fun g ↦ st.μg g + M_g_new g - M_new
  { M := M_new
    Mg := M_g_new
    lamG := lam_g_new
    μg := μ_g_new }

/-- Trajectory `t ↦ NonPrivateFedDROState K P G` generated by iterating `nonPrivateFedDROStep`
from an initial state `init`. -/
@[expose]
noncomputable def nonPrivateFedDROTrace {K P G : ℕ} [NeZero K]
    {N_g : Fin G → ℕ} [∀ g, NeZero (N_g g)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (α r : Fin G → ℝ) (κ ρ : ℝ)
    (samples : ∀ g : Fin G, Fin (N_g g) → E × EuclideanSpace ℝ (Fin K))
    (init : NonPrivateFedDROState K P G) : ℕ → NonPrivateFedDROState K P G
  | 0 => init
  | t + 1 => nonPrivateFedDROStep e α r κ ρ samples (nonPrivateFedDROTrace e α r κ ρ samples init t)

@[simp]
theorem nonPrivateFedDROTrace_zero {K P G : ℕ} [NeZero K]
    {N_g : Fin G → ℕ} [∀ g, NeZero (N_g g)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (α r : Fin G → ℝ) (κ ρ : ℝ)
    (samples : ∀ g : Fin G, Fin (N_g g) → E × EuclideanSpace ℝ (Fin K))
    (init : NonPrivateFedDROState K P G) :
    nonPrivateFedDROTrace e α r κ ρ samples init 0 = init :=
  rfl

@[simp]
theorem nonPrivateFedDROTrace_succ {K P G : ℕ} [NeZero K]
    {N_g : Fin G → ℕ} [∀ g, NeZero (N_g g)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (α r : Fin G → ℝ) (κ ρ : ℝ)
    (samples : ∀ g : Fin G, Fin (N_g g) → E × EuclideanSpace ℝ (Fin K))
    (init : NonPrivateFedDROState K P G) (t : ℕ) :
    nonPrivateFedDROTrace e α r κ ρ samples init (t + 1) =
      nonPrivateFedDROStep e α r κ ρ samples
        (nonPrivateFedDROTrace e α r κ ρ samples init t) :=
  rfl

/-- Dual-variable conservation along Algorithm 1: whenever `∑ g, α g = 1`, for every round
`t ≥ 1`, the weighted sum of scaled dual variables vanishes (`∑ g, α g • μ_g^(t) = 0`). -/
theorem nonPrivateFedDROTrace_dual_sum_eq_zero {K P G : ℕ} [NeZero K]
    {N_g : Fin G → ℕ} [∀ g, NeZero (N_g g)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {α : Fin G → ℝ} (hα : ∑ g : Fin G, α g = 1)
    (r : Fin G → ℝ) (κ ρ : ℝ)
    (samples : ∀ g : Fin G, Fin (N_g g) → E × EuclideanSpace ℝ (Fin K))
    (init : NonPrivateFedDROState K P G) {t : ℕ} (ht : 1 ≤ t) :
    ∑ g : Fin G, α g • (nonPrivateFedDROTrace e α r κ ρ samples init t).μg g = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [nonPrivateFedDROTrace_succ]
  exact sum_alpha_smul_dualUpdate_eq_zero hα _ _

/-- Server-update identity along Algorithm 1: at every round `t + 1`, the global model `M^(t+1)`
equals `serverUpdate α M_g^(t+1) μ_g^(t)`. -/
theorem nonPrivateFedDROTrace_serverUpdate {K P G : ℕ} [NeZero K]
    {N_g : Fin G → ℕ} [∀ g, NeZero (N_g g)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (α r : Fin G → ℝ) (κ ρ : ℝ)
    (samples : ∀ g : Fin G, Fin (N_g g) → E × EuclideanSpace ℝ (Fin K))
    (init : NonPrivateFedDROState K P G) (t : ℕ) :
    (nonPrivateFedDROTrace e α r κ ρ samples init (t + 1)).M =
      serverUpdate α
        (nonPrivateFedDROTrace e α r κ ρ samples init (t + 1)).Mg
        (nonPrivateFedDROTrace e α r κ ρ samples init t).μg :=
  rfl

/-- Client-update optimality along Algorithm 1: at every round `t + 1`, each client's iterate
`(M_g^(t+1), λ_g^(t+1))` together with `s_n = localRobustLoss ...` is an exact minimizer of
`clientSubproblemObjective` subject to `IsClientSubproblemFeasible`. -/
theorem nonPrivateFedDROTrace_clientUpdate_isMin {K P G : ℕ} [NeZero K]
    {N_g : Fin G → ℕ} [∀ g, NeZero (N_g g)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (α : Fin G → ℝ) {r : Fin G → ℝ} (hr : ∀ g, 0 ≤ r g)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    {samples : ∀ g : Fin G, Fin (N_g g) → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ g : Fin G, ∀ n : Fin (N_g g), (samples g n).2 ∈ oneHotLabelSet K)
    (init : NonPrivateFedDROState K P G) (t : ℕ) (g : Fin G) :
    let prev := nonPrivateFedDROTrace e α r κ ρ samples init t
    let curr := nonPrivateFedDROTrace e α r κ ρ samples init (t + 1)
    let s_star : Fin (N_g g) → ℝ := fun n ↦
      localRobustLoss e κ (curr.Mg g) (samples g n).1 (samples g n).2 (curr.lamG g)
    IsClientSubproblemFeasible e κ (samples g) (curr.Mg g) (curr.lamG g) s_star ∧
      ∀ M_g lam_g s, IsClientSubproblemFeasible e κ (samples g) M_g lam_g s →
        clientSubproblemObjective (r g) ρ prev.M (prev.μg g) (curr.Mg g) (curr.lamG g) s_star ≤
          clientSubproblemObjective (r g) ρ prev.M (prev.μg g) M_g lam_g s := by
  intro prev curr s_star
  rw [isClientSubproblemMinimizer_iff e (r g) κ ρ (hy g) prev.M (prev.μg g)
    (curr.Mg g) (curr.lamG g) s_star]
  refine ⟨fun _ ↦ rfl, ?_⟩
  exact clientSubproblemChoice_spec e (hr g) hκ hρ (hy g) prev.M (prev.μg g)

/-- Non-vacuity witness for `mixtureWassersteinAmbiguitySet`, `IsClientSubproblemFeasible`,
`serverUpdate`, and `nonPrivateFedDROTrace` on a two-client, two-class, two-feature instance. -/
theorem federatedFormulation_nonvacuity_witness :
    let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let r : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let κ : ℝ := 1
    let ρ : ℝ := 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let samples : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      ![![(x₀, oneHotLabel 0), (x₁, oneHotLabel 1)],
        ![(x₁, oneHotLabel 1), (x₀, oneHotLabel 0)]]
    let P₀ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      fun g ↦ uniformProbMeasure (samples g)
    let init : NonPrivateFedDROState 2 2 2 :=
      { M := 0
        Mg := fun _ ↦ 0
        lamG := fun _ ↦ 0
        μg := ![Matrix.of ![![1, 0], ![0, 1]], Matrix.of ![![1, 0], ![0, 1]]] }
    (∑ g : Fin 2, ENNReal.ofReal (α g) • P₀ g) ∈ mixtureWassersteinAmbiguitySet r κ P₀ ∧
      IsClientSubproblemFeasible e κ (samples 0) 0 0 (fun _ ↦ 1) ∧
      ∑ g : Fin 2, α g • (nonPrivateFedDROTrace e α r κ ρ samples init 1).μg g = 0 := by
  intro e α r κ ρ x₀ x₁ samples P₀ init
  have hα0 : ∀ g : Fin 2, 0 ≤ α g := fun g ↦ by fin_cases g <;> norm_num [α]
  have hα1 : ∑ g : Fin 2, α g = 1 := by rw [Fin.sum_univ_two]; norm_num [α]
  have hr : ∀ g : Fin 2, 0 ≤ r g := fun g ↦ by fin_cases g <;> norm_num [r]
  have hy : ∀ g n : Fin 2, (samples g n).2 ∈ oneHotLabelSet 2 := fun g n ↦ by
    fin_cases g <;> fin_cases n <;> exact oneHotLabel_mem_oneHotLabelSet _
  refine ⟨⟨α, P₀, hα0, hα1, fun g ↦ ?_, rfl⟩, ?_, ?_⟩
  · exact uniformProbMeasure_mem_wassersteinAmbiguitySet (hr g) zero_le_one (hy g)
  · refine ⟨fun n ↦ ?_, fun n y hy_mem _ ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases n
      · change crammerSingerLoss 0 (e x₀) (oneHotLabel 0) ≤ 1
        rw [crammerSingerLoss_oneHotLabel]
        refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
        simp only [Matrix.zero_mulVec, Pi.zero_apply, sub_zero, zero_add]
        split_ifs <;> norm_num
      · change crammerSingerLoss 0 (e x₁) (oneHotLabel 1) ≤ 1
        rw [crammerSingerLoss_oneHotLabel]
        refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
        simp only [Matrix.zero_mulVec, Pi.zero_apply, sub_zero, zero_add]
        split_ifs <;> norm_num
    · obtain ⟨k, rfl⟩ := mem_oneHotLabelSet_iff.mp hy_mem
      rw [crammerSingerLoss_oneHotLabel]
      have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun c : Fin 2 ↦ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e (samples 0 n).1) c -
            ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e (samples 0 n).1) k +
            if c = k then 0 else 1) ≤ 1 := by
        refine Finset.sup'_le Finset.univ_nonempty _ fun c _ ↦ ?_
        simp only [Matrix.zero_mulVec, Pi.zero_apply, sub_zero, zero_add]
        split_ifs <;> norm_num
      dsimp only [κ]
      linarith
    · have h0 : Optimization.coordDotFunctional e
          ((oneHotLabel i - oneHotLabel j).ofLp ᵥ* (0 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
        ext x
        simp [Optimization.coordDotFunctional_apply]
      rw [h0, norm_zero]
  · exact nonPrivateFedDROTrace_dual_sum_eq_zero e hα1 r κ ρ samples init le_rfl

end NonPrivateFedDRO

end Papers.arxiv_2610_13631
