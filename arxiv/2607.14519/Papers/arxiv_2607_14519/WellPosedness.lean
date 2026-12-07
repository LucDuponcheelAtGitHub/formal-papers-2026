module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani,
"State-Dependent Metric Projection Neural Network for Variational Inequalities",
arXiv:2607.14519 (v1), https://arxiv.org/abs/2607.14519.
Original paper copyright (c) 2026 Mohammed Alshahrani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_14519.Operators

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Well-Posedness and Equilibrium Characterization of the SD-SPNN Dynamics

Formalization of Section 3 of Mohammed Alshahrani, *State-Dependent Metric Projection Neural
Network for Variational Inequalities* (`arXiv:2607.14519v1`): continuity and local Lipschitz
regularity of the SD-SPNN vector field, Nagumo-type convex set invariance and local trajectory
existence (both Picard–Lindelöf and Peano), local uniqueness, and equivalence between SD-SPNN
equilibria, zero projection residual, and variational inequality solutions.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.14519v1`):
- Section 3, Lemma 2 (`main.tex:373-415`): `continuousOn_sdspnnField`,
  `continuousOn_sdspnnField_of_locallyLipschitzOn`, `continuousOn_sdspnnRHS`.
- Section 3, Lemma 3 (`main.tex:417-427`): `mem_of_hasDerivWithinAt_hilbertProjection_rhs`,
  `exists_isSDSPNNTrajectoryOn_of_continuousOn`, `exists_isSDSPNNTrajectoryOn`,
  `exists_isSDSPNNTrajectoryOn_of_locallyLipschitzOn`.
- Section 3, Lemma 4 (`main.tex:429-445`): `locallyLipschitzOn_sdspnnField`,
  `locallyLipschitzOn_sdspnnRHS`, `eqOn_of_isSDSPNNTrajectoryOn`.
- Section 3, Proposition 5 and Eq. (6) (`main.tex:453-491`): `IsSDSPNNEquilibrium`,
  `isSDSPNNEquilibrium_iff_isVariationalInequalitySol`,
  `sdspnnResidual_eq_zero_iff_isVariationalInequalitySol_of_isStateMetricOn`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2607_14519

/-! ### Continuity and Local Lipschitz Regularity of the Vector Field -/

section VectorFieldRegularity

variable {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
variable {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}

private noncomputable def toEuclideanCLMLinear (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  map_add' A B := map_add _ A B
  map_smul' c A := map_smul _ c A

/-- Continuity of the preconditioned forward step $x \mapsto x - \alpha M(x) F(x)$ on `S` when `M`
and `F` are continuous on `S`. -/
theorem continuousOn_sdspnnForwardStep
    (α : ℝ) (hM_cont : ContinuousOn M S) (hF_cont : ContinuousOn F S) :
    ContinuousOn (sdspnnForwardStep α M F) S :=
  continuousOn_id.sub ((continuousOn_const (c := α)).smul
    (((toEuclideanCLMLinear n).continuous_of_finiteDimensional.comp_continuousOn hM_cont).clm_apply
      hF_cont))

/-- Under uniform metric boundedness, continuity of `M` on `S` implies continuity of `x ↦ (M x)⁻¹`
on `S`. -/
theorem continuousOn_inv_of_isUniformMetricBounded
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L) (hM_cont : ContinuousOn M S) :
    ContinuousOn (fun x ↦ (M x)⁻¹) S := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hB.pos
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousOn_iff.mp hM_cont x hx (ε / L ^ 2) (div_pos hε hL2_pos)
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  have hMy : ‖M y - M x‖ < ε / L ^ 2 := by simpa [dist_eq_norm] using hδ y hy hdist
  rw [dist_eq_norm]
  calc ‖(M y)⁻¹ - (M x)⁻¹‖ ≤ L ^ 2 * ‖M y - M x‖ := hB.norm_inv_sub_inv_le hM hy hx
    _ < L ^ 2 * (ε / L ^ 2) := mul_lt_mul_of_pos_left hMy hL2_pos
    _ = ε := mul_div_cancel₀ ε hL2_pos.ne'

/-- Continuity of the projected map `sdspnnStep S α M F` on `S` under uniform metric boundedness
and continuity of `M` and `F` on `S`. -/
theorem continuousOn_sdspnnStep
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_cont : ContinuousOn M S) (hF_cont : ContinuousOn F S) (α : ℝ) :
    ContinuousOn (sdspnnStep S α M F) S := by
  have hcomp := (continuousOn_uncurry_sdMetricProj hS_ne hS_closed hS_conv
    (isCompact_setOf_isMetricOperator n L⁻¹ L) (fun _ hQ ↦ posDef_of_isMetricOperator hQ)).comp
    ((continuousOn_inv_of_isUniformMetricBounded hM hB hM_cont).prodMk
      (continuousOn_sdspnnForwardStep α hM_cont hF_cont))
    (fun x hx ↦ ⟨hB.isMetricOperator_inv hM hx, trivial⟩)
  exact hcomp

/-- Continuity of the vector field $\Phi(x) = T(x) - x$ on `S` under uniform metric boundedness
and continuity of `M` and `F` on `S`. -/
theorem continuousOn_sdspnnField
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_cont : ContinuousOn M S) (hF_cont : ContinuousOn F S) (α : ℝ) :
    ContinuousOn (sdspnnField S α M F) S :=
  (continuousOn_sdspnnStep hS_ne hS_closed hS_conv hM hB hM_cont hF_cont α).sub continuousOn_id

/-- Continuity of $\Phi(x)$ on `S` under local Lipschitz continuity of `M` and continuity of `F`.
-/
theorem continuousOn_sdspnnField_of_locallyLipschitzOn
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_lip : LocallyLipschitzOn S M) (hF_cont : ContinuousOn F S) (α : ℝ) :
    ContinuousOn (sdspnnField S α M F) S :=
  continuousOn_sdspnnField hS_ne hS_closed hS_conv hM hB hM_lip.continuousOn hF_cont α

/-- Continuity of the ODE right-hand side $\lambda \Phi(x)$ on `S`. -/
theorem continuousOn_sdspnnRHS
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_cont : ContinuousOn M S) (hF_cont : ContinuousOn F S) (lam α : ℝ) :
    ContinuousOn (sdspnnRHS S lam α M F) S :=
  (continuousOn_const (c := lam)).smul
    (continuousOn_sdspnnField hS_ne hS_closed hS_conv hM hB hM_cont hF_cont α)

private lemma locallyLipschitzOn_prodMk
    {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
    {s : Set X} {f : X → Y} {g : X → Z}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x ↦ (f x, g x)) := by
  intro x hx; obtain ⟨Kf, tf, htf, hLipf⟩ := hf hx; obtain ⟨Kg, tg, htg, hLipg⟩ := hg hx
  exact ⟨max Kf Kg, tf ∩ tg, Filter.inter_mem htf htg,
    (hLipf.mono Set.inter_subset_left).prodMk (hLipg.mono Set.inter_subset_right)⟩

private lemma locallyLipschitzOn_comp
    {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
    {s : Set X} {t : Set Y} {g : Y → Z} {f : X → Y}
    (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzOn s f) (hmaps : MapsTo f s t) :
    LocallyLipschitzOn s (g ∘ f) := by
  intro x hx; obtain ⟨Kg, ug, hug, hLipg⟩ := hg (hmaps hx); obtain ⟨Kf, uf, huf, hLipf⟩ := hf hx
  exact ⟨Kg * Kf, s ∩ uf ∩ f ⁻¹' ug,
    Filter.inter_mem (Filter.inter_mem self_mem_nhdsWithin huf)
      (((hf.continuousOn x hx).tendsto_nhdsWithin hmaps) hug),
    hLipg.comp (hLipf.mono fun _ h ↦ h.1.2) (fun _ h ↦ h.2)⟩

private lemma locallyLipschitzOn_sub_euclidean
    {s : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x ↦ f x - g x) := by
  intro x hx; obtain ⟨Kf, tf, htf, hLipf⟩ := hf hx; obtain ⟨Kg, tg, htg, hLipg⟩ := hg hx
  refine ⟨Kf + Kg, tf ∩ tg, Filter.inter_mem htf htg, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro u hu v hv; rw [dist_eq_norm, dist_eq_norm]
  have h1 : ‖f u - f v‖ ≤ (Kf : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hLipf u hu.1 v hv.1
  have h2 : ‖g u - g v‖ ≤ (Kg : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hLipg u hu.2 v hv.2
  rw [show (f u - g u) - (f v - g v) = (f u - f v) - (g u - g v) by abel]
  calc ‖(f u - f v) - (g u - g v)‖ ≤ ‖f u - f v‖ + ‖g u - g v‖ := norm_sub_le _ _
    _ ≤ (Kf : ℝ) * ‖u - v‖ + (Kg : ℝ) * ‖u - v‖ := add_le_add h1 h2
    _ = ((Kf + Kg : ℝ≥0) : ℝ) * ‖u - v‖ := by push_cast; ring

/-- Local Lipschitz continuity of `sdspnnForwardStep α M F` on `S` when `M` and `F` are locally
Lipschitz on `S`. -/
theorem locallyLipschitzOn_sdspnnForwardStep_of_locallyLipschitzOn
    (hB : IsUniformMetricBounded S M L) (hM_lip : LocallyLipschitzOn S M)
    (hF_lip : LocallyLipschitzOn S F) (α : ℝ) :
    LocallyLipschitzOn S (sdspnnForwardStep α M F) := by
  intro x₀ hx₀
  obtain ⟨K_M, t_M, ht_M, hLip_M⟩ := hM_lip hx₀
  obtain ⟨K_F, t_F, ht_F, hLip_F⟩ := hF_lip hx₀
  let R : ℝ := ‖F x₀‖ + (K_F : ℝ)
  let C : ℝ := 1 + |α| * L * (K_F : ℝ) + |α| * (K_M : ℝ) * R
  have hL_nn : 0 ≤ L := hB.pos.le
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg _) K_F.coe_nonneg
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨Real.toNNReal C, S ∩ t_M ∩ t_F ∩ Metric.closedBall x₀ 1,
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem self_mem_nhdsWithin ht_M) ht_F)
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x₀ zero_lt_one)), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal C hC_nn]
  have hMx_le : ‖M x - M y‖ ≤ (K_M : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hLip_M x hx.1.1.2 y hy.1.1.2
  have hFx_le : ‖F x - F y‖ ≤ (K_F : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hLip_F x hx.1.2 y hy.1.2
  have hFy_le : ‖F y‖ ≤ R := by
    have h1 : ‖F y - F x₀‖ ≤ (K_F : ℝ) * ‖y - x₀‖ := by
      simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hLip_F y hy.1.2 x₀
        (mem_of_mem_nhdsWithin hx₀ ht_F)
    have h2 : ‖F y‖ ≤ ‖F y - F x₀‖ + ‖F x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (F y - F x₀) (F x₀)
    have h3 : (K_F : ℝ) * ‖y - x₀‖ ≤ (K_F : ℝ) * 1 := mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy.2) K_F.coe_nonneg
    linarith
  have hdiff : sdspnnForwardStep α M F x - sdspnnForwardStep α M F y =
      (x - y) - α • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x - F y) +
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x - M y) (F y)) := by
    simp only [sdspnnForwardStep_apply, map_sub, sub_apply, smul_add, smul_sub]; abel
  have hterm1 : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x - F y)‖ ≤
      L * (K_F : ℝ) * ‖x - y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact (mul_le_mul (hB.norm_le x hx.1.1.1) hFx_le (norm_nonneg _) hL_nn).trans_eq (by ring))
  have hterm2 : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x - M y) (F y)‖ ≤
      (K_M : ℝ) * R * ‖x - y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact (mul_le_mul hMx_le hFy_le (norm_nonneg _)
        (mul_nonneg K_M.coe_nonneg (norm_nonneg _))).trans_eq (by ring))
  have h_smul := mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) (abs_nonneg α)
  have h_tri := norm_sub_le (x - y)
    (α • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x - F y) +
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x - M y) (F y)))
  rw [norm_smul, Real.norm_eq_abs] at h_tri
  have h_alg : ‖x - y‖ + |α| * (L * (K_F : ℝ) * ‖x - y‖ + (K_M : ℝ) * R * ‖x - y‖) =
      C * ‖x - y‖ := by dsimp only [C]; ring
  rw [hdiff]; linarith

/-- Local Lipschitz continuity of `sdspnnStep S α M F` on `S` when `M` and `F` are locally
Lipschitz on `S`. -/
theorem locallyLipschitzOn_sdspnnStep
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_lip : LocallyLipschitzOn S M) (hF_lip : LocallyLipschitzOn S F) (α : ℝ) :
    LocallyLipschitzOn S (sdspnnStep S α M F) := by
  have hcomp := locallyLipschitzOn_comp
    (locallyLipschitzOn_uncurry_sdMetricProj hS_ne hS_closed hS_conv
      (isCompact_setOf_isMetricOperator n L⁻¹ L) (fun _ hQ ↦ posDef_of_isMetricOperator hQ))
    (locallyLipschitzOn_prodMk
      (locallyLipschitzOn_inv_of_isUniformMetricBounded hM hB hM_lip)
      (locallyLipschitzOn_sdspnnForwardStep_of_locallyLipschitzOn hB hM_lip hF_lip α))
    (fun x hx ↦ ⟨hB.isMetricOperator_inv hM hx, trivial⟩)
  exact hcomp

/-- Local Lipschitz continuity of the vector field $\Phi(x) = T(x) - x$ on `S`. -/
theorem locallyLipschitzOn_sdspnnField
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_lip : LocallyLipschitzOn S M) (hF_lip : LocallyLipschitzOn S F) (α : ℝ) :
    LocallyLipschitzOn S (sdspnnField S α M F) :=
  locallyLipschitzOn_sub_euclidean
    (locallyLipschitzOn_sdspnnStep hS_ne hS_closed hS_conv hM hB hM_lip hF_lip α)
    (fun _ _ ↦ ⟨1, Set.univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩)

/-- Local Lipschitz continuity of the ODE right-hand side $\lambda \Phi(x)$ on `S`. -/
theorem locallyLipschitzOn_sdspnnRHS
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_lip : LocallyLipschitzOn S M) (hF_lip : LocallyLipschitzOn S F) (lam α : ℝ) :
    LocallyLipschitzOn S (sdspnnRHS S lam α M F) := by
  have hsmul : LocallyLipschitzOn (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun v : EuclideanSpace ℝ (Fin n) ↦ lam • v) := by
    refine fun _ _ ↦ ⟨‖lam‖₊, Set.univ, Filter.univ_mem, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]; intro u _ v _
    rw [dist_eq_norm, ← smul_sub, norm_smul, ← coe_nnNorm, dist_eq_norm]
  exact locallyLipschitzOn_comp hsmul
    (locallyLipschitzOn_sdspnnField hS_ne hS_closed hS_conv hM hB hM_lip hF_lip α)
    (Set.mapsTo_univ _ _)

end VectorFieldRegularity

/-! ### Convex Set Invariance and Local Existence of Trajectories -/

section ExistenceAndInvariance

variable {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
variable {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}

/-- Retracted ODE right-hand side obtained by composing `sdspnnRHS S lam α M F` with the Euclidean
metric projection onto `S`. -/
@[expose] noncomputable def sdspnnRetractedRHS (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (lam α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  sdspnnRHS S lam α M F (GameTheory.hilbertProjection S hS_ne hS_closed.isComplete hS_conv x)

theorem sdspnnRetractedRHS_def (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (lam α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F x =
      sdspnnRHS S lam α M F (GameTheory.hilbertProjection S hS_ne hS_closed.isComplete hS_conv x) :=
  rfl

/-- Global continuity of the retracted ODE right-hand side on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_sdspnnRetractedRHS
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_cont : ContinuousOn M S) (hF_cont : ContinuousOn F S) (lam α : ℝ) :
    Continuous (sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F) :=
  (continuousOn_sdspnnRHS hS_ne hS_closed hS_conv hM hB hM_cont hF_cont lam α).comp_continuous
    (GameTheory.continuous_hilbertProjection S hS_ne hS_closed.isComplete hS_conv)
    (GameTheory.hilbertProjection_mem S hS_ne hS_closed.isComplete hS_conv)

/-- Global local-Lipschitz regularity of the retracted ODE right-hand side on
`EuclideanSpace ℝ (Fin n)`. -/
theorem locallyLipschitz_sdspnnRetractedRHS
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_lip : LocallyLipschitzOn S M) (hF_lip : LocallyLipschitzOn S F) (lam α : ℝ) :
    LocallyLipschitz (sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F) := by
  rw [← locallyLipschitzOn_univ]
  have hπ : LocallyLipschitzOn (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (GameTheory.hilbertProjection S hS_ne hS_closed.isComplete hS_conv) := by
    refine fun _ _ ↦ ⟨1, Set.univ, Filter.univ_mem, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]; intro u _ v _
    exact (GameTheory.lipschitzWith_one_hilbertProjection S hS_ne hS_closed.isComplete
      hS_conv).dist_le_mul u v
  exact locallyLipschitzOn_comp
    (locallyLipschitzOn_sdspnnRHS hS_ne hS_closed hS_conv hM hB hM_lip hF_lip lam α)
    hπ (fun x _ ↦ GameTheory.hilbertProjection_mem S hS_ne hS_closed.isComplete hS_conv x)

private lemma half_dist_hilbertProjection_sq_sub_le
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (u v : EuclideanSpace ℝ (Fin n)) :
    let π := GameTheory.hilbertProjection S hS_ne hS_closed.isComplete hS_conv
    (1 / 2 : ℝ) * ‖v - π v‖ ^ 2 - (1 / 2 : ℝ) * ‖u - π u‖ ^ 2 ≤
      ⟪u - π u, v - u⟫_ℝ + (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
  intro π
  have hmin : ‖v - π v‖ ^ 2 ≤ ‖v - π u‖ ^ 2 := by
    have hinner : 0 ≤ ⟪v - π v, π v - π u⟫_ℝ := by
      have h0 := GameTheory.inner_hilbertProjection_le_zero hS_ne hS_closed.isComplete hS_conv v
        (GameTheory.hilbertProjection_mem S hS_ne hS_closed.isComplete hS_conv u)
      rw [show π u - π v = -(π v - π u) by abel, inner_neg_right] at h0; linarith
    have hnorm := norm_add_sq_real (v - π v) (π v - π u)
    rw [show (v - π v) + (π v - π u) = v - π u by abel] at hnorm
    have hsq : 0 ≤ ‖π v - π u‖ ^ 2 := sq_nonneg _; linarith
  have hexp : ‖v - π u‖ ^ 2 = ‖u - π u‖ ^ 2 + 2 * ⟪u - π u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
    rw [show v - π u = (u - π u) + (v - u) by abel, norm_add_sq_real]
  linarith

/-- Forward invariance of the closed convex constraint set `S` for trajectories of the retracted
SD-SPNN dynamics: any trajectory starting in `S` stays in `S` on `[0, τ]` and hence solves the
unretracted SD-SPNN ODE. -/
theorem mem_of_hasDerivWithinAt_hilbertProjection_rhs
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) {lam α τ : ℝ} (hlam : 0 ≤ lam)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Set.Icc 0 τ)) (hx0 : x 0 ∈ S)
    (hx_deriv : ∀ t ∈ Set.Icc 0 τ,
      HasDerivWithinAt x
        (sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F (x t)) (Set.Icc 0 τ) t) :
    ∀ t ∈ Set.Icc 0 τ, x t ∈ S := by
  let π := GameTheory.hilbertProjection S hS_ne hS_closed.isComplete hS_conv
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖x t - π (x t)‖ ^ 2
  have hφ_cont : ContinuousOn φ (Set.Icc 0 τ) := continuousOn_const.mul
    ((hx_cont.sub ((GameTheory.continuous_hilbertProjection S hS_ne hS_closed.isComplete
      hS_conv).comp_continuousOn hx_cont)).norm.pow 2)
  have hφ0 : φ 0 ≤ 0 := by
    simp [φ, π, GameTheory.hilbertProjection_eq_self hS_ne hS_closed.isComplete hS_conv hx0]
  have hφ_dini : ∀ t ∈ Set.Ico 0 τ, ∀ r : ℝ, (0 : ℝ) < r →
      ∃ᶠ s in 𝓝[>] t, (s - t)⁻¹ * (φ s - φ t) < r := by
    intro t ht r hr
    have hV_nonpos :
        ⟪x t - π (x t),
          sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F (x t)⟫_ℝ ≤ 0 := by
      have hinner := GameTheory.inner_hilbertProjection_le_zero hS_ne hS_closed.isComplete hS_conv
        (x t) (sdspnnStep_mem hS_ne hS_closed hS_conv hM α F
          (GameTheory.hilbertProjection_mem S hS_ne hS_closed.isComplete hS_conv (x t)))
      change ⟪x t - π (x t), lam • (sdspnnStep S α M F (π (x t)) - π (x t))⟫_ℝ ≤ 0
      rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos hlam hinner
    have hderiv_Ioi :
        HasDerivWithinAt x
          (sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F (x t)) (Set.Ioi t) t :=
      (hx_deriv t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.2)
          (fun _ hs ↦ ⟨le_trans ht.1 hs.1.le, hs.2.le⟩))
    have hslope : Tendsto (fun s ↦ (s - t)⁻¹ • (x s - x t)) (𝓝[>] t)
        (𝓝 (sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F (x t))) := by
      have h0 := hasDerivWithinAt_iff_tendsto_slope.mp hderiv_Ioi
      rw [show Set.Ioi t \ {t} = Set.Ioi t by simp] at h0
      exact h0.congr (fun s ↦ slope_def_module x t s)
    have hdiff_zero : Tendsto (fun s ↦ ‖x s - x t‖) (𝓝[>] t) (𝓝 0) := by
      simpa using (hderiv_Ioi.continuousWithinAt.tendsto.sub (tendsto_const_nhds (x := x t))).norm
    let rhs : ℝ → ℝ := fun s ↦ ⟪x t - π (x t), (s - t)⁻¹ • (x s - x t)⟫_ℝ +
      (1 / 2 : ℝ) * ‖(s - t)⁻¹ • (x s - x t)‖ * ‖x s - x t‖
    have hrhs_tendsto : Tendsto rhs (𝓝[>] t)
        (𝓝 ⟪x t - π (x t), sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F (x t)⟫_ℝ) := by
      have h2 : Tendsto (fun s ↦ (1 / 2 : ℝ) * ‖(s - t)⁻¹ • (x s - x t)‖ * ‖x s - x t‖)
          (𝓝[>] t) (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hslope.norm).mul hdiff_zero
      simpa [rhs] using (tendsto_const_nhds.inner hslope).add h2
    have hev_bound : ∀ᶠ s in 𝓝[>] t, (s - t)⁻¹ * (φ s - φ t) < r := by
      filter_upwards [hrhs_tendsto.eventually (gt_mem_nhds (lt_of_le_of_lt hV_nonpos hr)),
        self_mem_nhdsWithin] with s hs_lt hs_gt
      have hst : 0 < s - t := sub_pos.mpr hs_gt
      have hquad := half_dist_hilbertProjection_sq_sub_le hS_ne hS_closed hS_conv (x t) (x s)
      have hmul : (s - t)⁻¹ * (φ s - φ t) ≤ rhs s :=
        (mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr hst.le)).trans_eq (by
          dsimp only [rhs]
          rw [inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le), sq]; ring)
      exact hmul.trans_lt hs_lt
    exact hev_bound.frequently
  have hgron : ∀ t ∈ Set.Icc 0 τ, φ t ≤ gronwallBound 0 0 0 (t - 0) :=
    le_gronwallBound_of_liminf_deriv_right_le hφ_cont hφ_dini hφ0 (fun _ _ ↦ by simp)
  intro t ht
  have hle : φ t ≤ 0 := by simpa [gronwallBound] using hgron t ht
  have hnonneg : 0 ≤ φ t := mul_nonneg (by norm_num) (sq_nonneg _)
  have hsq0 : ‖x t - π (x t)‖ ^ 2 = 0 := by
    have h0 : φ t = 0 := le_antisymm hle hnonneg; dsimp only [φ] at h0; linarith
  have hxeq : x t = π (x t) := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  rw [hxeq]; exact GameTheory.hilbertProjection_mem S hS_ne hS_closed.isComplete hS_conv (x t)

private lemma isSDSPNNTrajectoryOn_of_retracted_hasDerivWithinAt
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) {lam α τ : ℝ} (hlam : 0 ≤ lam)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx0 : x 0 ∈ S)
    (hx_ode : ∀ t ∈ Set.Icc 0 τ,
      HasDerivWithinAt x
        (sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F (x t)) (Set.Icc 0 τ) t) :
    IsSDSPNNTrajectoryOn S lam α M F x (Set.Icc 0 τ) := by
  have hx_mem : ∀ t ∈ Set.Icc 0 τ, x t ∈ S :=
    mem_of_hasDerivWithinAt_hilbertProjection_rhs hS_ne hS_closed hS_conv hM hlam
      (fun t ht ↦ (hx_ode t ht).continuousWithinAt) hx0 hx_ode
  intro t ht; refine ⟨hx_mem t ht, ?_⟩
  have h_eq : sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F (x t) =
      sdspnnRHS S lam α M F (x t) := by
    simp [sdspnnRetractedRHS_def,
      GameTheory.hilbertProjection_eq_self hS_ne hS_closed.isComplete hS_conv (hx_mem t ht)]
  have hx_t := hx_ode t ht; rwa [h_eq] at hx_t

/-- Local existence of a trajectory of the SD-SPNN ODE starting at `x₀ ∈ S` when `M` and `F` are
locally Lipschitz on `S`. -/
theorem exists_isSDSPNNTrajectoryOn_of_locallyLipschitzOn
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_lip : LocallyLipschitzOn S M) (hF_lip : LocallyLipschitzOn S F)
    {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S) :
    ∃ τ > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧ IsSDSPNNTrajectoryOn S lam α M F x (Set.Icc 0 τ) := by
  let V := sdspnnRetractedRHS S hS_ne hS_closed hS_conv lam α M F
  have hV_llip : LocallyLipschitz V :=
    locallyLipschitz_sdspnnRetractedRHS hS_ne hS_closed hS_conv hM hB hM_lip hF_lip lam α
  obtain ⟨K, hK⟩ :=
    (hV_llip.locallyLipschitzOn).exists_lipschitzOnWith_of_compact (isCompact_closedBall x₀ 1)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
    hV_llip.continuous.continuousOn
  let L_bd : ℝ≥0 := Real.toNNReal M₀
  let τ : ℝ := 1 / ((L_bd : ℝ) + 1)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  let t₀ : Set.Icc (0 : ℝ) τ := ⟨0, left_mem_Icc.mpr hτ_pos.le⟩
  have hPL : IsPicardLindelof (fun _ ↦ V) t₀ x₀ 1 0 L_bd K := by
    refine IsPicardLindelof.of_time_independent
      (fun y hy ↦ (hM₀ y hy).trans (Real.le_coe_toNNReal M₀)) hK ?_
    simp only [t₀, NNReal.coe_zero, sub_self, sub_zero, max_eq_left hτ_pos.le, NNReal.coe_one]
    dsimp only [τ]; rw [mul_one_div, div_le_one (by positivity)]; linarith
  obtain ⟨x, hx0_eq, hx_ode⟩ :=
    hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt
      (Metric.mem_closedBall_self (by positivity : (0 : ℝ) ≤ (0 : ℝ≥0)))
  exact ⟨τ, hτ_pos, x, hx0_eq,
    isSDSPNNTrajectoryOn_of_retracted_hasDerivWithinAt hS_ne hS_closed hS_conv hM hlam
      (by rwa [hx0_eq]) hx_ode⟩

private lemma exists_hasDerivWithinAt_of_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E → E} (hV : Continuous V) (x₀ : E) :
    ∃ τ > 0, ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt x (V (x t)) (Set.Icc 0 τ) t := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn hV.continuousOn
  let M₁ : ℝ := max M₀ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hV_bound : ∀ y ∈ Metric.closedBall x₀ 1, ‖V y‖ ≤ M₁ :=
    fun y hy ↦ (hM₀ y hy).trans (le_max_left M₀ 1)
  let τ : ℝ := 1 / M₁
  have hτ_pos : 0 < τ := one_div_pos.mpr hM₁_pos
  have hM₁_τ : M₁ * τ = 1 := mul_one_div_cancel hM₁_pos.ne'
  let grid (k : ℕ) : ℕ → E := Nat.rec x₀ (fun _ prev ↦ prev + (τ / (k + 1 : ℕ)) • V prev)
  have hgrid_bound : ∀ (k j : ℕ), j ≤ k + 1 →
      ‖grid k j - x₀‖ ≤ (j : ℝ) * (τ / (k + 1 : ℕ)) * M₁ := by
    intro k j; induction j with
    | zero => intro _; simp [grid]
    | succ j ih =>
      intro hj; have hj_le := Nat.le_of_succ_le hj; have hprev := ih hj_le
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hprev_in : grid k j ∈ Metric.closedBall x₀ 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖grid k j - x₀‖ ≤ (j : ℝ) * (τ / (k + 1 : ℕ)) * M₁ := hprev
          _ ≤ ((k + 1 : ℕ) : ℝ) * (τ / (k + 1 : ℕ)) * M₁ := by gcongr
          _ = 1 := by field_simp [hk_pos.ne']; rw [mul_comm]; exact hM₁_τ
      rw [show grid k (j + 1) - x₀ = (grid k j - x₀) + (τ / (k + 1 : ℕ)) • V (grid k j) by
        simp only [grid]; abel]
      calc ‖(grid k j - x₀) + (τ / (k + 1 : ℕ)) • V (grid k j)‖
          ≤ ‖grid k j - x₀‖ + ‖(τ / (k + 1 : ℕ)) • V (grid k j)‖ := norm_add_le _ _
        _ ≤ (j : ℝ) * (τ / (k + 1 : ℕ)) * M₁ + (τ / (k + 1 : ℕ)) * M₁ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr; exact hV_bound _ hprev_in
        _ = ((j + 1 : ℕ) : ℝ) * (τ / (k + 1 : ℕ)) * M₁ := by push_cast; ring
  let idx (k : ℕ) (t : ℝ) : ℕ := min k ⌊max 0 t / (τ / (k + 1 : ℕ))⌋₊
  let g (k : ℕ) (t : ℝ) : E := V (grid k (idx k t))
  have hg_bound : ∀ (k : ℕ) (t : ℝ), ‖g k t‖ ≤ M₁ := by
    intro k t; have hidx_le : idx k t ≤ k + 1 := (min_le_left k _).trans (Nat.le_succ k)
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    refine hV_bound _ ?_; rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖grid k (idx k t) - x₀‖ ≤ (idx k t : ℝ) * (τ / (k + 1 : ℕ)) * M₁ := hgrid_bound k _ hidx_le
      _ ≤ ((k + 1 : ℕ) : ℝ) * (τ / (k + 1 : ℕ)) * M₁ := by gcongr
      _ = 1 := by field_simp [hk_pos.ne']; rw [mul_comm]; exact hM₁_τ
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
    (measurable_of_countable (fun j ↦ V (grid k j))).comp
      (measurable_const.min ((Monotone.measurable Nat.floor_mono).comp
        ((measurable_const.max measurable_id).div_const _)))
  have hg_int : ∀ (k : ℕ) (a b : ℝ), IntervalIntegrable (g k) volume a b := fun k a b ↦
    ⟨⟨(hg_meas k).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := M₁) (ae_of_all _ fun t ↦ hg_bound k t)⟩,
     ⟨(hg_meas k).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := M₁) (ae_of_all _ fun t ↦ hg_bound k t)⟩⟩
  let u (k : ℕ) (t : ℝ) : E := x₀ + ∫ s in (0 : ℝ)..t, g k s
  have hu_lip : ∀ k : ℕ, LipschitzWith (Real.toNNReal M₁) (u k) := by
    intro k; rw [lipschitzWith_iff_dist_le_mul]; intro t₁ t₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M₁ hM₁_pos.le, Real.norm_eq_abs, abs_sub_comm]
    have hsub : u k t₁ - u k t₂ = -∫ s in t₁..t₂, g k s := by
      dsimp only [u]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int k 0 t₁) (hg_int k t₁ t₂)
      rw [add_sub_add_left_eq_sub, ← hadj, sub_add_cancel_left,
        ← intervalIntegral.integral_symm t₁ t₂]
    rw [hsub, norm_neg]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hg_bound k s
  have hu_grid : ∀ (k j : ℕ), j ≤ k + 1 → u k ((j : ℝ) * (τ / (k + 1 : ℕ))) = grid k j := by
    intro k j; induction j with
    | zero => intro _; simp [u, grid]
    | succ j ih =>
      intro hj; have hj_lt := Nat.lt_of_succ_le hj; let h : ℝ := τ / (k + 1 : ℕ)
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hh_pos : 0 < h := div_pos hτ_pos hk_pos
      have h_split : u k (((j + 1 : ℕ) : ℝ) * h) =
          u k ((j : ℝ) * h) + ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), g k s := by
        dsimp only [u]; rw [add_assoc,
          intervalIntegral.integral_add_adjacent_intervals (hg_int k 0 _) (hg_int k _ _)]
      have h_piece : ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), g k s = h • V (grid k j) := by
        have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) →
            g k s = V (grid k j) := by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((j + 1 : ℕ) : ℝ) * h))]
            with s hs_ne hs
          have hle_end : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h := by
            gcongr; exact Nat.cast_le.mpr (Nat.le_succ j)
          rw [Set.uIoc_of_le hle_end] at hs
          have hs_nn : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg j) hh_pos.le) hs.1.le
          have hfl : ⌊max 0 s / h⌋₊ = j := by
            rw [Nat.floor_eq_iff (div_nonneg (le_max_left 0 s) hh_pos.le), max_eq_right hs_nn]
            refine ⟨(le_div_iff₀ hh_pos).mpr hs.1.le, (div_lt_iff₀ hh_pos).mpr ?_⟩
            have hlt := lt_of_le_of_ne hs.2 hs_ne; push_cast at hlt; exact hlt
          have hidx_eq : idx k s = j := by
            dsimp only [idx]; rw [hfl]; exact min_eq_right (Nat.le_of_lt_succ hj_lt)
          simp [g, hidx_eq]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
        congr 1; push_cast; ring
      rw [h_split, ih hj_lt.le, h_piece]
  have hu_grid_close : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc 0 τ →
      ‖u k t - grid k (idx k t)‖ ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k t ht; let h : ℝ := τ / (k + 1 : ℕ)
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hh_pos : 0 < h := div_pos hτ_pos hk_pos
    let j : ℕ := idx k t
    have hj_lower : (j : ℝ) * h ≤ t := by
      have h1 : (j : ℝ) ≤ (⌊max 0 t / h⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right k _)
      have h3 : (j : ℝ) ≤ t / h := by
        have := h1.trans (Nat.floor_le (div_nonneg (le_max_left 0 t) hh_pos.le))
        rwa [max_eq_right ht.1] at this
      exact (le_div_iff₀ hh_pos).mp h3
    have hj_upper : t ≤ (j : ℝ) * h + h := by
      by_cases hcase : ⌊max 0 t / h⌋₊ ≤ k
      · have hj_eq : j = ⌊max 0 t / h⌋₊ := min_eq_right hcase; rw [max_eq_right ht.1] at hj_eq
        have hlt : t / h < (j : ℝ) + 1 := by
          have := Nat.lt_floor_add_one (t / h); rwa [← hj_eq] at this
        have hmul := (div_lt_iff₀ hh_pos).mp hlt; linarith
      · push Not at hcase
        have hfull : (j : ℝ) * h + h = τ := by
          rw [show j = k from min_eq_left hcase.le]; dsimp only [h]
          field_simp [hk_pos.ne']; push_cast; ring
        linarith [ht.2]
    have habs : |t - (j : ℝ) * h| ≤ h := by
      rw [abs_of_nonneg (sub_nonneg.mpr hj_lower)]; linarith
    have hlip := lipschitzWith_iff_dist_le_mul.mp (hu_lip k) t ((j : ℝ) * h)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M₁ hM₁_pos.le,
      hu_grid k j ((min_le_left k _).trans (Nat.le_succ k))] at hlip
    calc ‖u k t - grid k j‖ ≤ M₁ * |t - (j : ℝ) * h| := hlip
      _ ≤ M₁ * h := mul_le_mul_of_nonneg_left habs hM₁_pos.le
      _ = 1 / ((k + 1 : ℕ) : ℝ) := by dsimp only [h]; rw [← mul_div_assoc, hM₁_τ]
  have hu_mem_ball : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc 0 τ → u k t ∈ Metric.closedBall x₀ 1 := by
    intro k t ht; rw [Metric.mem_closedBall, dist_eq_norm]
    have hlip := lipschitzWith_iff_dist_le_mul.mp (hu_lip k) t 0
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M₁ hM₁_pos.le,
      show u k 0 = x₀ by simp [u], sub_zero, Real.norm_of_nonneg ht.1] at hlip
    exact hlip.trans ((mul_le_mul_of_nonneg_left ht.2 hM₁_pos.le).trans_eq hM₁_τ)
  let I := Set.Icc (0 : ℝ) τ
  let f (k : ℕ) : BoundedContinuousFunction I E :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ u k t.1, (hu_lip k).continuous.comp continuous_subtype_val⟩
  have h_equi : Equicontinuous ((↑) : Set.range f → I → E) := by
    intro t; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / M₁, div_pos hε hM₁_pos, fun s hst ⟨_, hk⟩ ↦ ?_⟩; obtain ⟨k, rfl⟩ := hk
    simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, f]; rw [dist_comm]
    have hlip := lipschitzWith_iff_dist_le_mul.mp (hu_lip k) s.1 t.1
    rw [Real.coe_toNNReal M₁ hM₁_pos.le] at hlip
    exact hlip.trans_lt
      ((mul_lt_mul_of_pos_left hst hM₁_pos).trans_eq (mul_div_cancel₀ ε hM₁_pos.ne'))
  obtain ⟨f_lim, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (BoundedContinuousFunction.arzela_ascoli (Metric.closedBall x₀ 1)
      (isCompact_closedBall x₀ 1) (Set.range f)
      (by rintro _ t ⟨k, rfl⟩; exact hu_mem_ball k t.2) h_equi).tendsto_subseq
      (fun k ↦ subset_closure ⟨k, rfl⟩)
  let x : ℝ → E := fun t ↦ f_lim (Set.projIcc 0 τ hτ_pos.le t)
  have hx_tendsto : ∀ {t : ℝ} (ht : t ∈ I), Tendsto (fun m ↦ u (φ m) t) atTop (𝓝 (x t)) := by
    intro t ht
    have heval : Continuous (fun g : BoundedContinuousFunction I E ↦ g ⟨t, ht⟩) :=
      continuous_pi_iff.mp (BoundedContinuousFunction.continuous_coe (α := I) (β := E)) ⟨t, ht⟩
    rw [show x t = f_lim ⟨t, ht⟩ by dsimp only [x]; rw [Set.projIcc_of_mem hτ_pos.le ht]]
    exact heval.continuousAt.tendsto.comp hφ_tendsto
  have hx0 : x 0 = x₀ := tendsto_nhds_unique (hx_tendsto (left_mem_Icc.mpr hτ_pos.le)) (by simp [u])
  have hg_tendsto : ∀ {s : ℝ} (hs : s ∈ I), Tendsto (fun m ↦ g (φ m) s) atTop (𝓝 (V (x s))) := by
    intro s hs; refine (hV.continuousAt.tendsto).comp ?_; rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun m : ℕ ↦ (((φ m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using h1.add (tendsto_iff_norm_sub_tendsto_zero.mp (hx_tendsto hs)))
    have htri : ‖grid (φ m) (idx (φ m) s) - x s‖ ≤
        ‖grid (φ m) (idx (φ m) s) - u (φ m) s‖ + ‖u (φ m) s - x s‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (grid (φ m) (idx (φ m) s) - u (φ m) s) (u (φ m) s - x s)
    have hclose : ‖grid (φ m) (idx (φ m) s) - u (φ m) s‖ ≤ (((φ m + 1 : ℕ) : ℝ))⁻¹ := by
      rw [norm_sub_rev, ← one_div]; exact hu_grid_close (φ m) hs
    push_cast at hclose; linarith
  have hx_int_eq : ∀ {t : ℝ} (ht : t ∈ I), x t = x₀ + ∫ s in (0 : ℝ)..t, V (x s) := by
    intro t ht
    have hint_tendsto : Tendsto (fun m ↦ ∫ s in (0 : ℝ)..t, g (φ m) s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, V (x s))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ M₁) (Eventually.of_forall fun m ↦ (hg_meas (φ m)).aestronglyMeasurable)
        (Eventually.of_forall fun m ↦ ae_of_all _ fun s _ ↦ hg_bound (φ m) s)
        intervalIntegrable_const (ae_of_all _ fun s hs ↦ ?_)
      rw [Set.uIoc_of_le ht.1] at hs; exact hg_tendsto ⟨hs.1.le, hs.2.trans ht.2⟩
    exact tendsto_nhds_unique (hx_tendsto ht) (tendsto_const_nhds.add hint_tendsto)
  refine ⟨τ, hτ_pos, x, hx0, fun t ht ↦ ?_⟩
  have hVx_cont : Continuous (fun s ↦ V (x s)) := hV.comp (f_lim.continuous.comp continuous_projIcc)
  have hftc := (intervalIntegral.integral_hasDerivAt_right (hVx_cont.intervalIntegrable 0 t)
    hVx_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hVx_cont.continuousAt).hasDerivWithinAt (s := I)
  exact (hftc.const_add x₀).congr (fun s hs ↦ hx_int_eq hs) (hx_int_eq ht)

/-- Local existence of a trajectory of the SD-SPNN ODE starting at `x₀ ∈ S` under uniform
metric boundedness and continuity of `M` and `F` on `S` (Peano existence theorem). -/
theorem exists_isSDSPNNTrajectoryOn_of_continuousOn
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_cont : ContinuousOn M S) (hF_cont : ContinuousOn F S)
    {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S) :
    ∃ τ > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧ IsSDSPNNTrajectoryOn S lam α M F x (Set.Icc 0 τ) := by
  obtain ⟨τ, hτ_pos, x, hx0_eq, hx_ode⟩ := exists_hasDerivWithinAt_of_continuous
    (continuous_sdspnnRetractedRHS hS_ne hS_closed hS_conv hM hB hM_cont hF_cont lam α) x₀
  exact ⟨τ, hτ_pos, x, hx0_eq,
    isSDSPNNTrajectoryOn_of_retracted_hasDerivWithinAt hS_ne hS_closed hS_conv hM hlam
      (by rwa [hx0_eq]) hx_ode⟩

/-- Local existence of a trajectory of the SD-SPNN ODE starting at `x₀ ∈ S` under standing
metric regularity (`LocallyLipschitzOn S M`) and continuity of `F` on `S`. -/
theorem exists_isSDSPNNTrajectoryOn
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_lip : LocallyLipschitzOn S M) (hF_cont : ContinuousOn F S)
    {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S) :
    ∃ τ > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧ IsSDSPNNTrajectoryOn S lam α M F x (Set.Icc 0 τ) :=
  exists_isSDSPNNTrajectoryOn_of_continuousOn hS_ne hS_closed hS_conv hM hB hM_lip.continuousOn
    hF_cont hlam α hx₀

end ExistenceAndInvariance

/-! ### Uniqueness of Trajectories under Local Lipschitz Continuity -/

section Uniqueness

variable {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
variable {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}

/-- Uniqueness of SD-SPNN trajectories on `[0, T]` when `M` and `F` are locally Lipschitz on `S`.
-/
theorem eqOn_of_isSDSPNNTrajectoryOn
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_lip : LocallyLipschitzOn S M) (hF_lip : LocallyLipschitzOn S F)
    {lam α T : ℝ} {x y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsSDSPNNTrajectoryOn S lam α M F x (Set.Icc 0 T))
    (hy : IsSDSPNNTrajectoryOn S lam α M F y (Set.Icc 0 T)) (h0 : x 0 = y 0) :
    Set.EqOn x y (Set.Icc 0 T) := by
  let K_traj : Set (EuclideanSpace ℝ (Fin n)) := x '' Set.Icc 0 T ∪ y '' Set.Icc 0 T
  have hK_comp : IsCompact K_traj :=
    (isCompact_Icc.image_of_continuousOn hx.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hy.continuousOn)
  have hK_sub : K_traj ⊆ S := Set.union_subset
    (Set.image_subset_iff.mpr fun _ ht ↦ hx.mem ht)
    (Set.image_subset_iff.mpr fun _ ht ↦ hy.mem ht)
  obtain ⟨K_lip, hK_lip⟩ :=
    ((locallyLipschitzOn_sdspnnRHS hS_ne hS_closed hS_conv hM hB hM_lip hF_lip lam α).mono
      hK_sub).exists_lipschitzOnWith_of_compact hK_comp
  refine ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hK_lip)
    hx.continuousOn (fun t ht ↦ ?_)
    (fun t ht ↦ Set.mem_union_left _ ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩)
    hy.continuousOn (fun t ht ↦ ?_)
    (fun t ht ↦ Set.mem_union_right _ ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩) h0
  · refine (hx.hasDerivWithinAt (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (fun _ hs ↦ ⟨le_trans ht.1 hs.1, hs.2⟩)
  · refine (hy.hasDerivWithinAt (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (fun _ hs ↦ ⟨le_trans ht.1 hs.1, hs.2⟩)

end Uniqueness

/-! ### Equilibrium Points, Residual Mapping, and Variational Inequality Equivalence -/

section Equilibria

variable {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
variable {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- A point `xbar` is an equilibrium of the SD-SPNN dynamics on `S` if `xbar ∈ S` and
$T(\bar x) = \bar x$. -/
@[expose] def IsSDSPNNEquilibrium (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xbar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xbar ∈ S ∧ sdspnnStep S α M F xbar = xbar

theorem isSDSPNNEquilibrium_def (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xbar : EuclideanSpace ℝ (Fin n)) :
    IsSDSPNNEquilibrium S α M F xbar = (xbar ∈ S ∧ sdspnnStep S α M F xbar = xbar) :=
  rfl

theorem isSDSPNNEquilibrium_iff {α : ℝ} {xbar : EuclideanSpace ℝ (Fin n)} :
    IsSDSPNNEquilibrium S α M F xbar ↔ xbar ∈ S ∧ sdspnnStep S α M F xbar = xbar :=
  Iff.rfl

/-- Equilibrium characterization in terms of the vector field $\Phi(\bar x) = 0$. -/
theorem isSDSPNNEquilibrium_iff_sdspnnField_eq_zero {α : ℝ} {xbar : EuclideanSpace ℝ (Fin n)} :
    IsSDSPNNEquilibrium S α M F xbar ↔ xbar ∈ S ∧ sdspnnField S α M F xbar = 0 := by
  rw [isSDSPNNEquilibrium_iff, sdspnnField_apply, sub_eq_zero]

/-- Equilibrium characterization in terms of the ODE right-hand side $\lambda \Phi(\bar x) = 0$
for $\lambda > 0$. -/
theorem isSDSPNNEquilibrium_iff_sdspnnRHS_eq_zero
    {lam α : ℝ} (hlam : 0 < lam) {xbar : EuclideanSpace ℝ (Fin n)} :
    IsSDSPNNEquilibrium S α M F xbar ↔ xbar ∈ S ∧ sdspnnRHS S lam α M F xbar = 0 := by
  rw [isSDSPNNEquilibrium_iff_sdspnnField_eq_zero, sdspnnRHS_apply, smul_eq_zero,
    or_iff_right hlam.ne']

/-- Equilibrium characterization in terms of the projection residual $r(\bar x) = 0$ for
$\alpha > 0$. -/
theorem isSDSPNNEquilibrium_iff_sdspnnResidual_eq_zero
    {α : ℝ} (hα : 0 < α) {xbar : EuclideanSpace ℝ (Fin n)} :
    IsSDSPNNEquilibrium S α M F xbar ↔ xbar ∈ S ∧ sdspnnResidual S α M F xbar = 0 := by
  rw [isSDSPNNEquilibrium_iff, sdspnnResidual_apply, smul_eq_zero, inv_eq_zero,
    or_iff_right hα.ne', sub_eq_zero, eq_comm]

/-- A point `xbar` is an equilibrium of the SD-SPNN dynamics on `S` if and only if `xbar` solves
the variational inequality $\mathrm{VI}(F, S)$. -/
theorem isSDSPNNEquilibrium_iff_isVariationalInequalitySol
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) {α : ℝ} (hα : 0 < α) (xbar : EuclideanSpace ℝ (Fin n)) :
    IsSDSPNNEquilibrium S α M F xbar ↔ GameTheory.IsVariationalInequalitySol S F xbar := by
  refine ⟨fun ⟨hxbar, hstep⟩ ↦ ?_, fun hvi ↦ ⟨hvi.mem, ?_⟩⟩
  · exact (sdspnnStep_eq_self_iff_isVariationalInequalitySol hS_ne hS_closed hS_conv hα
      hxbar (hM xbar hxbar)).mp hstep
  · exact (sdspnnStep_eq_self_iff_isVariationalInequalitySol hS_ne hS_closed hS_conv hα
      hvi.mem (hM xbar hvi.mem)).mpr hvi

/-- Residual zero characterization on `S` under a state metric `IsStateMetricOn S M`. -/
theorem sdspnnResidual_eq_zero_iff_isVariationalInequalitySol_of_isStateMetricOn
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hM : IsStateMetricOn S M) {α : ℝ} (hα : 0 < α)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S) :
    sdspnnResidual S α M F xbar = 0 ↔ GameTheory.IsVariationalInequalitySol S F xbar :=
  sdspnnResidual_eq_zero_iff_isVariationalInequalitySol hS_ne hS_closed hS_conv hα hxbar
    (hM xbar hxbar)

end Equilibria

end Papers.arxiv_2607_14519
