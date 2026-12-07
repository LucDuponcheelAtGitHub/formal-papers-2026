module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuexing Lu, "DisCo Algebra: Why
   Disintegration and Combination Are Not Inverses", arXiv:2610.15006v3,
   https://arxiv.org/abs/2610.15006v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15006.Objects
public import Papers.arxiv_2610_15006.Disintegration
public import Papers.arxiv_2610_15006.MagmaOperad
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Probability Curvature and Information-Theoretic Quantification

Formalizes Sections 9, 10, and Section 11 non-vacuity and curvature witnesses of Xuexing Lu,
*DisCo Algebra: Why Disintegration and Combination Are Not Inverses* (`arXiv:2610.15006v3`,
`Disco___1.tex`), under standard Lean axioms:

* Probability curvature $\mathcal{K}_{\mathcal{I}}(\mu)$ (`CoordPartition.probCurvature`,
  Definition 9.1), defined as the $\Phi_k$-expected conditional KL divergence between
  $\mu(\cdot \mid t)$ and $\bigotimes_{j=1}^k \mu_j(\cdot \mid t_j)$.
* Renormalization loss identity (Theorem 10.1 Part 2):
  $\mathcal{K}_{\mathcal{I}}(\mu) = D_{\mathrm{KL}}(\mu \,\|\, R_{\mathcal{I}}(\mu)) \ge 0$,
  vanishing iff $R_{\mathcal{I}}(\mu) = \mu$ iff $\mu \in \mathrm{im}(\gamma)$.
* Block-independence KL decomposition (Theorem 10.1 Part 1):
  $D_{\mathrm{KL}}(\mu \,\|\, \mu_1 \otimes \cdots \otimes \mu_k) =
  D_{\mathrm{KL}}(\Phi_k \,\|\, \Phi_k^{\mathrm{ind}}) + \mathcal{K}_{\mathcal{I}}(\mu)$,
  extended to all partition cardinalities `k : ℕ`, together with an `ENNReal.toReal` form.
* Non-vacuity and explicit 3D finite-support witnesses: positive curvature on any non-trivial
  partition (`CoordPartition.exists_probCurvature_pos`), an explicit finite-entropy witness
  with $\mathcal{K}_{\mathcal{I}}(\mu) = \log 2$ (`exists_probCurvature_pos_finite`), and a
  genuinely dependent distribution in $\mathrm{im}(\gamma)$ with vanishing curvature and
  skeleton KL divergence $\log 2$ (`exists_dependent_probCurvature_zero`).

## Source correspondence

* Section 9 (`Disco___1.tex:499-522`), Definition 9.1:
  `CoordPartition.probCurvature`, `CoordPartition.probCurvature_def`,
  `CoordPartition.probCurvature_nonneg`.
* Section 10 (`Disco___1.tex:529-549`), Theorem 10.1:
  `CoordPartition.klDiv_combine_eq_add_probCurvature`,
  `CoordPartition.probCurvature_eq_klDiv_renorm`,
  `CoordPartition.probCurvature_eq_zero_iff_renorm_eq`,
  `CoordPartition.probCurvature_eq_zero_iff_inCombineRange`,
  `CoordPartition.probCurvature_renorm`, `CoordPartition.probCurvature_combine_of_isAdmissible`,
  `CoordPartition.isAdmissible_skeletonInd_blockMeasure`,
  `CoordPartition.combine_skeletonInd_eq_indepMeasure`,
  `CoordPartition.probCurvature_indepMeasure`,
  `CoordPartition.klDiv_indepMeasure_eq_add_probCurvature`,
  `CoordPartition.toReal_klDiv_indepMeasure_eq_add`.
* Section 11 non-vacuity (`Disco___1.tex:587-590`) & §11 curvature witnesses:
  `CoordPartition.exists_probCurvature_pos`, `CoordPartition.renorm_eq_self_of_one_block`,
  `CoordPartition.inCombineRange_of_one_block`, `CoordPartition.probCurvature_eq_zero_of_one_block`,
  `exists_probCurvature_pos_finite`, `exists_dependent_probCurvature_zero`,
  `exists_indep_klDiv_sum_marginal_cond_ne`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15006

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped unitInterval ENNReal NNReal BigOperators ProbabilityTheory

namespace CoordPartition

variable {n k : ℕ} (P : CoordPartition n k)

/-! ### Section 9: Probability curvature (Definition 9.1) -/

/-- The **probability curvature** (Definition 9.1, `Disco___1.tex:501-522`):
the $\Phi_k$-average of the conditional Kullback–Leibler divergence between the true
disintegration kernel $\mu(\cdot \mid t)$ and the conditionally independent product kernel
$\bigotimes_{j=1}^k \mu_j(\cdot \mid t_j)$. -/
@[nolint defsWithUnderscore]
def probCurvature (μ : ProbCube n) : ℝ≥0∞ :=
  ∫⁻ t, klDiv (P.condKernelSummary μ t) (P.indepCondKernel (P.blockMeasure μ) t)
    ∂(P.skeleton μ : Measure (Fin k → I))

/-- Definitional unfolding of `probCurvature`. -/
theorem probCurvature_def (μ : ProbCube n) :
    P.probCurvature μ =
      ∫⁻ t, klDiv (P.condKernelSummary μ t) (P.indepCondKernel (P.blockMeasure μ) t)
        ∂(P.skeleton μ : Measure (Fin k → I)) := by
  rfl

/-- Probability curvature is always nonnegative in `ℝ≥0∞`. -/
theorem probCurvature_nonneg (μ : ProbCube n) : 0 ≤ P.probCurvature μ :=
  zero_le

/-! ### Section 10: Information-theoretic quantification (Theorem 10.1) -/

private theorem map_combine_eq_compProd {Φ : ProbCube k}
    {ν : ∀ j : Fin k, ProbCube (P.blockSize j)} (hAdm : P.IsAdmissible Φ ν) :
    (P.combine Φ ν : Measure (Fin n → I)).map
        (fun u ↦ (fun j ↦ cdfSummary (ν j) (P.blockProj j u), u)) =
      (Φ : Measure (Fin k → I)) ⊗ₘ P.indepCondKernel ν := by
  let fν : (Fin n → I) → (Fin k → I) := fun u j ↦ cdfSummary (ν j) (P.blockProj j u)
  have hfν : Measurable fν :=
    measurable_pi_iff.2 fun j ↦ (measurable_cdfSummary (ν j)).comp (P.measurable_blockProj j)
  have hpair : Measurable (fun u ↦ (fν u, u)) := hfν.prodMk measurable_id
  ext s hs
  rw [Measure.map_apply hpair hs, Measure.compProd_apply hs, P.toMeasure_combine Φ ν,
    Measure.bind_apply (hpair hs) (Kernel.aemeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [P.ae_indepCondKernel_fiber_eq_one hAdm] with t ht
  refine measure_congr ?_
  have hae_fib : ∀ᵐ u ∂P.indepCondKernel ν t, fν u = t := by
    rw [ae_iff]
    change P.indepCondKernel ν t (fν ⁻¹' {t})ᶜ = 0
    rw [measure_compl (hfν (MeasurableSet.singleton t)) (measure_ne_top _ _), ht,
      measure_univ, tsub_self]
  filter_upwards [hae_fib] with u hu
  simp only [Set.mem_preimage, hu]

private theorem klDiv_combine_eq_compProd (μ : ProbCube n) {Φ : ProbCube k}
    (hAdm : P.IsAdmissible Φ (P.blockMeasure μ)) :
    klDiv (μ : Measure (Fin n → I))
        (P.combine Φ (P.blockMeasure μ) : Measure (Fin n → I)) =
      klDiv ((P.skeleton μ : Measure (Fin k → I)) ⊗ₘ P.condKernelSummary μ)
        ((Φ : Measure (Fin k → I)) ⊗ₘ P.indepCondKernel (P.blockMeasure μ)) := by
  let hμ : (Fin n → I) → (Fin k → I) × (Fin n → I) := fun u ↦ (P.jointSummary μ u, u)
  have hhμ : Measurable hμ := (P.measurable_jointSummary μ).prodMk measurable_id
  have hjs_eq : hμ =
      fun u ↦ (fun j ↦ cdfSummary (P.blockMeasure μ j) (P.blockProj j u), u) := by
    funext u
    exact Prod.ext (funext fun j ↦ P.jointSummary_apply μ u j) rfl
  have hmap_comb :
      (P.combine Φ (P.blockMeasure μ) : Measure (Fin n → I)).map hμ =
        (Φ : Measure (Fin k → I)) ⊗ₘ P.indepCondKernel (P.blockMeasure μ) := by
    rw [hjs_eq]
    exact P.map_combine_eq_compProd hAdm
  refine le_antisymm ?_ ?_
  · calc klDiv (μ : Measure (Fin n → I))
          (P.combine Φ (P.blockMeasure μ) : Measure (Fin n → I))
        = klDiv (((P.skeleton μ : Measure (Fin k → I)) ⊗ₘ P.condKernelSummary μ).map Prod.snd)
            (((Φ : Measure (Fin k → I)) ⊗ₘ P.indepCondKernel (P.blockMeasure μ)).map Prod.snd) := by
          change klDiv (μ : Measure (Fin n → I)) _ =
            klDiv ((P.skeleton μ : Measure (Fin k → I)) ⊗ₘ P.condKernelSummary μ).snd
              ((Φ : Measure (Fin k → I)) ⊗ₘ P.indepCondKernel (P.blockMeasure μ)).snd
          rw [Measure.snd_compProd, Measure.snd_compProd, P.condKernelSummary_comp_skeleton μ,
            ← P.toMeasure_combine Φ (P.blockMeasure μ)]
      _ ≤ klDiv ((P.skeleton μ : Measure (Fin k → I)) ⊗ₘ P.condKernelSummary μ)
            ((Φ : Measure (Fin k → I)) ⊗ₘ P.indepCondKernel (P.blockMeasure μ)) :=
          klDiv_map_le _ _ measurable_snd
  · calc klDiv ((P.skeleton μ : Measure (Fin k → I)) ⊗ₘ P.condKernelSummary μ)
          ((Φ : Measure (Fin k → I)) ⊗ₘ P.indepCondKernel (P.blockMeasure μ))
        = klDiv ((μ : Measure (Fin n → I)).map hμ)
            ((P.combine Φ (P.blockMeasure μ) : Measure (Fin n → I)).map hμ) := by
          rw [P.compProd_skeleton_condKernelSummary μ, hmap_comb]
      _ ≤ klDiv (μ : Measure (Fin n → I))
            (P.combine Φ (P.blockMeasure μ) : Measure (Fin n → I)) :=
          klDiv_map_le _ _ hhμ

/-- General KL decomposition for combining an admissible skeleton `Φ` with `P.blockMeasure μ`:
$D_{\mathrm{KL}}(\mu \,\|\, \gamma(\Phi; \mu_1, \dots, \mu_k)) =
D_{\mathrm{KL}}(\Phi_k \,\|\, \Phi) + \mathcal{K}_{\mathcal{I}}(\mu)$. -/
theorem klDiv_combine_eq_add_probCurvature (μ : ProbCube n) {Φ : ProbCube k}
    (hAdm : P.IsAdmissible Φ (P.blockMeasure μ)) :
    klDiv (μ : Measure (Fin n → I))
        (P.combine Φ (P.blockMeasure μ) : Measure (Fin n → I)) =
      klDiv (P.skeleton μ : Measure (Fin k → I)) (Φ : Measure (Fin k → I)) +
        P.probCurvature μ := by
  rw [P.klDiv_combine_eq_compProd μ hAdm, TauCeti.klDiv_compProd_eq_add_lintegral,
    probCurvature_def]

/-- **Theorem 10.1 Part 2** (`Disco___1.tex:541-549`):
probability curvature equals the KL divergence from `μ` to its renormalization `P.renorm μ`. -/
theorem probCurvature_eq_klDiv_renorm (μ : ProbCube n) :
    P.probCurvature μ =
      klDiv (μ : Measure (Fin n → I)) (P.renorm μ : Measure (Fin n → I)) := by
  have h := P.klDiv_combine_eq_add_probCurvature μ (P.isAdmissible_skeleton_blockMeasure μ)
  rw [← renorm_def, klDiv_self, zero_add] at h
  exact h.symm

/-- Curvature vanishes if and only if `μ` is fixed by renormalization
(Theorem 10.1, Definition 9.1). -/
theorem probCurvature_eq_zero_iff_renorm_eq (μ : ProbCube n) :
    P.probCurvature μ = 0 ↔ P.renorm μ = μ := by
  rw [P.probCurvature_eq_klDiv_renorm μ, klDiv_eq_zero_iff, eq_comm]
  exact ProbabilityMeasure.toMeasure_injective.eq_iff

/-- Curvature vanishes if and only if `μ` lies in the combination range `im(γ)`
(Definition 9.1, Theorem 10.1). -/
theorem probCurvature_eq_zero_iff_inCombineRange (μ : ProbCube n) :
    P.probCurvature μ = 0 ↔ P.InCombineRange μ :=
  (P.probCurvature_eq_zero_iff_renorm_eq μ).trans (P.inCombineRange_iff_renorm_eq μ).symm

/-- Every renormalized measure `P.renorm μ` has zero probability curvature. -/
@[simp]
theorem probCurvature_renorm (μ : ProbCube n) : P.probCurvature (P.renorm μ) = 0 :=
  (P.probCurvature_eq_zero_iff_renorm_eq (P.renorm μ)).2 (P.renorm_idempotent μ)

/-- Combining any admissible pair `(Φ, ν)` produces a measure of zero probability curvature. -/
theorem probCurvature_combine_of_isAdmissible {Φ : ProbCube k}
    {ν : ∀ j : Fin k, ProbCube (P.blockSize j)} (hAdm : P.IsAdmissible Φ ν) :
    P.probCurvature (P.combine Φ ν) = 0 :=
  (P.probCurvature_eq_zero_iff_inCombineRange (P.combine Φ ν)).2
    ((P.inCombineRange_iff (P.combine Φ ν)).2 ⟨Φ, ν, hAdm, rfl⟩)

/-- The independent skeleton `P.skeletonInd μ` and block marginals `P.blockMeasure μ` satisfy
marginal admissibility. -/
theorem isAdmissible_skeletonInd_blockMeasure (μ : ProbCube n) :
    P.IsAdmissible (P.skeletonInd μ) (P.blockMeasure μ) := by
  rw [P.isAdmissible_iff]
  intro j
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_skeletonInd, ProbabilityMeasure.toMeasure_map]
  exact (measurePreserving_eval
    (fun i ↦ (P.blockMeasure μ i : Measure (Fin (P.blockSize i) → I)).map
      (cdfSummary (P.blockMeasure μ i))) j).map_eq

private theorem kernelPi_comp_pi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)]
    (ρ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ρ i)] :
    kernelPi κ ∘ₘ Measure.pi ρ = Measure.pi fun i ↦ κ i ∘ₘ ρ i := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (Kernel.aemeasurable _)]
  simp_rw [kernelPi_pi]
  rw [TauCeti.lintegral_fintype_prod_eq_prod ρ fun i ↦ Kernel.measurable_coe (κ i) (hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.bind_apply (hs i) (κ i).aemeasurable]

/-- Combining the independent skeleton `P.skeletonInd μ` with the block marginals
`P.blockMeasure μ` produces the block-independent product measure `P.indepMeasure μ`. -/
theorem combine_skeletonInd_eq_indepMeasure (μ : ProbCube n) :
    P.combine (P.skeletonInd μ) (P.blockMeasure μ) = P.indepMeasure μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_combine, indepCondKernel_def, ← Measure.map_comp _ _ P.piEquiv.symm.measurable,
    toMeasure_skeletonInd, kernelPi_comp_pi, indepMeasure_def, toMeasure_blockProdMeasure]
  have hfac :
      (fun j : Fin k ↦
          condDistrib id (cdfSummary (P.blockMeasure μ j)) (P.blockMeasure μ j : Measure _) ∘ₘ
            (P.blockMeasure μ j : Measure _).map (cdfSummary (P.blockMeasure μ j))) =
        fun j ↦ (P.blockMeasure μ j : Measure _) := funext fun j ↦ by
    rw [condDistrib_comp_map (measurable_cdfSummary _).aemeasurable aemeasurable_id,
      Measure.map_id]
  rw [hfac]

/-- Every block-independent product measure `P.indepMeasure μ` has zero probability curvature. -/
@[simp]
theorem probCurvature_indepMeasure (μ : ProbCube n) : P.probCurvature (P.indepMeasure μ) = 0 := by
  rw [← P.combine_skeletonInd_eq_indepMeasure μ]
  exact P.probCurvature_combine_of_isAdmissible (P.isAdmissible_skeletonInd_blockMeasure μ)

/-- **Theorem 10.1 Part 1** (`Disco___1.tex:529-540`, generalized to all `k : ℕ`):
the KL divergence from `μ` to the block-independent product `P.indepMeasure μ` decomposes as
the skeleton KL divergence plus the probability curvature. -/
theorem klDiv_indepMeasure_eq_add_probCurvature (μ : ProbCube n) :
    klDiv (μ : Measure (Fin n → I)) (P.indepMeasure μ : Measure (Fin n → I)) =
      klDiv (P.skeleton μ : Measure (Fin k → I)) (P.skeletonInd μ : Measure (Fin k → I)) +
        P.probCurvature μ := by
  rw [← P.combine_skeletonInd_eq_indepMeasure μ]
  exact P.klDiv_combine_eq_add_probCurvature μ (P.isAdmissible_skeletonInd_blockMeasure μ)

/-- Real-valued (`ENNReal.toReal`) form of the KL decomposition when total divergence is finite.
-/
theorem toReal_klDiv_indepMeasure_eq_add (μ : ProbCube n)
    (hfin : klDiv (μ : Measure (Fin n → I)) (P.indepMeasure μ : Measure (Fin n → I)) ≠ ⊤) :
    (klDiv (μ : Measure (Fin n → I)) (P.indepMeasure μ : Measure (Fin n → I))).toReal =
      (klDiv (P.skeleton μ : Measure (Fin k → I)) (P.skeletonInd μ : Measure (Fin k → I))).toReal +
        (P.probCurvature μ).toReal := by
  rw [P.klDiv_indepMeasure_eq_add_probCurvature μ] at hfin ⊢
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hfin
  exact ENNReal.toReal_add h1 h2

/-! ### Section 11: Non-vacuity and concrete finite-curvature witnesses -/

/-- **Non-vacuity** (`Section 11 bullet 4`, `Disco___1.tex:587-590`): for every non-trivial
partition (`2 ≤ k` and some block has cardinality `≥ 2`), there exists `μ : ProbCube n` with
strictly positive probability curvature. -/
theorem exists_probCurvature_pos (hk : 2 ≤ k) (hblock : ∃ j₀ : Fin k, 2 ≤ P.blockSize j₀) :
    ∃ μ : ProbCube n, 0 < P.probCurvature μ := by
  obtain ⟨μ, -, hnot⟩ := P.exists_not_inCombineRange hk hblock
  refine ⟨μ, pos_iff_ne_zero.2 ?_⟩
  rwa [ne_eq, P.probCurvature_eq_zero_iff_inCombineRange μ]

/-- For a 1-block partition (`k = 1`), renormalization is the identity on every `μ : ProbCube n`,
so $\mathrm{im}(\gamma) = \mathcal{P}_n$ (witnessing the necessity of `2 ≤ k` in
`exists_not_inCombineRange` and `exists_probCurvature_pos`). -/
theorem renorm_eq_self_of_one_block (P : CoordPartition n 1) (μ : ProbCube n) :
    P.renorm μ = μ := by
  let e : (Fin n → I) ≃ᵐ (Fin (P.blockSize 0) → I) :=
    { toFun := P.blockProj 0
      invFun := fun v ↦
        P.piEquiv.symm (fun j r ↦ v (Fin.cast (congrArg P.blockSize (Subsingleton.elim j 0)) r))
      left_inv := fun u ↦ by
        have h : (fun j r ↦ P.blockProj 0 u
            (Fin.cast (congrArg P.blockSize (Subsingleton.elim j 0)) r)) = P.piEquiv u := by
          funext j; obtain rfl : j = 0 := Subsingleton.elim j 0
          ext r; simp [P.piEquiv_apply]
        change P.piEquiv.symm (fun j r ↦ P.blockProj 0 u
          (Fin.cast (congrArg P.blockSize (Subsingleton.elim j 0)) r)) = u
        rw [h, P.piEquiv.symm_apply_apply]
      right_inv := fun v ↦ by
        rw [P.blockProj_piEquiv_symm]; ext r; rfl
      measurable_toFun := P.measurable_blockProj 0
      measurable_invFun := P.piEquiv.symm.measurable.comp
        (measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _) }
  let κ0 := condDistrib id (cdfSummary (P.blockMeasure μ 0)) (P.blockMeasure μ 0 : Measure _)
  have hcomap : (κ0.comap (Function.eval 0) (measurable_pi_apply 0)) ∘ₘ
      (P.skeleton μ : Measure (Fin 1 → I)) =
      κ0 ∘ₘ ((P.skeleton μ : Measure (Fin 1 → I)).map (Function.eval 0)) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe κ0 hs) (measurable_pi_apply 0)]
    rfl
  have hmap : (P.renorm μ : Measure (Fin n → I)).map e = (μ : Measure (Fin n → I)).map e := by
    change (P.renorm μ : Measure (Fin n → I)).map (P.blockProj 0) =
      (μ : Measure (Fin n → I)).map (P.blockProj 0)
    rw [toMeasure_renorm, Measure.map_comp _ _ (P.measurable_blockProj 0),
      P.indepCondKernel_map_blockProj (P.blockMeasure μ) 0]
    change (κ0.comap (Function.eval 0) (measurable_pi_apply 0)) ∘ₘ
        (P.skeleton μ : Measure (Fin 1 → I)) =
      (μ : Measure (Fin n → I)).map (P.blockProj 0)
    rw [hcomap, P.toMeasure_map_eval_skeleton μ 0,
      condDistrib_comp_map (measurable_cdfSummary _).aemeasurable aemeasurable_id,
      Measure.map_id, toMeasure_blockMeasure]
  apply ProbabilityMeasure.toMeasure_injective
  have hback := congrArg (fun m : Measure (Fin (P.blockSize 0) → I) ↦ m.map e.symm) hmap
  simpa [Measure.map_map e.symm.measurable e.measurable] using hback

/-- For a 1-block partition (`k = 1`), every `μ : ProbCube n` lies in `P.InCombineRange`. -/
theorem inCombineRange_of_one_block (P : CoordPartition n 1) (μ : ProbCube n) :
    P.InCombineRange μ :=
  (P.inCombineRange_iff_renorm_eq μ).2 (P.renorm_eq_self_of_one_block μ)

/-- For a 1-block partition (`k = 1`), probability curvature vanishes identically
(witnessing the necessity of `2 ≤ k` in `exists_probCurvature_pos`). -/
@[simp]
theorem probCurvature_eq_zero_of_one_block (P : CoordPartition n 1) (μ : ProbCube n) :
    P.probCurvature μ = 0 :=
  (P.probCurvature_eq_zero_iff_renorm_eq μ).2 (P.renorm_eq_self_of_one_block μ)

end CoordPartition

/-! ### Explicit 3D finite-entropy and dependent zero-curvature witnesses -/

section CurvatureWitnesses

private def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem halfI_ne_one : halfI ≠ 1 := fun h ↦ by
  have hv := congrArg Subtype.val h; norm_num [halfI] at hv

private def twoBlockPartition : CoordPartition 3 2 where
  blocks j := if j = 0 then {0, 1} else {2}
  nonempty j := by fin_cases j <;> simp
  pairwiseDisjoint j₁ j₂ h := by
    fin_cases j₁ <;> fin_cases j₂
    · exact (h rfl).elim
    · decide
    · decide
    · exact (h rfl).elim
  cover := by decide

private theorem twoBlockPartition_blockSize_0 : twoBlockPartition.blockSize 0 = 2 := by
  rw [CoordPartition.blockSize_def]; decide

private theorem twoBlockPartition_blockSize_1 : twoBlockPartition.blockSize 1 = 1 := by
  rw [CoordPartition.blockSize_def]; decide

private theorem twoBlockPartition_coordAt_0_mem (r : Fin (twoBlockPartition.blockSize 0)) :
    twoBlockPartition.coordAt 0 r = 0 ∨ twoBlockPartition.coordAt 0 r = 1 := by
  simpa [twoBlockPartition] using twoBlockPartition.coordAt_mem 0 r

private theorem twoBlockPartition_coordAt_1_eq (r : Fin (twoBlockPartition.blockSize 1)) :
    twoBlockPartition.coordAt 1 r = 2 := by
  simpa [twoBlockPartition] using twoBlockPartition.coordAt_mem 1 r

private theorem twoBlockPartition_blockProj_0_le_iff (u v : Fin 3 → I) :
    twoBlockPartition.blockProj 0 u ≤ twoBlockPartition.blockProj 0 v ↔
      u 0 ≤ v 0 ∧ u 1 ≤ v 1 := by
  obtain ⟨r₀, hr₀⟩ := twoBlockPartition.exists_coordAt_eq (by simp [twoBlockPartition] :
    (0 : Fin 3) ∈ twoBlockPartition.blocks 0)
  obtain ⟨r₁, hr₁⟩ := twoBlockPartition.exists_coordAt_eq (by simp [twoBlockPartition] :
    (1 : Fin 3) ∈ twoBlockPartition.blocks 0)
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ r ↦ ?_⟩
  · exact ⟨by simpa [hr₀] using h r₀, by simpa [hr₁] using h r₁⟩
  · simp only [CoordPartition.blockProj_apply]
    rcases twoBlockPartition_coordAt_0_mem r with hr | hr <;> rw [hr]
    exacts [h0, h1]

private theorem twoBlockPartition_blockProj_1_le_iff (u v : Fin 3 → I) :
    twoBlockPartition.blockProj 1 u ≤ twoBlockPartition.blockProj 1 v ↔ u 2 ≤ v 2 := by
  obtain ⟨r₂, hr₂⟩ := twoBlockPartition.exists_coordAt_eq (by simp [twoBlockPartition] :
    (2 : Fin 3) ∈ twoBlockPartition.blocks 1)
  refine ⟨fun h ↦ by simpa [hr₂] using h r₂, fun h r ↦ ?_⟩
  simp only [CoordPartition.blockProj_apply, twoBlockPartition_coordAt_1_eq]
  exact h

private theorem map_two_dirac' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (c₁ c₂ : ℝ≥0∞) (x₁ x₂ : α) :
    (c₁ • Measure.dirac x₁ + c₂ • Measure.dirac x₂).map f =
      c₁ • Measure.dirac (f x₁) + c₂ • Measure.dirac (f x₂) := by
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, Measure.map_dirac' hf]

private def twoDiracCube {n : ℕ} (x₀ x₁ : Fin n → I) : ProbCube n :=
  ⟨(2 : ℝ≥0∞)⁻¹ • Measure.dirac x₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₁,
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

private theorem blockMeasure_twoDirac {n k : ℕ} (P : CoordPartition n k) (x₀ x₁ : Fin n → I)
    (j : Fin k) :
    (P.blockMeasure (twoDiracCube x₀ x₁) j : Measure (Fin (P.blockSize j) → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (P.blockProj j x₀) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (P.blockProj j x₁) := by
  rw [CoordPartition.toMeasure_blockMeasure]
  exact map_two_dirac' (P.measurable_blockProj j) _ _ x₀ x₁

private theorem cdfSummary_two_dirac_half' {m : ℕ} (ν : ProbCube m) {v₀ v₁ v : Fin m → I}
    (hν : (ν : Measure (Fin m → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁)
    (hv₀ : v₀ ≤ v) (hv₁ : ¬ v₁ ≤ v) : cdfSummary ν v = halfI := by
  ext1
  have hm : (ν : Measure (Fin m → I)) (Set.Iic v) = (2 : ℝ≥0∞)⁻¹ := by
    rw [hν, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.mem_Iic, hv₀, hv₁]
  rw [coe_cdfSummary, hm, ENNReal.toReal_inv]
  norm_num [halfI]

private theorem cdfSummary_two_dirac_one' {m : ℕ} (ν : ProbCube m) {v₀ v₁ v : Fin m → I}
    (hν : (ν : Measure (Fin m → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁)
    (hv₀ : v₀ ≤ v) (hv₁ : v₁ ≤ v) : cdfSummary ν v = 1 := by
  ext1
  have hm : (ν : Measure (Fin m → I)) (Set.Iic v) = 1 := by
    rw [hν, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.mem_Iic, hv₀, hv₁, ENNReal.inv_two_add_inv_two]
  rw [coe_cdfSummary, hm, ENNReal.toReal_one]
  rfl

private theorem condDistrib_two_dirac_cdf_eq {m : ℕ} (ν : ProbCube m) {v₀ v₁ : Fin m → I}
    (hν : (ν : Measure (Fin m → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁)
    {ψ : I} (h0 : cdfSummary ν v₀ = ψ) (h1 : cdfSummary ν v₁ = ψ) :
    condDistrib id (cdfSummary ν) (ν : Measure (Fin m → I)) ψ =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁ := by
  have hψ : Measurable (cdfSummary ν) := measurable_cdfSummary ν
  have hpair : Measurable (fun a ↦ (cdfSummary ν a, a)) := hψ.prodMk measurable_id
  have hmap_eq : (ν : Measure (Fin m → I)).map (cdfSummary ν) = Measure.dirac ψ := by
    rw [hν, map_two_dirac' hψ, h0, h1, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  have hmap_ne : ((ν : Measure (Fin m → I)).map (cdfSummary ν)) {ψ} ≠ 0 := by
    rw [hmap_eq, Measure.dirac_apply' _ (MeasurableSet.singleton ψ)]; simp
  ext s hs
  rw [condDistrib_apply_of_ne_zero hψ measurable_id ψ hmap_ne, hmap_eq,
    Measure.dirac_apply' _ (MeasurableSet.singleton ψ), Set.indicator_of_mem rfl,
    Pi.one_apply, inv_one, one_mul, hν]
  simp only [id_eq]
  rw [map_two_dirac' hpair, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ ((MeasurableSet.singleton ψ).prod hs),
    Measure.dirac_apply' _ ((MeasurableSet.singleton ψ).prod hs),
    add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  by_cases hv0 : v₀ ∈ s <;> by_cases hv1 : v₁ ∈ s
  · rw [Set.indicator_of_mem (Set.mk_mem_prod h0 hv0),
      Set.indicator_of_mem (Set.mk_mem_prod h1 hv1),
      Set.indicator_of_mem hv0, Set.indicator_of_mem hv1]
    simp only [Pi.one_apply]
  · rw [Set.indicator_of_mem (Set.mk_mem_prod h0 hv0),
      Set.indicator_of_notMem (fun h ↦ hv1 (Set.mem_prod.1 h).2),
      Set.indicator_of_mem hv0, Set.indicator_of_notMem hv1]
    simp only [Pi.one_apply]
  · rw [Set.indicator_of_notMem (fun h ↦ hv0 (Set.mem_prod.1 h).2),
      Set.indicator_of_mem (Set.mk_mem_prod h1 hv1),
      Set.indicator_of_notMem hv0, Set.indicator_of_mem hv1]
    simp only [Pi.one_apply]
  · rw [Set.indicator_of_notMem (fun h ↦ hv0 (Set.mem_prod.1 h).2),
      Set.indicator_of_notMem (fun h ↦ hv1 (Set.mem_prod.1 h).2),
      Set.indicator_of_notMem hv0, Set.indicator_of_notMem hv1]

private theorem condDistrib_two_dirac_cdf_ne {m : ℕ} (ν : ProbCube m) {v₀ v₁ : Fin m → I}
    (hν : (ν : Measure (Fin m → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁)
    {ψ₀ ψ₁ : I} (h0 : cdfSummary ν v₀ = ψ₀) (h1 : cdfSummary ν v₁ = ψ₁) (hne : ψ₀ ≠ ψ₁) :
    condDistrib id (cdfSummary ν) (ν : Measure (Fin m → I)) ψ₀ = Measure.dirac v₀ := by
  classical
  have hψ : Measurable (cdfSummary ν) := measurable_cdfSummary ν
  have hpair : Measurable (fun a ↦ (cdfSummary ν a, a)) := hψ.prodMk measurable_id
  have hmap_single : ((ν : Measure (Fin m → I)).map (cdfSummary ν)) {ψ₀} = (2 : ℝ≥0∞)⁻¹ := by
    rw [hν, map_two_dirac' hψ, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton ψ₀),
      Measure.dirac_apply' _ (MeasurableSet.singleton ψ₀), h0, h1]
    simp [hne.symm]
  ext s hs
  rw [condDistrib_apply_of_ne_zero hψ measurable_id ψ₀ (by rw [hmap_single]; simp),
    hmap_single, hν]
  simp only [id_eq]
  rw [map_two_dirac' hpair, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ ((MeasurableSet.singleton ψ₀).prod hs),
    Measure.dirac_apply' _ ((MeasurableSet.singleton ψ₀).prod hs),
    Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul, inv_inv]
  by_cases hvs : v₀ ∈ s
  · rw [Set.indicator_of_mem (Set.mk_mem_prod h0 hvs),
      Set.indicator_of_notMem
        (fun (h : (cdfSummary ν v₁, v₁) ∈ {ψ₀} ×ˢ s) ↦ hne (h1 ▸ (Set.mem_prod.1 h).1.symm)),
      Set.indicator_of_mem hvs, Pi.one_apply, Pi.one_apply, mul_one, mul_zero, add_zero]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  · rw [Set.indicator_of_notMem (fun h ↦ hvs (Set.mem_prod.1 h).2),
      Set.indicator_of_notMem
        (fun (h : (cdfSummary ν v₁, v₁) ∈ {ψ₀} ×ˢ s) ↦ hne (h1 ▸ (Set.mem_prod.1 h).1.symm)),
      Set.indicator_of_notMem hvs]
    simp


private theorem measure_pi_fin2_dirac {α : Fin 2 → Type*} [∀ j, MeasurableSpace (α j)]
    (ρ : ∀ j : Fin 2, Measure (α j)) [∀ j, IsProbabilityMeasure (ρ j)] (w : ∀ j : Fin 2, α j)
    (h0 : ρ 0 = Measure.dirac (w 0)) (h1 : ρ 1 = Measure.dirac (w 1)) :
    Measure.pi ρ = Measure.dirac w := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Fin.prod_univ_two, h0, h1, Measure.dirac_apply' _ (hs 0), Measure.dirac_apply' _ (hs 1),
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Set.indicator, Set.mem_univ_pi, Fin.forall_fin_two, Pi.one_apply]
  split_ifs <;> simp_all

private theorem measure_pi_fin2_two_dirac_dirac {α : Fin 2 → Type*}
    [∀ j, MeasurableSpace (α j)] (ρ : ∀ j : Fin 2, Measure (α j))
    [∀ j, IsProbabilityMeasure (ρ j)] (w₀ w₁ : ∀ j : Fin 2, α j)
    (h0 : ρ 0 = (2 : ℝ≥0∞)⁻¹ • Measure.dirac (w₀ 0) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (w₁ 0))
    (h1 : ρ 1 = Measure.dirac (w₀ 1)) (hw1 : w₀ 1 = w₁ 1) :
    Measure.pi ρ = (2 : ℝ≥0∞)⁻¹ • Measure.dirac w₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac w₁ := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Fin.prod_univ_two, h0, h1, add_apply, smul_apply, smul_apply,
    add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (hs 0),
    Measure.dirac_apply' _ (hs 0), Measure.dirac_apply' _ (hs 1),
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [smul_eq_mul, Set.indicator, Set.mem_univ_pi, Fin.forall_fin_two, hw1, Pi.one_apply]
  by_cases h00 : w₀ 0 ∈ s 0 <;> by_cases h10 : w₁ 0 ∈ s 0 <;> by_cases h1s : w₁ 1 ∈ s 1 <;>
    simp [h00, h10, h1s]

private theorem measure_pi_fin2_two_dirac_two_dirac {β : Type*} [MeasurableSpace β]
    (ρ : Fin 2 → Measure β) [∀ j, IsProbabilityMeasure (ρ j)] {x₀ x₁ y₀ y₁ : β}
    (h0 : ρ 0 = (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₁)
    (h1 : ρ 1 = (2 : ℝ≥0∞)⁻¹ • Measure.dirac y₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac y₁) :
    Measure.pi ρ =
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac ![x₀, y₀] + (4 : ℝ≥0∞)⁻¹ • Measure.dirac ![x₀, y₁] +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac ![x₁, y₀] + (4 : ℝ≥0∞)⁻¹ • Measure.dirac ![x₁, y₁] := by
  classical
  have h24 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Fin.prod_univ_two, h0, h1]
  simp only [add_apply, smul_apply, smul_eq_mul, h24,
    Measure.dirac_apply' _ (hs 0), Measure.dirac_apply' _ (hs 1),
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
    Set.indicator, Set.mem_univ_pi, Fin.forall_fin_two, Pi.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases hx0 : x₀ ∈ s 0 <;> by_cases hx1 : x₁ ∈ s 0 <;>
    by_cases hy0 : y₀ ∈ s 1 <;> by_cases hy1 : y₁ ∈ s 1 <;>
    simp [hx0, hx1, hy0, hy1] <;> ring

private theorem renorm_twoDirac {n k : ℕ} (P : CoordPartition n k) (x₀ x₁ : Fin n → I) :
    (P.renorm (twoDiracCube x₀ x₁) : Measure (Fin n → I)) =
      (2 : ℝ≥0∞)⁻¹ • P.indepCondKernel (P.blockMeasure (twoDiracCube x₀ x₁))
        (P.jointSummary (twoDiracCube x₀ x₁) x₀) +
      (2 : ℝ≥0∞)⁻¹ • P.indepCondKernel (P.blockMeasure (twoDiracCube x₀ x₁))
        (P.jointSummary (twoDiracCube x₀ x₁) x₁) := by
  let μ := twoDiracCube x₀ x₁
  have hsk : (P.skeleton μ : Measure (Fin k → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (P.jointSummary μ x₀) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (P.jointSummary μ x₁) := by
    rw [CoordPartition.toMeasure_skeleton]
    exact map_two_dirac' (P.measurable_jointSummary μ) _ _ x₀ x₁
  ext s hs
  rw [CoordPartition.toMeasure_renorm, Measure.bind_apply hs (Kernel.aemeasurable _), hsk,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (Kernel.measurable_coe _ hs),
    lintegral_dirac' _ (Kernel.measurable_coe _ hs)]
  rfl

private theorem klDiv_map_injective {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite α] [MeasurableSingletonClass α] [MeasurableSingletonClass β] [Nonempty α]
    {ι : α → β} (hι : Function.Injective ι) (μ₀ ν₀ : Measure α)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure ν₀] :
    klDiv (μ₀.map ι) (ν₀.map ι) = klDiv μ₀ ν₀ := by
  classical
  have hιm : Measurable ι := measurable_of_countable ι
  let a₀ : α := Classical.arbitrary α
  let f : β → α := fun y ↦ if h : ∃ x : α, ι x = y then h.choose else a₀
  have hf_inv : ∀ x, f (ι x) = x := fun x ↦ by
    have hex : ∃ x' : α, ι x' = ι x := ⟨x, rfl⟩
    exact (by simp [f, hex] : f (ι x) = hex.choose).trans (hι hex.choose_spec)
  have hpre_notMem : ∀ t : Set α, a₀ ∉ t → f ⁻¹' t = ι '' t := fun t ht ↦ by
    ext y; simp only [Set.mem_preimage, Set.mem_image]
    by_cases hy : ∃ x : α, ι x = y
    · rcases hy with ⟨x, rfl⟩; rw [hf_inv x]
      exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨x', hx', hxx'⟩ ↦ hι hxx' ▸ hx'⟩
    · rw [show f y = a₀ by simp [f, hy]]
      simp only [ht, false_iff]; rintro ⟨x, _, hxy⟩; exact hy ⟨x, hxy⟩
  have hf_meas : Measurable f := fun s _ ↦ by
    by_cases h0 : a₀ ∈ s
    · rw [← compl_compl (f ⁻¹' s), ← Set.preimage_compl, hpre_notMem sᶜ (not_not.2 h0)]
      exact ((Set.toFinite sᶜ).image ι).measurableSet.compl
    · rw [hpre_notMem s h0]; exact ((Set.toFinite s).image ι).measurableSet
  refine le_antisymm (klDiv_map_le μ₀ ν₀ hιm) ?_
  calc klDiv μ₀ ν₀
      = klDiv ((μ₀.map ι).map f) ((ν₀.map ι).map f) := by
        rw [Measure.map_map hf_meas hιm, Measure.map_map hf_meas hιm,
          show f ∘ ι = id from funext hf_inv, Measure.map_id, Measure.map_id]
    _ ≤ klDiv (μ₀.map ι) (ν₀.map ι) := klDiv_map_le _ _ hf_meas

private theorem klDiv_fin4_two_vs_unif {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {ι : Fin 4 → α} (hι : Function.Injective ι)
    {μ ν : Measure α}
    (hμ : μ = (2 : ℝ≥0∞)⁻¹ • Measure.dirac (ι 0) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (ι 3))
    (hν : ν = (4 : ℝ≥0∞)⁻¹ • Measure.dirac (ι 0) + (4 : ℝ≥0∞)⁻¹ • Measure.dirac (ι 1) +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac (ι 2) + (4 : ℝ≥0∞)⁻¹ • Measure.dirac (ι 3)) :
    klDiv μ ν = ENNReal.ofReal (Real.log 2) := by
  let μ₀ : Measure (Fin 4) := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 3
  let ν₀ : Measure (Fin 4) :=
    (4 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (4 : ℝ≥0∞)⁻¹ • Measure.dirac 1 +
    (4 : ℝ≥0∞)⁻¹ • Measure.dirac 2 + (4 : ℝ≥0∞)⁻¹ • Measure.dirac 3
  have hμ_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hν_prob : IsProbabilityMeasure ν₀ := ⟨by
    simp only [ν₀, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    calc (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹
        = (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ := by ring
      _ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)⟩
  have hιm : Measurable ι := measurable_of_countable ι
  have hμ_map : μ₀.map ι = μ := by
    rw [hμ]; simp only [μ₀, Measure.map_add _ _ hιm, Measure.map_smul _ hιm.aemeasurable,
      Measure.map_dirac' hιm]
  have hν_map : ν₀.map ι = ν := by
    rw [hν]; simp only [ν₀, Measure.map_add _ _ hιm, Measure.map_smul _ hιm.aemeasurable,
      Measure.map_dirac' hιm]
  rw [← hμ_map, ← hν_map, klDiv_map_injective hι μ₀ ν₀,
    TauCeti.klDiv_eq_ofReal_sum_log_singleton (fun x ↦ by fin_cases x <;> simp [ν₀]),
    Fin.sum_univ_four]
  have hμ_real : μ₀.real {0} = (1 / 2 : ℝ) ∧ μ₀.real {1} = 0 ∧ μ₀.real {2} = 0 ∧
      μ₀.real {3} = (1 / 2 : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [μ₀, measureReal_def, ENNReal.toReal_inv]
  have hν_real : ∀ x : Fin 4, ν₀.real {x} = (1 / 4 : ℝ) := fun x ↦ by
    fin_cases x <;> simp [ν₀, measureReal_def, ENNReal.toReal_inv]
  rw [hμ_real.1, hμ_real.2.1, hμ_real.2.2.1, hμ_real.2.2.2,
    hν_real 0, hν_real 1, hν_real 2, hν_real 3,
    show μ₀.real Set.univ = 1 by simp [measureReal_def],
    show ν₀.real Set.univ = 1 by simp [measureReal_def]]
  norm_num; congr 1; ring

/-- **Explicit positive finite-curvature witness** (`Section 11`):
for the partition `({0, 1}, {2})` of `Fin 3` and
$\mu = \frac{1}{2}\delta_{(0,1,0)} + \frac{1}{2}\delta_{(1,0,1)}$,
the renormalization is the uniform distribution on `{(0,1,0), (1,0,0), (0,1,1), (1,0,1)}` and
the probability curvature equals $\log 2 \in (0, \infty)$. -/
theorem exists_probCurvature_pos_finite :
    ∃ (P : CoordPartition 3 2) (μ : ProbCube 3),
      (P.blockSize 0 = 2 ∧ P.blockSize 1 = 1) ∧
      P.probCurvature μ = ENNReal.ofReal (Real.log 2) ∧
        0 < P.probCurvature μ ∧ P.probCurvature μ ≠ ⊤ := by
  let P := twoBlockPartition
  let q₀ : Fin 3 → I := ![0, 1, 0]
  let q₁ : Fin 3 → I := ![1, 0, 0]
  let q₂ : Fin 3 → I := ![0, 1, 1]
  let q₃ : Fin 3 → I := ![1, 0, 1]
  let μ := twoDiracCube q₀ q₃
  refine ⟨P, μ, ⟨twoBlockPartition_blockSize_0, twoBlockPartition_blockSize_1⟩, ?_⟩
  have hbm0 := blockMeasure_twoDirac P q₀ q₃ 0
  have hbm1 := blockMeasure_twoDirac P q₀ q₃ 1
  have h_not_3_0 : ¬ P.blockProj 0 q₃ ≤ P.blockProj 0 q₀ := fun h ↦ by
    have h0 := (twoBlockPartition_blockProj_0_le_iff q₃ q₀).1 h |>.1; simp [q₃, q₀] at h0
  have h_not_0_3 : ¬ P.blockProj 0 q₀ ≤ P.blockProj 0 q₃ := fun h ↦ by
    have h1 := (twoBlockPartition_blockProj_0_le_iff q₀ q₃).1 h |>.2; simp [q₀, q₃] at h1
  have h1_0_le_3 : P.blockProj 1 q₀ ≤ P.blockProj 1 q₃ :=
    (twoBlockPartition_blockProj_1_le_iff q₀ q₃).2 (by simp [q₀, q₃])
  have h1_not_3_0 : ¬ P.blockProj 1 q₃ ≤ P.blockProj 1 q₀ := by
    rw [twoBlockPartition_blockProj_1_le_iff]; simp [q₃, q₀]
  have hcdf0_0 := cdfSummary_two_dirac_half' _ hbm0 le_rfl h_not_3_0
  have hcdf0_3 := cdfSummary_two_dirac_half' _ (hbm0.trans (add_comm _ _)) le_rfl h_not_0_3
  have hcdf1_0 := cdfSummary_two_dirac_half' _ hbm1 le_rfl h1_not_3_0
  have hcdf1_3 := cdfSummary_two_dirac_one' _ hbm1 h1_0_le_3 le_rfl
  let t₀ := P.jointSummary μ q₀
  let t₃ := P.jointSummary μ q₃
  have ht0_0 : t₀ 0 = halfI := (P.jointSummary_apply μ q₀ 0).trans hcdf0_0
  have ht0_1 : t₀ 1 = halfI := (P.jointSummary_apply μ q₀ 1).trans hcdf1_0
  have ht3_0 : t₃ 0 = halfI := (P.jointSummary_apply μ q₃ 0).trans hcdf0_3
  have ht3_1 : t₃ 1 = 1 := (P.jointSummary_apply μ q₃ 1).trans hcdf1_3
  have h_k0_half := condDistrib_two_dirac_cdf_eq _ hbm0 hcdf0_0 hcdf0_3
  have h_k1_half := condDistrib_two_dirac_cdf_ne _ hbm1 hcdf1_0 hcdf1_3 halfI_ne_one
  have h_k1_one :=
    condDistrib_two_dirac_cdf_ne _ (hbm1.trans (add_comm _ _)) hcdf1_3 hcdf1_0 halfI_ne_one.symm
  have hbp0_1 : P.blockProj 0 q₁ = P.blockProj 0 q₃ := by
    ext r; simp only [CoordPartition.blockProj_apply]
    rcases twoBlockPartition_coordAt_0_mem r with hr | hr <;> rw [hr] <;> simp [q₁, q₃]
  have hbp0_2 : P.blockProj 0 q₂ = P.blockProj 0 q₀ := by
    ext r; simp only [CoordPartition.blockProj_apply]
    rcases twoBlockPartition_coordAt_0_mem r with hr | hr <;> rw [hr] <;> simp [q₂, q₀]
  have hbp1_1 : P.blockProj 1 q₁ = P.blockProj 1 q₀ := by
    funext r; simp only [CoordPartition.blockProj_apply]
    rw [show P.coordAt 1 r = 2 from twoBlockPartition_coordAt_1_eq r]; rfl
  have hbp1_2 : P.blockProj 1 q₂ = P.blockProj 1 q₃ := by
    funext r; simp only [CoordPartition.blockProj_apply]
    rw [show P.coordAt 1 r = 2 from twoBlockPartition_coordAt_1_eq r]; rfl
  have hker_t0 : P.indepCondKernel (P.blockMeasure μ) t₀ =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac q₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac q₁ := by
    rw [CoordPartition.indepCondKernel_apply,
      measure_pi_fin2_two_dirac_dirac _ (P.piEquiv q₀) (P.piEquiv q₁)
        (by simpa only [CoordPartition.piEquiv_apply, ht0_0, hbp0_1] using h_k0_half)
        (by simpa only [CoordPartition.piEquiv_apply, ht0_1] using h_k1_half)
        (by simp [CoordPartition.piEquiv_apply, hbp1_1]),
      map_two_dirac' P.piEquiv.symm.measurable, P.piEquiv.symm_apply_apply,
      P.piEquiv.symm_apply_apply]
  have hker_t3 : P.indepCondKernel (P.blockMeasure μ) t₃ =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac q₂ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac q₃ := by
    rw [CoordPartition.indepCondKernel_apply,
      measure_pi_fin2_two_dirac_dirac _ (P.piEquiv q₂) (P.piEquiv q₃)
        (by simpa only [CoordPartition.piEquiv_apply, ht3_0, hbp0_2] using h_k0_half)
        (by simpa only [CoordPartition.piEquiv_apply, ht3_1, hbp1_2] using h_k1_one)
        (by simp [CoordPartition.piEquiv_apply, hbp1_2]),
      map_two_dirac' P.piEquiv.symm.measurable, P.piEquiv.symm_apply_apply,
      P.piEquiv.symm_apply_apply]
  have hrenorm : (P.renorm μ : Measure (Fin 3 → I)) =
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac q₀ + (4 : ℝ≥0∞)⁻¹ • Measure.dirac q₁ +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac q₂ + (4 : ℝ≥0∞)⁻¹ • Measure.dirac q₃ := by
    have h24 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
    rw [renorm_twoDirac P q₀ q₃, hker_t0, hker_t3, smul_add, smul_add,
      ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, h24, ← add_assoc]
  let ι : Fin 4 → (Fin 3 → I) := ![q₀, q₁, q₂, q₃]
  have hι_inj : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso; have h0 := congrArg (fun f : Fin 3 → I ↦ (f 0 : ℝ)) hab
         simp [ι, q₀, q₁, q₂, q₃] at h0; done)
      | (exfalso; have h2 := congrArg (fun f : Fin 3 → I ↦ (f 2 : ℝ)) hab
         simp [ι, q₀, q₁, q₂, q₃] at h2)
  have hkl : P.probCurvature μ = ENNReal.ofReal (Real.log 2) := by
    rw [P.probCurvature_eq_klDiv_renorm μ]
    exact klDiv_fin4_two_vs_unif hι_inj (by rfl) hrenorm
  exact ⟨hkl, hkl ▸ ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two), hkl ▸ ENNReal.ofReal_ne_top⟩

/-- **Dependent zero-curvature witness** (`Section 11`):
for the partition `({0, 1}, {2})` of `Fin 3` and
$\mu = \frac{1}{2}\delta_{(0,0,0)} + \frac{1}{2}\delta_{(1,1,1)}$,
the joint distribution is strictly dependent (`μ ≠ P.indepMeasure μ`) yet lies inside
`P.InCombineRange`, with `P.probCurvature μ = 0` and all dependence carried by the skeleton term
$D_{\mathrm{KL}}(\Phi_2 \,\|\, \Phi_2^{\mathrm{ind}}) = \log 2$. -/
theorem exists_dependent_probCurvature_zero :
    ∃ (P : CoordPartition 3 2) (μ : ProbCube 3),
      (P.blockSize 0 = 2 ∧ P.blockSize 1 = 1) ∧
      μ ≠ P.indepMeasure μ ∧ P.InCombineRange μ ∧ P.probCurvature μ = 0 ∧
        klDiv (P.skeleton μ : Measure (Fin 2 → I)) (P.skeletonInd μ : Measure (Fin 2 → I)) =
          ENNReal.ofReal (Real.log 2) ∧
        0 < klDiv (μ : Measure (Fin 3 → I)) (P.indepMeasure μ : Measure (Fin 3 → I)) := by
  let P := twoBlockPartition
  let p₀ : Fin 3 → I := ![0, 0, 0]
  let p₁ : Fin 3 → I := ![1, 1, 1]
  let μ := twoDiracCube p₀ p₁
  refine ⟨P, μ, ⟨twoBlockPartition_blockSize_0, twoBlockPartition_blockSize_1⟩, ?_⟩
  have hbm0 := blockMeasure_twoDirac P p₀ p₁ 0
  have hbm1 := blockMeasure_twoDirac P p₀ p₁ 1
  have h0_le : P.blockProj 0 p₀ ≤ P.blockProj 0 p₁ :=
    (twoBlockPartition_blockProj_0_le_iff p₀ p₁).2 (by simp [p₀, p₁])
  have h0_nle : ¬ P.blockProj 0 p₁ ≤ P.blockProj 0 p₀ := fun h ↦ by
    have h0 := (twoBlockPartition_blockProj_0_le_iff p₁ p₀).1 h |>.1; simp [p₀, p₁] at h0
  have h1_le : P.blockProj 1 p₀ ≤ P.blockProj 1 p₁ :=
    (twoBlockPartition_blockProj_1_le_iff p₀ p₁).2 (by simp [p₀, p₁])
  have h1_nle : ¬ P.blockProj 1 p₁ ≤ P.blockProj 1 p₀ := by
    rw [twoBlockPartition_blockProj_1_le_iff]; simp [p₀, p₁]
  have hcdf0_0 := cdfSummary_two_dirac_half' _ hbm0 le_rfl h0_nle
  have hcdf0_1 := cdfSummary_two_dirac_one' _ hbm0 h0_le le_rfl
  have hcdf1_0 := cdfSummary_two_dirac_half' _ hbm1 le_rfl h1_nle
  have hcdf1_1 := cdfSummary_two_dirac_one' _ hbm1 h1_le le_rfl
  let t₀ := P.jointSummary μ p₀
  let t₁ := P.jointSummary μ p₁
  have ht0_eq : t₀ = ![halfI, halfI] := by
    funext j; fin_cases j
    · exact (P.jointSummary_apply μ p₀ 0).trans hcdf0_0
    · exact (P.jointSummary_apply μ p₀ 1).trans hcdf1_0
  have ht1_eq : t₁ = ![1, 1] := by
    funext j; fin_cases j
    · exact (P.jointSummary_apply μ p₁ 0).trans hcdf0_1
    · exact (P.jointSummary_apply μ p₁ 1).trans hcdf1_1
  have h_k0_half := condDistrib_two_dirac_cdf_ne _ hbm0 hcdf0_0 hcdf0_1 halfI_ne_one
  have h_k0_one :=
    condDistrib_two_dirac_cdf_ne _ (hbm0.trans (add_comm _ _)) hcdf0_1 hcdf0_0 halfI_ne_one.symm
  have h_k1_half := condDistrib_two_dirac_cdf_ne _ hbm1 hcdf1_0 hcdf1_1 halfI_ne_one
  have h_k1_one :=
    condDistrib_two_dirac_cdf_ne _ (hbm1.trans (add_comm _ _)) hcdf1_1 hcdf1_0 halfI_ne_one.symm
  have hker_t0 : P.indepCondKernel (P.blockMeasure μ) t₀ = Measure.dirac p₀ := by
    rw [CoordPartition.indepCondKernel_apply,
      measure_pi_fin2_dirac _ (P.piEquiv p₀)
        (by simpa only [CoordPartition.piEquiv_apply, show t₀ 0 = halfI by simp [ht0_eq]]
          using h_k0_half)
        (by simpa only [CoordPartition.piEquiv_apply, show t₀ 1 = halfI by simp [ht0_eq]]
          using h_k1_half),
      Measure.map_dirac' P.piEquiv.symm.measurable, P.piEquiv.symm_apply_apply]
  have hker_t1 : P.indepCondKernel (P.blockMeasure μ) t₁ = Measure.dirac p₁ := by
    rw [CoordPartition.indepCondKernel_apply,
      measure_pi_fin2_dirac _ (P.piEquiv p₁)
        (by simpa only [CoordPartition.piEquiv_apply, show t₁ 0 = 1 by simp [ht1_eq]]
          using h_k0_one)
        (by simpa only [CoordPartition.piEquiv_apply, show t₁ 1 = 1 by simp [ht1_eq]]
          using h_k1_one),
      Measure.map_dirac' P.piEquiv.symm.measurable, P.piEquiv.symm_apply_apply]
  have hrenorm_eq : P.renorm μ = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [renorm_twoDirac P p₀ p₁, hker_t0, hker_t1]; rfl
  have hin : P.InCombineRange μ := (P.inCombineRange_iff_renorm_eq μ).2 hrenorm_eq
  have hcurv : P.probCurvature μ = 0 := (P.probCurvature_eq_zero_iff_renorm_eq μ).2 hrenorm_eq
  have hsk : (P.skeleton μ : Measure (Fin 2 → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac t₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac t₁ := by
    rw [CoordPartition.toMeasure_skeleton]
    exact map_two_dirac' (P.measurable_jointSummary μ) _ _ p₀ p₁
  have hskInd : (P.skeletonInd μ : Measure (Fin 2 → I)) =
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac ![halfI, halfI] +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac ![halfI, 1] +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac ![1, halfI] +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac ![1, 1] := by
    rw [CoordPartition.toMeasure_skeletonInd]
    exact measure_pi_fin2_two_dirac_two_dirac _
      (by rw [hbm0, map_two_dirac' (measurable_cdfSummary _), hcdf0_0, hcdf0_1])
      (by rw [hbm1, map_two_dirac' (measurable_cdfSummary _), hcdf1_0, hcdf1_1])
  let ι : Fin 4 → (Fin 2 → I) := ![![halfI, halfI], ![halfI, 1], ![1, halfI], ![1, 1]]
  have hι_inj : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [ι, funext_iff, Fin.forall_fin_two, halfI_ne_one, halfI_ne_one.symm] at hab ⊢
  have hkl_sk : klDiv (P.skeleton μ : Measure (Fin 2 → I))
      (P.skeletonInd μ : Measure (Fin 2 → I)) = ENNReal.ofReal (Real.log 2) :=
    klDiv_fin4_two_vs_unif hι_inj (by rw [hsk, ht0_eq, ht1_eq]; rfl) hskInd
  have hkl_pos : 0 < klDiv (μ : Measure (Fin 3 → I)) (P.indepMeasure μ : Measure (Fin 3 → I)) := by
    rw [P.klDiv_indepMeasure_eq_add_probCurvature μ, hkl_sk, hcurv, add_zero]
    exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)
  have hne_ind : μ ≠ P.indepMeasure μ := fun heq ↦ by
    rw [← heq, klDiv_self] at hkl_pos; exact lt_irrefl _ hkl_pos
  exact ⟨hne_ind, hin, hcurv, hkl_sk, hkl_pos⟩

private theorem klDiv_fin2_dirac_vs_half {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {x₀ x₁ x : α} (hne : x₀ ≠ x₁) (hx : x = x₀ ∨ x = x₁) :
    klDiv (Measure.dirac x)
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac x₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₁) =
      ENNReal.ofReal (Real.log 2) := by
  let ι : Fin 2 → α := ![x₀, x₁]
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [ι, hne, hne.symm] at hab ⊢
  let ν₀ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1
  have : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, ENNReal.inv_two_add_inv_two]⟩
  have hν_map :
      ν₀.map ι = (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₁ := by
    simp [ν₀, map_two_dirac' (measurable_of_countable ι), ι]
  have hx_cases : ∃ i : Fin 2, ι i = x := by
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rcases hx_cases with ⟨i₀, rfl⟩
  rw [← Measure.map_dirac' (measurable_of_countable ι) i₀, ← hν_map, klDiv_map_injective hι,
    TauCeti.klDiv_eq_ofReal_sum_log_singleton (fun a ↦ by fin_cases a <;> simp [ν₀]),
    Fin.sum_univ_two]
  have hν_real : ∀ a : Fin 2, ν₀.real {a} = (1 / 2 : ℝ) := fun a ↦ by
    fin_cases a <;> simp [ν₀, measureReal_def, ENNReal.toReal_inv]
  rw [hν_real 0, hν_real 1,
    show (Measure.dirac i₀).real Set.univ = 1 by simp [measureReal_def],
    show ν₀.real Set.univ = 1 by simp [measureReal_def]]
  fin_cases i₀ <;> simp [measureReal_def]

/-- **Witness refuting the naive marginal-conditional KL sum** (contrast with Theorem 10.1 Part 1):
for `P = finest 2` and the independent product
$\mu = (\tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_1)^{\otimes 2}$,
$D_{\mathrm{KL}}(\mu \,\|\, \mu_0 \otimes \mu_1) = 0$,
$D_{\mathrm{KL}}(\Phi_2 \,\|\, \Phi_2^{\mathrm{ind}}) = 0$, and
$\mathcal{K}_{\mathcal{I}}(\mu) = 0$, whereas
$\sum_j \mathbb{E}_{t_j}[D_{\mathrm{KL}}(\mu_j(\cdot \mid t_j) \,\|\, \mu_j)] = 2 \log 2 > 0$.
Thus $\mathcal{K}_{\mathcal{I}}(\mu)$ in Theorem 10.1 (`klDiv_indepMeasure_eq_add_probCurvature`)
cannot be replaced by $\sum_j \mathbb{E}[D_{\mathrm{KL}}(\mu_j(\cdot \mid t_j) \,\|\, \mu_j)]$. -/
theorem exists_indep_klDiv_sum_marginal_cond_ne :
    ∃ (P : CoordPartition 2 2) (μ : ProbCube 2),
      klDiv (μ : Measure (Fin 2 → I)) (P.indepMeasure μ : Measure (Fin 2 → I)) = 0 ∧
      klDiv (P.skeleton μ : Measure (Fin 2 → I)) (P.skeletonInd μ : Measure (Fin 2 → I)) = 0 ∧
      P.probCurvature μ = 0 ∧
      (∑ j : Fin 2, ∫⁻ t,
        klDiv
          (condDistrib id (cdfSummary (P.blockMeasure μ j)) (P.blockMeasure μ j : Measure _) t)
          (P.blockMeasure μ j : Measure _)
        ∂((P.blockMeasure μ j : Measure _).map (cdfSummary (P.blockMeasure μ j)))) =
          2 * ENNReal.ofReal (Real.log 2) ∧
      0 < (∑ j : Fin 2, ∫⁻ t,
        klDiv
          (condDistrib id (cdfSummary (P.blockMeasure μ j)) (P.blockMeasure μ j : Measure _) t)
          (P.blockMeasure μ j : Measure _)
        ∂((P.blockMeasure μ j : Measure _).map (cdfSummary (P.blockMeasure μ j)))) := by
  let P := CoordPartition.finest 2
  let p₀ : Fin 2 → I := ![0, 0]
  let p₁ : Fin 2 → I := ![1, 1]
  let μ₀ := twoDiracCube p₀ p₁
  let μ := P.indepMeasure μ₀
  have hbm_eq : ∀ j : Fin 2, P.blockMeasure μ j = P.blockMeasure μ₀ j :=
    fun j ↦ P.blockMeasure_indepMeasure μ₀ j
  have hindep_eq : P.indepMeasure μ = μ := by
    rw [CoordPartition.indepMeasure_def,
      show P.blockMeasure μ = P.blockMeasure μ₀ from funext hbm_eq,
      ← CoordPartition.indepMeasure_def]
  have hkl_tot : klDiv (μ : Measure (Fin 2 → I)) (P.indepMeasure μ : Measure (Fin 2 → I)) = 0 := by
    rw [hindep_eq, klDiv_self]
  have hsk_eq : P.skeleton μ = P.skeletonInd μ := by
    simp only [μ, CoordPartition.skeleton_indepMeasure, CoordPartition.skeletonInd_indepMeasure]
  have hkl_sk :
      klDiv (P.skeleton μ : Measure (Fin 2 → I)) (P.skeletonInd μ : Measure (Fin 2 → I)) = 0 := by
    rw [hsk_eq, klDiv_self]
  have hcurv : P.probCurvature μ = 0 := P.probCurvature_indepMeasure μ₀
  have hterm : ∀ j : Fin 2,
      (∫⁻ t,
        klDiv
          (condDistrib id (cdfSummary (P.blockMeasure μ j)) (P.blockMeasure μ j : Measure _) t)
          (P.blockMeasure μ j : Measure _)
        ∂((P.blockMeasure μ j : Measure _).map (cdfSummary (P.blockMeasure μ j)))) =
        ENNReal.ofReal (Real.log 2) := fun j ↦ by
    rw [hbm_eq j]
    let νj := P.blockMeasure μ₀ j
    let v₀ := P.blockProj j p₀
    let v₁ := P.blockProj j p₁
    have hνj : (νj : Measure (Fin (P.blockSize j) → I)) =
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁ :=
      blockMeasure_twoDirac P p₀ p₁ j
    have hv₀_eq : v₀ = fun _ ↦ 0 := by
      ext r; fin_cases j <;> simp [v₀, P, p₀]
    have hv₁_eq : v₁ = fun _ ↦ 1 := by
      ext r; fin_cases j <;> simp [v₁, P, p₁]
    have hv_ne : v₀ ≠ v₁ := fun h ↦ by
      have hr := congrFun h ⟨0, P.blockSize_pos j⟩
      rw [hv₀_eq, hv₁_eq] at hr
      exact zero_ne_one hr
    have hv_le : v₀ ≤ v₁ := fun _ ↦ by rw [hv₀_eq, hv₁_eq]; exact unitInterval.nonneg _
    have hv_nle : ¬ v₁ ≤ v₀ := fun h ↦ by
      have hr := h ⟨0, P.blockSize_pos j⟩
      rw [hv₀_eq, hv₁_eq] at hr
      exact absurd (Subtype.coe_le_coe.2 hr) (by norm_num)
    have hcdf0 := cdfSummary_two_dirac_half' νj hνj le_rfl hv_nle
    have hcdf1 := cdfSummary_two_dirac_one' νj hνj hv_le le_rfl
    have hk_half := condDistrib_two_dirac_cdf_ne νj hνj hcdf0 hcdf1 halfI_ne_one
    have hk_one :=
      condDistrib_two_dirac_cdf_ne νj (hνj.trans (add_comm _ _)) hcdf1 hcdf0 halfI_ne_one.symm
    have hmap :
        ((νj : Measure (Fin (P.blockSize j) → I)).map (cdfSummary νj)) =
          (2 : ℝ≥0∞)⁻¹ • Measure.dirac halfI + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 := by
      rw [hνj, map_two_dirac' (measurable_cdfSummary νj), hcdf0, hcdf1]
    rw [hmap, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, hk_half, hk_one,
      hνj, klDiv_fin2_dirac_vs_half hv_ne (Or.inl rfl),
      klDiv_fin2_dirac_vs_half hv_ne (Or.inr rfl), ← add_smul,
      ENNReal.inv_two_add_inv_two, one_smul]
  have hsum :
      (∑ j : Fin 2, ∫⁻ t,
        klDiv
          (condDistrib id (cdfSummary (P.blockMeasure μ j)) (P.blockMeasure μ j : Measure _) t)
          (P.blockMeasure μ j : Measure _)
        ∂((P.blockMeasure μ j : Measure _).map (cdfSummary (P.blockMeasure μ j)))) =
        2 * ENNReal.ofReal (Real.log 2) := by
    rw [Fin.sum_univ_two, hterm 0, hterm 1, two_mul]
  have hpos :
      0 < (∑ j : Fin 2, ∫⁻ t,
        klDiv
          (condDistrib id (cdfSummary (P.blockMeasure μ j)) (P.blockMeasure μ j : Measure _) t)
          (P.blockMeasure μ j : Measure _)
        ∂((P.blockMeasure μ j : Measure _).map (cdfSummary (P.blockMeasure μ j)))) := by
    rw [hsum]
    exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne'
  exact ⟨P, μ, hkl_tot, hkl_sk, hcurv, hsum, hpos⟩

end CurvatureWitnesses

end Papers.arxiv_2610_15006
