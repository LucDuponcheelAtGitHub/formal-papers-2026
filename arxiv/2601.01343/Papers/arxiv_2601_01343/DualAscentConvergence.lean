module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2601_01343.LagrangeDuality

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Cone Projection (Lemma 3), Dual Ascent Convergence (Theorem 2), and Arzelà–Ascoli

Formalizes Section 2.3.3 (`main.tex:280–545`) of `arXiv:2601.01343v3`:

- **Cone projection `coneProj` and Lemma 3 (`\label{mx,lemma_mx}`, `main.tex:302–328`)**:
  `coneProjL2 u = u ⊔ 0` and `coneProj` onto `nonnegCone a b`, obtuse-angle variational inequality
  (both in `L²(a, b)` and for continuous functions on `[a, b]`), equality characterization when
  `0 ≤ u`, and identifications with `GameTheory.hilbertProjection`, `Optimization.metricProj`, and
  `TauCeti.proximalMap (Optimization.erealIndicator (nonnegCone a b))`.
- **Dual ascent step & proximal-gradient bridge (`(\ref{iteration})`, `main.tex:294–297`)**:
  `dualAscentPre`, `dualAscentStep`, `dualAscentSeq`, and exact equivalence with
  `TauCeti.proxGradStep` / `TauCeti.proxGradIter` on `-P.dualFun` with indicator
  `Optimization.erealIndicator (nonnegCone a b)` for equal stepsizes `θ = γ = η`.
- **Theorem 2 (`\label{grad,lambda_mu}`, `main.tex:330–545`)**:
  - `(\ref{judge})`, `(\ref{to_combine})`, `(\ref{monotonous})`, summable squared dual increments,
    and `‖z_{k+1} - z_k‖ → 0` for all `0 < θ, γ` with `max θ γ < 2 / L_G`.
  - Unconditional `O(1 / k)` dual gap comparison against every `w ∈ nonnegCone a b`
    (`(\ref{constrants})`) and **unconditional** convergence `G(z_k) → P.primalObj` at
    `P.primalMinimizer` for `0 < η ≤ 1 / L_G` (without requiring `P.dualOptSet.Nonempty`).
  - Under `P.dualOptSet.Nonempty`: Fejér monotonicity `(\ref{decreasing})`, Opial weak convergence
    `z_k ⇀ z* ∈ P.dualOptSet`, Cases I–IV (`⟪∇G(z*₁), z*₂ - z*₁⟫ = 0`, fixed-point invariance at
    optima), and Arzelà–Ascoli uniform convergence of equicontinuous dual iterates on `[a, b]`.

## Main declarations

* `Papers.arxiv_2601_01343.coneProjL2`, `Papers.arxiv_2601_01343.coneProj`,
  `Papers.arxiv_2601_01343.integral_sub_max_zero_mul_le_zero`: Lemma 3 projection operators and
  variational inequalities.
* `Papers.arxiv_2601_01343.VariationalBaseline.dualAscentStep`,
  `Papers.arxiv_2601_01343.VariationalBaseline.dualAscentSeq`: dual ascent algorithm.
* `Papers.arxiv_2601_01343.VariationalBaseline.dualFun_dualAscentStep_sub_ge`: sufficient ascent
  `(\ref{monotonous})` for general `(θ, γ)`.
* `Papers.arxiv_2601_01343.VariationalBaseline.dualFun_sub_dualAscentSeq_le`: unconditional
  `O(1 / k)` rate `(\ref{constrants})`.
* `Papers.arxiv_2601_01343.VariationalBaseline.tendsto_dualFun_dualAscentSeq`: unconditional
  convergence `G(z_k) → O(g*)`.
* `Papers.arxiv_2601_01343.VariationalBaseline.existsUnique_mem_dualOptSet_and_tendsto_weak`:
  Opial weak convergence `z_k ⇀ z* ∈ P.dualOptSet`.
* `Papers.arxiv_2601_01343.VariationalBaseline.exists_subseq_tendstoUniformly_dualAscentSeq`:
  Arzelà–Ascoli uniform convergence of equicontinuous iterates.

## Source correspondence

* `main.tex` (`arXiv:2601.01343v3`):
  * Eq. `(\ref{iteration})` (lines 292–299): `dualAscentStep`, `dualAscentSeq`.
  * Lemma 3 (`\label{mx,lemma_mx}`, lines 302–328): `integral_sub_max_zero_mul_le_zero`,
    `inner_sub_coneProjL2_le_zero`, `coneProj_eq_metricProj`.
  * Theorem 2 (`\label{grad,lambda_mu}`, lines 330–545): `inner_sub_dualAscentStep_le_zero`,
    `inner_dualGrad_dualAscentStep_sub_ge`, `dualFun_dualAscentStep_sub_ge`,
    `dualFun_sub_dualAscentSeq_le`, `tendsto_dualFun_dualAscentSeq`,
    `isFejerMonotone_dualAscentSeq`, `existsUnique_mem_dualOptSet_and_tendsto_weak`,
    `inner_dualGrad_dualOpt_eq_zero`, `dualAscentStep_eq_self_of_mem_dualOptSet`,
    `exists_subseq_tendstoUniformly_dualAscentSeq`.

## Formalization Notes

See `DualWeightedRepair` and `DualNonAttainment` for the unequal-stepsize (`θ ≠ γ`) Fejér
counterexample and weighted-norm repair, and for the boundary non-attainment counterexample where
`P.dualOptSet = ∅`. Here `(\ref{monotonous})` is proved for all `θ, γ > 0` via `max θ γ < 2 / L_G`,
and `G(z_k) → O(g*)` is proved unconditionally (without assuming `P.dualOptSet.Nonempty`) for
equal stepsizes `0 < η ≤ 1 / L_G`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_01343

/-! ### Nonnegative cone projection and Lemma 3 (`main.tex:302–328`) -/

section ConeProjection

/-- Nonnegative-cone projection `Π(u) = u ⊔ 0` in `L²(a, b)`. -/
def coneProjL2 {a b : ℝ} (u : L2Interval a b) : L2Interval a b :=
  u ⊔ 0

/-- Defining formula for `coneProjL2`. -/
theorem coneProjL2_def {a b : ℝ} (u : L2Interval a b) :
    coneProjL2 u = u ⊔ 0 :=
  rfl

/-- Almost everywhere on `(a, b)`, `coneProjL2 u` agrees with `x ↦ max (u x) 0`. -/
theorem coneProjL2_ae_eq_max {a b : ℝ} (u : L2Interval a b) :
    (coneProjL2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ max (u x) 0 := by
  filter_upwards [Lp.coeFn_sup u 0, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x h1 h2
  rw [coneProjL2_def, h1, Pi.sup_apply, h2, Pi.zero_apply]

/-- Nonnegativity `0 ≤ coneProjL2 u` in `L²(a, b)`. -/
theorem coneProjL2_nonneg {a b : ℝ} (u : L2Interval a b) : 0 ≤ coneProjL2 u :=
  le_sup_right

/-- Idempotence of `coneProjL2` on nonnegative `u ∈ L²(a, b)`. -/
theorem coneProjL2_eq_self {a b : ℝ} {u : L2Interval a b} (hu : 0 ≤ u) :
    coneProjL2 u = u :=
  sup_eq_left.2 hu

/-- **Lemma 3 on `L²(a, b)` (`(\ref{mx})`, `main.tex:305`)**: for every `u ∈ L²(a, b)` and every
`w ≥ 0` in `L²(a, b)`, `⟪u - coneProjL2 u, w - coneProjL2 u⟫ ≤ 0`. -/
theorem inner_sub_coneProjL2_le_zero {a b : ℝ} (u : L2Interval a b) {w : L2Interval a b}
    (hw : 0 ≤ w) :
    ⟪u - coneProjL2 u, w - coneProjL2 u⟫ ≤ 0 := by
  rw [L2.inner_def]
  refine integral_nonpos_of_ae ?_
  filter_upwards [Lp.coeFn_sub u (coneProjL2 u), Lp.coeFn_sub w (coneProjL2 u),
    coneProjL2_ae_eq_max u, (Lp.coeFn_nonneg w).2 hw] with x hx1 hx2 hmax hwx
  rw [RCLike.inner_apply, conj_trivial, hx1, hx2, Pi.sub_apply, Pi.sub_apply, hmax]
  rcases le_or_gt (u x) 0 with hu | hu
  · simp only [max_eq_right hu, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hwx hu
  · simp only [max_eq_left hu.le, sub_self, mul_zero, Pi.zero_apply, le_refl]

/-- Equality case of Lemma 3 (`main.tex:327`): when `0 ≤ u`, `coneProjL2 u = u` and the inner
product vanishes. -/
theorem inner_sub_coneProjL2_eq_zero {a b : ℝ} {u : L2Interval a b} (hu : 0 ≤ u)
    (w : L2Interval a b) :
    ⟪u - coneProjL2 u, w - coneProjL2 u⟫ = 0 := by
  rw [coneProjL2_eq_self hu, sub_self, inner_zero_left]

/-- **Lemma 3 on continuous functions (`\ref{mx}`, `main.tex:302–328`)**: for `a ≤ b` and
continuous `m, M` on `[a, b]` with `M ≥ 0`, `∫ x in a..b, (m x - max 0 (m x)) * (M x - max 0 (m x))
≤ 0`, matching `(\ref{int})` (`main.tex:314–326`), and equals `0` whenever `m ≥ 0` on `[a, b]`. -/
theorem integral_sub_max_zero_mul_le_zero {a b : ℝ} (hab : a ≤ b) {m M : ℝ → ℝ}
    (hm : ContinuousOn m (Icc a b)) (hM : ContinuousOn M (Icc a b))
    (hM_nn : ∀ x ∈ Icc a b, 0 ≤ M x) :
    (∫ x in a..b, (m x - max 0 (m x)) * (M x - max 0 (m x)) ≤ 0) ∧
      ((∀ x ∈ Icc a b, 0 ≤ m x) →
        ∫ x in a..b, (m x - max 0 (m x)) * (M x - max 0 (m x)) = 0) := by
  let pm : ℝ → ℝ := fun x ↦ max 0 (m x)
  have hpm : ContinuousOn pm (Icc a b) := ContinuousOn.sup continuousOn_const hm
  have hint : IntervalIntegrable (fun x ↦ (m x - pm x) * (M x - pm x)) volume a b :=
    ((hm.sub hpm).mul (hM.sub hpm)).intervalIntegrable_of_Icc hab
  refine ⟨?_, fun hm_nn ↦ ?_⟩
  · have hle : ∫ x in a..b, (m x - pm x) * (M x - pm x) ≤ ∫ _ in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun x hx ↦ ?_
      have hid : (m x - pm x) * (M x - pm x) =
          (m x - pm x) * M x - (m x - pm x) * pm x := by ring
      rw [hid]
      rcases le_or_gt (m x) 0 with hmx | hmx
      · have hpx : pm x = 0 := max_eq_left hmx
        rw [hpx, sub_zero, mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hmx (hM_nn x hx)
      · have hpx : pm x = m x := max_eq_right hmx.le
        rw [hpx, sub_self, zero_mul, zero_mul, sub_self]
    simpa only [intervalIntegral.integral_zero] using hle
  · have heq : EqOn (fun x ↦ (m x - pm x) * (M x - pm x)) (fun _ ↦ 0) (Icc a b) :=
      fun x hx ↦ by
        simp [pm, max_eq_right (hm_nn x hx)]
    rw [intervalIntegral.integral_congr (fun x hx ↦ heq (by simpa [uIcc_of_le hab] using hx))]
    simp

/-- Product cone projection `coneProj (λ, μ) = (coneProjL2 λ, coneProjL2 μ)` onto
`nonnegCone a b`. -/
def coneProj {a b : ℝ} (z : DualSpace a b) : DualSpace a b :=
  dualMk (coneProjL2 (WithLp.ofLp z).1) (coneProjL2 (WithLp.ofLp z).2)

/-- Defining formula for `coneProj`. -/
theorem coneProj_def {a b : ℝ} (z : DualSpace a b) :
    coneProj z = dualMk (coneProjL2 (WithLp.ofLp z).1) (coneProjL2 (WithLp.ofLp z).2) :=
  rfl

/-- Membership `coneProj z ∈ nonnegCone a b`. -/
theorem coneProj_mem_nonnegCone {a b : ℝ} (z : DualSpace a b) :
    coneProj z ∈ nonnegCone a b :=
  ⟨coneProjL2_nonneg _, coneProjL2_nonneg _⟩

/-- Fixed-point property `coneProj z = z` when `z ∈ nonnegCone a b`. -/
theorem coneProj_eq_self {a b : ℝ} {z : DualSpace a b} (hz : z ∈ nonnegCone a b) :
    coneProj z = z := by
  apply (WithLp.equiv 2 (L2Interval a b × L2Interval a b)).injective
  rw [coneProj, WithLp.equiv_apply, ofLp_dualMk]
  exact Prod.ext (coneProjL2_eq_self hz.1) (coneProjL2_eq_self hz.2)

/-- Variational inequality characterizing `coneProj` on `nonnegCone a b`. -/
theorem inner_sub_coneProj_le_zero {a b : ℝ} (z : DualSpace a b) {w : DualSpace a b}
    (hw : w ∈ nonnegCone a b) :
    ⟪z - coneProj z, w - coneProj z⟫ ≤ 0 := by
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, coneProj, ofLp_dualMk]
  exact add_nonpos (inner_sub_coneProjL2_le_zero _ hw.1) (inner_sub_coneProjL2_le_zero _ hw.2)

/-- Identification of `coneProj` with `GameTheory.hilbertProjection` onto `nonnegCone a b`. -/
theorem coneProj_eq_hilbertProjection {a b : ℝ} (z : DualSpace a b) :
    coneProj z = GameTheory.hilbertProjection (nonnegCone a b) (nonempty_nonnegCone a b)
      (isComplete_nonnegCone a b) (convex_nonnegCone a b) z :=
  (GameTheory.eq_hilbertProjection_iff (nonempty_nonnegCone a b) (isComplete_nonnegCone a b)
    (convex_nonnegCone a b)).2 ⟨coneProj_mem_nonnegCone z, fun _ hy ↦
      inner_sub_coneProj_le_zero z hy⟩

/-- Identification of `coneProj` with `Optimization.metricProj (nonnegCone a b)`. -/
theorem coneProj_eq_metricProj {a b : ℝ} (z : DualSpace a b) :
    coneProj z = Optimization.metricProj (nonnegCone a b) z := by
  rw [coneProj_eq_hilbertProjection, Optimization.metricProj_eq_hilbertProjection
    (nonempty_nonnegCone a b) (isClosed_nonnegCone a b) (convex_nonnegCone a b)]

lemma isProper_erealIndicator_nonnegCone (a b : ℝ) :
    TauCeti.IsProper (Optimization.erealIndicator (nonnegCone a b)) :=
  TauCeti.isProper_iff.2 ⟨fun x ↦ Optimization.erealIndicator_ne_bot _ x, 0, by simp⟩

lemma lowerSemicontinuous_erealIndicator_nonnegCone (a b : ℝ) :
    LowerSemicontinuous (Optimization.erealIndicator (nonnegCone a b)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  induction r using EReal.rec with
  | bot =>
    have hemp : Optimization.erealIndicator (nonnegCone a b) ⁻¹' Iic ⊥ = ∅ := by
      ext x; simp
    rw [hemp]; exact isClosed_empty
  | top =>
    have huniv : Optimization.erealIndicator (nonnegCone a b) ⁻¹' Iic ⊤ = univ := by
      ext x; simp
    rw [huniv]; exact isClosed_univ
  | coe r =>
    by_cases hr : 0 ≤ r
    · have heq : Optimization.erealIndicator (nonnegCone a b) ⁻¹' Iic (r : EReal) =
          nonnegCone a b := by
        ext x
        by_cases hx : x ∈ nonnegCone a b <;> simp [hx, hr]
      rw [heq]; exact isClosed_nonnegCone a b
    · have heq : Optimization.erealIndicator (nonnegCone a b) ⁻¹' Iic (r : EReal) = ∅ := by
        ext x
        by_cases hx : x ∈ nonnegCone a b <;> simp [hx, hr]
      rw [heq]; exact isClosed_empty

lemma convex_epigraph_erealIndicator_nonnegCone (a b : ℝ) :
    Convex ℝ {p : DualSpace a b × ℝ |
      Optimization.erealIndicator (nonnegCone a b) p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ s t hs ht hst
  change Optimization.erealIndicator (nonnegCone a b) p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change Optimization.erealIndicator (nonnegCone a b) p₂.1 ≤ (p₂.2 : EReal) at hp₂
  have hp1_mem : p₁.1 ∈ nonnegCone a b := by
    by_contra hnot
    rw [Optimization.erealIndicator_of_notMem hnot] at hp₁
    exact not_le_of_gt (EReal.coe_lt_top p₁.2) hp₁
  have hp2_mem : p₂.1 ∈ nonnegCone a b := by
    by_contra hnot
    rw [Optimization.erealIndicator_of_notMem hnot] at hp₂
    exact not_le_of_gt (EReal.coe_lt_top p₂.2) hp₂
  rw [Optimization.erealIndicator_of_mem hp1_mem, EReal.coe_nonneg] at hp₁
  rw [Optimization.erealIndicator_of_mem hp2_mem, EReal.coe_nonneg] at hp₂
  have hmem : s • p₁.1 + t • p₂.1 ∈ nonnegCone a b :=
    convex_nonnegCone a b hp1_mem hp2_mem hs ht hst
  change Optimization.erealIndicator (nonnegCone a b) (s • p₁.1 + t • p₂.1) ≤
    ((s * p₁.2 + t * p₂.2 : ℝ) : EReal)
  rw [Optimization.erealIndicator_of_mem hmem, EReal.coe_nonneg]
  exact add_nonneg (mul_nonneg hs hp₁) (mul_nonneg ht hp₂)

/-- Identification of `coneProj` with the Hilbert proximal operator of the indicator
`Optimization.erealIndicator (nonnegCone a b)` for every `0 < η : ℝ≥0`. -/
theorem coneProj_eq_proximalMap_erealIndicator {a b : ℝ} {η : ℝ≥0} (hη : 0 < η)
    (z : DualSpace a b) :
    coneProj z = TauCeti.proximalMap (Optimization.erealIndicator (nonnegCone a b)) η z := by
  have hη' : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      (isProper_erealIndicator_nonnegCone a b)
      (convex_epigraph_erealIndicator_nonnegCone a b)
      (lowerSemicontinuous_erealIndicator_nonnegCone a b) hη,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (isProper_erealIndicator_nonnegCone a b)
      (convex_epigraph_erealIndicator_nonnegCone a b) hη,
    ← Optimization.erealSubdifferential_def,
    Optimization.erealSubdifferential_erealIndicator_eq_normalCone,
    Optimization.mem_normalCone_iff]
  refine ⟨coneProj_mem_nonnegCone z, fun w hw ↦ ?_⟩
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hη'.le) (inner_sub_coneProj_le_zero z hw)

end ConeProjection

namespace VariationalBaseline

/-! ### Dual ascent algorithm, proximal-gradient bridge, and Theorem 2 (`main.tex:330–545`) -/

section DualAscent

variable {a b : ℝ} (P : VariationalBaseline a b)

/-- Pre-projection dual gradient ascent update `(λ + θ (g(λ, μ) - f), μ - γ g(λ, μ))`. -/
def dualAscentPre (θ γ : ℝ) (z : DualSpace a b) : DualSpace a b :=
  dualMk
    ((WithLp.ofLp z).1 + θ • (h2ValL a b (P.dualSubproblemSol z) - P.f))
    ((WithLp.ofLp z).2 + γ • (-(h2ValL a b (P.dualSubproblemSol z))))

/-- Defining formula for `dualAscentPre`. -/
theorem dualAscentPre_def (θ γ : ℝ) (z : DualSpace a b) :
    P.dualAscentPre θ γ z =
      dualMk
        ((WithLp.ofLp z).1 + θ • (h2ValL a b (P.dualSubproblemSol z) - P.f))
        ((WithLp.ofLp z).2 + γ • (-(h2ValL a b (P.dualSubproblemSol z)))) :=
  rfl

/-- Projected dual ascent step `(\ref{iteration})` (`main.tex:294–297`, `Alg. 1` lines 10–11):
`λ⁺ = max(0, λ + θ (g(λ, μ) - f))`, `μ⁺ = max(0, μ - γ g(λ, μ))`. -/
def dualAscentStep (θ γ : ℝ) (z : DualSpace a b) : DualSpace a b :=
  coneProj (P.dualAscentPre θ γ z)

/-- Defining formula for `dualAscentStep`. -/
theorem dualAscentStep_def (θ γ : ℝ) (z : DualSpace a b) :
    P.dualAscentStep θ γ z = coneProj (P.dualAscentPre θ γ z) :=
  rfl

/-- Every iterate produced by `P.dualAscentStep θ γ` lies in `nonnegCone a b`. -/
theorem dualAscentStep_mem_nonnegCone (θ γ : ℝ) (z : DualSpace a b) :
    P.dualAscentStep θ γ z ∈ nonnegCone a b :=
  coneProj_mem_nonnegCone _

/-- For equal stepsizes `θ = γ = η`, `P.dualAscentStep η η z` coincides with
`TauCeti.proxGradStep (-P.dualGrad) (Optimization.erealIndicator (nonnegCone a b)) η z`. -/
theorem dualAscentStep_eq_proxGradStep {η : ℝ≥0} (hη : 0 < η) (z : DualSpace a b) :
    P.dualAscentStep η η z =
      TauCeti.proxGradStep (-P.dualGrad) (Optimization.erealIndicator (nonnegCone a b)) η z := by
  rw [P.dualAscentStep_def, TauCeti.proxGradStep_def, Pi.neg_apply, smul_neg, sub_neg_eq_add,
    ← coneProj_eq_proximalMap_erealIndicator hη]
  congr 1

/-- Dual ascent sequence generated by Algorithm 1 from initial point `z₀`. -/
def dualAscentSeq (θ γ : ℝ) (z₀ : DualSpace a b) (k : ℕ) : DualSpace a b :=
  match k with
  | 0 => z₀
  | m + 1 => P.dualAscentStep θ γ (dualAscentSeq θ γ z₀ m)

/-- Initial iterate `dualAscentSeq θ γ z₀ 0 = z₀`. -/
@[simp, grind =]
theorem dualAscentSeq_zero (θ γ : ℝ) (z₀ : DualSpace a b) :
    P.dualAscentSeq θ γ z₀ 0 = z₀ :=
  rfl

/-- Successor step `dualAscentSeq θ γ z₀ (k + 1) = dualAscentStep θ γ (dualAscentSeq ... k)`. -/
@[simp, grind =]
theorem dualAscentSeq_succ (θ γ : ℝ) (z₀ : DualSpace a b) (k : ℕ) :
    P.dualAscentSeq θ γ z₀ (k + 1) = P.dualAscentStep θ γ (P.dualAscentSeq θ γ z₀ k) :=
  rfl

/-- Every iterate `P.dualAscentSeq θ γ z₀ k` with `1 ≤ k` belongs to `nonnegCone a b`. -/
theorem dualAscentSeq_mem_nonnegCone (θ γ : ℝ) (z₀ : DualSpace a b) {k : ℕ} (hk : 1 ≤ k) :
    P.dualAscentSeq θ γ z₀ k ∈ nonnegCone a b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact P.dualAscentStep_mem_nonnegCone θ γ _

/-- For `z₀ ∈ nonnegCone a b`, all iterates `P.dualAscentSeq θ γ z₀ k` remain in `nonnegCone`. -/
theorem dualAscentSeq_mem_nonnegCone_of_mem {θ γ : ℝ} {z₀ : DualSpace a b}
    (hz₀ : z₀ ∈ nonnegCone a b) (k : ℕ) :
    P.dualAscentSeq θ γ z₀ k ∈ nonnegCone a b := by
  cases k with
  | zero => exact hz₀
  | succ m => exact P.dualAscentStep_mem_nonnegCone θ γ _

/-- For equal stepsizes `θ = γ = η`, `P.dualAscentSeq η η z₀` coincides with
`TauCeti.proxGradIter (-P.dualGrad) (Optimization.erealIndicator (nonnegCone a b)) η z₀`. -/
theorem dualAscentSeq_eq_proxGradIter {η : ℝ≥0} (hη : 0 < η) (z₀ : DualSpace a b) (k : ℕ) :
    P.dualAscentSeq η η z₀ k =
      TauCeti.proxGradIter (-P.dualGrad) (Optimization.erealIndicator (nonnegCone a b))
        η z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dualAscentSeq_succ, TauCeti.proxGradIter_succ, ih, P.dualAscentStep_eq_proxGradStep hη]

/-- **Eq. `(\ref{judge})` (`main.tex:352–360`)**: for `z ∈ nonnegCone a b` and any `θ, γ : ℝ`,
`⟪dualAscentPre θ γ z - dualAscentStep θ γ z, z - dualAscentStep θ γ z⟫ ≤ 0`. -/
theorem inner_sub_dualAscentStep_le_zero (θ γ : ℝ) {z : DualSpace a b}
    (hz : z ∈ nonnegCone a b) :
    ⟪P.dualAscentPre θ γ z - P.dualAscentStep θ γ z, z - P.dualAscentStep θ γ z⟫ ≤ 0 :=
  inner_sub_coneProj_le_zero (P.dualAscentPre θ γ z) hz

/-- **Eq. `(\ref{to_combine})` (`main.tex:363–374`)** for arbitrary positive stepsizes `θ, γ > 0`:
`θ⁻¹ ‖Δλ‖² + γ⁻¹ ‖Δμ‖² ≤ ⟪∇G(z), z⁺ - z⟫` and `(max θ γ)⁻¹ ‖z⁺ - z‖² ≤ ⟪∇G(z), z⁺ - z⟫`. -/
theorem inner_dualGrad_dualAscentStep_sub_ge {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {z : DualSpace a b} (hz : z ∈ nonnegCone a b) :
    let z' := P.dualAscentStep θ γ z
    θ⁻¹ * ‖(WithLp.ofLp (z' - z)).1‖ ^ 2 + γ⁻¹ * ‖(WithLp.ofLp (z' - z)).2‖ ^ 2 ≤
        ⟪P.dualGrad z, z' - z⟫ ∧
      (max θ γ)⁻¹ * ‖z' - z‖ ^ 2 ≤ ⟪P.dualGrad z, z' - z⟫ := by
  intro z'
  rw [mem_nonnegCone_iff] at hz
  set zPre := P.dualAscentPre θ γ z
  have h1 : ⟪(WithLp.ofLp zPre).1 - (WithLp.ofLp z').1,
      (WithLp.ofLp z).1 - (WithLp.ofLp z').1⟫ ≤ 0 :=
    inner_sub_coneProjL2_le_zero (WithLp.ofLp zPre).1 hz.1
  have h2 : ⟪(WithLp.ofLp zPre).2 - (WithLp.ofLp z').2,
      (WithLp.ofLp z).2 - (WithLp.ofLp z').2⟫ ≤ 0 :=
    inner_sub_coneProjL2_le_zero (WithLp.ofLp zPre).2 hz.2
  have hp1 : (WithLp.ofLp zPre).1 - (WithLp.ofLp z').1 =
      -((WithLp.ofLp (z' - z)).1) + θ • (WithLp.ofLp (P.dualGrad z)).1 := by
    simp only [zPre, dualAscentPre, P.dualGrad_def, ofLp_dualMk, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      Prod.fst_sub]
    abel
  have hp2 : (WithLp.ofLp zPre).2 - (WithLp.ofLp z').2 =
      -((WithLp.ofLp (z' - z)).2) + γ • (WithLp.ofLp (P.dualGrad z)).2 := by
    simp only [zPre, dualAscentPre, P.dualGrad_def, ofLp_dualMk, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      Prod.snd_sub]
    abel
  have hr1 : (WithLp.ofLp z).1 - (WithLp.ofLp z').1 = -((WithLp.ofLp (z' - z)).1) := by
    simp only [WithLp.ofLp_sub, Prod.fst_sub]; abel
  have hr2 : (WithLp.ofLp z).2 - (WithLp.ofLp z').2 = -((WithLp.ofLp (z' - z)).2) := by
    simp only [WithLp.ofLp_sub, Prod.snd_sub]; abel
  rw [hp1, hr1, inner_add_left, inner_neg_left, inner_neg_right, inner_neg_right, neg_neg,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
  rw [hp2, hr2, inner_add_left, inner_neg_left, inner_neg_right, inner_neg_right, neg_neg,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
  have hc1 : θ⁻¹ * ‖(WithLp.ofLp (z' - z)).1‖ ^ 2 ≤
      ⟪(WithLp.ofLp (P.dualGrad z)).1, (WithLp.ofLp (z' - z)).1⟫ := by
    rw [inv_mul_le_iff₀ hθ]
    linarith
  have hc2 : γ⁻¹ * ‖(WithLp.ofLp (z' - z)).2‖ ^ 2 ≤
      ⟪(WithLp.ofLp (P.dualGrad z)).2, (WithLp.ofLp (z' - z)).2⟫ := by
    rw [inv_mul_le_iff₀ hγ]
    linarith
  have hcomb : θ⁻¹ * ‖(WithLp.ofLp (z' - z)).1‖ ^ 2 +
      γ⁻¹ * ‖(WithLp.ofLp (z' - z)).2‖ ^ 2 ≤ ⟪P.dualGrad z, z' - z⟫ := by
    rw [WithLp.prod_inner_apply]
    linarith
  have hmax : 0 < max θ γ := lt_max_of_lt_left hθ
  have hi1 : (max θ γ)⁻¹ ≤ θ⁻¹ := inv_anti₀ hθ (le_max_left θ γ)
  have hi2 : (max θ γ)⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ (le_max_right θ γ)
  have hnorm_sq : ‖z' - z‖ ^ 2 =
      ‖(WithLp.ofLp (z' - z)).1‖ ^ 2 + ‖(WithLp.ofLp (z' - z)).2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hlow : (max θ γ)⁻¹ * ‖z' - z‖ ^ 2 ≤
      θ⁻¹ * ‖(WithLp.ofLp (z' - z)).1‖ ^ 2 + γ⁻¹ * ‖(WithLp.ofLp (z' - z)).2‖ ^ 2 := by
    rw [hnorm_sq, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hi1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hi2 (sq_nonneg _))
  exact ⟨hcomb, hlow.trans hcomb⟩

/-- **Eq. `(\ref{monotonous})` (`main.tex:400–406`)**: for arbitrary positive stepsizes `θ, γ > 0`
and `z ∈ nonnegCone a b`,
`((max θ γ)⁻¹ - P.dualSmoothnessConst / 2) * ‖dualAscentStep θ γ z - z‖² ≤ G(z⁺) - G(z)`. -/
theorem dualFun_dualAscentStep_sub_ge {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {z : DualSpace a b} (hz : z ∈ nonnegCone a b) :
    ((max θ γ)⁻¹ - P.dualSmoothnessConst / 2) * ‖P.dualAscentStep θ γ z - z‖ ^ 2 ≤
      P.dualFun (P.dualAscentStep θ γ z) - P.dualFun z := by
  set z' := P.dualAscentStep θ γ z
  have hid := P.dualFun_sub_sub_inner_dualGrad z z'
  have hcurv := P.curvatureBilin_dualSubproblemSol_sub_le z z'
  rw [norm_sub_rev z z'] at hcurv
  have hgrad := (P.inner_dualGrad_dualAscentStep_sub_ge hθ hγ hz).2
  linarith

/-- For arbitrary positive stepsizes `(θ, γ)` satisfying `max θ γ < 2 / P.dualSmoothnessConst`,
dual objective values increase monotonically (`1 ≤ k`), the squared step increments are summable,
and `‖z_{k+1} - z_k‖ → 0` (`main.tex:407`). -/
theorem dualFun_monotone_and_summable_step_sq {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    (hstep : max θ γ < 2 / P.dualSmoothnessConst) (z₀ : DualSpace a b) :
    (∀ k ≥ 1, P.dualFun (P.dualAscentSeq θ γ z₀ k) ≤
        P.dualFun (P.dualAscentSeq θ γ z₀ (k + 1))) ∧
      Summable (fun k ↦ ‖P.dualAscentSeq θ γ z₀ (k + 1) - P.dualAscentSeq θ γ z₀ k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖P.dualAscentSeq θ γ z₀ (k + 1) - P.dualAscentSeq θ γ z₀ k‖)
        atTop (𝓝 0) := by
  set L := P.dualSmoothnessConst
  have hL : 0 < L := P.dualSmoothnessConst_pos
  have hmax : 0 < max θ γ := lt_max_of_lt_left hθ
  set c : ℝ := (max θ γ)⁻¹ - L / 2
  have hc_pos : 0 < c := by
    have hlt : L / 2 < (max θ γ)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hmax]
      linarith [show 2 / L = (L / 2)⁻¹ by ring]
    exact sub_pos.2 hlt
  have hmono : ∀ k ≥ 1,
      c * ‖P.dualAscentSeq θ γ z₀ (k + 1) - P.dualAscentSeq θ γ z₀ k‖ ^ 2 ≤
        P.dualFun (P.dualAscentSeq θ γ z₀ (k + 1)) -
          P.dualFun (P.dualAscentSeq θ γ z₀ k) := fun k hk ↦ by
    rw [dualAscentSeq_succ]
    exact P.dualFun_dualAscentStep_sub_ge hθ hγ (P.dualAscentSeq_mem_nonnegCone θ γ z₀ hk)
  have hinc : ∀ k ≥ 1,
      P.dualFun (P.dualAscentSeq θ γ z₀ k) ≤ P.dualFun (P.dualAscentSeq θ γ z₀ (k + 1)) := by
    intro k hk
    have h0 := hmono k hk
    have hnn : 0 ≤ c * ‖P.dualAscentSeq θ γ z₀ (k + 1) - P.dualAscentSeq θ γ z₀ k‖ ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    linarith
  have hsum_shift :
      Summable (fun m ↦
        ‖P.dualAscentSeq θ γ z₀ (m + 2) - P.dualAscentSeq θ γ z₀ (m + 1)‖ ^ 2) := by
    have hsum_c : Summable (fun m ↦
        c * ‖P.dualAscentSeq θ γ z₀ (m + 2) - P.dualAscentSeq θ γ z₀ (m + 1)‖ ^ 2) := by
      refine summable_of_sum_range_le
        (fun m ↦ mul_nonneg hc_pos.le (sq_nonneg _))
        (c := P.primalObj P.primalMinimizer - P.dualFun (P.dualAscentSeq θ γ z₀ 1)) fun N ↦ ?_
      have htel : (∑ m ∈ Finset.range N,
          c * ‖P.dualAscentSeq θ γ z₀ (m + 2) - P.dualAscentSeq θ γ z₀ (m + 1)‖ ^ 2) ≤
          ∑ m ∈ Finset.range N,
            (P.dualFun (P.dualAscentSeq θ γ z₀ (m + 2)) -
              P.dualFun (P.dualAscentSeq θ γ z₀ (m + 1))) :=
        Finset.sum_le_sum fun m _ ↦ hmono (m + 1) (by omega)
      have hsum_eq : (∑ m ∈ Finset.range N,
          (P.dualFun (P.dualAscentSeq θ γ z₀ (m + 2)) -
            P.dualFun (P.dualAscentSeq θ γ z₀ (m + 1)))) =
          P.dualFun (P.dualAscentSeq θ γ z₀ (N + 1)) -
            P.dualFun (P.dualAscentSeq θ γ z₀ 1) :=
        Finset.sum_range_sub (fun m ↦ P.dualFun (P.dualAscentSeq θ γ z₀ (m + 1))) N
      have hbd := P.dualFun_le_primalMinimizer
        (P.dualAscentSeq_mem_nonnegCone θ γ z₀ (k := N + 1) (by omega))
      linarith
    simpa [inv_mul_cancel_left₀ hc_pos.ne'] using hsum_c.mul_left c⁻¹
  have hsum :
      Summable (fun k ↦ ‖P.dualAscentSeq θ γ z₀ (k + 1) - P.dualAscentSeq θ γ z₀ k‖ ^ 2) :=
    (summable_nat_add_iff 1).1 hsum_shift
  have htend0 :
      Tendsto (fun k ↦ ‖P.dualAscentSeq θ γ z₀ (k + 1) - P.dualAscentSeq θ γ z₀ k‖)
        atTop (𝓝 0) := by
    have hsq0 :
        Tendsto (fun k ↦
          ‖P.dualAscentSeq θ γ z₀ (k + 1) - P.dualAscentSeq θ γ z₀ k‖ ^ 2) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact ⟨hinc, hsum, htend0⟩

private lemma compositeObj_neg_dualFun_eq {z : DualSpace a b} (hz : z ∈ nonnegCone a b) :
    TauCeti.compositeObj (-P.dualFun) (Optimization.erealIndicator (nonnegCone a b)) z =
      -P.dualFun z := by
  rw [TauCeti.compositeObj_def, Optimization.erealIndicator_of_mem hz, EReal.toReal_zero, add_zero,
    Pi.neg_apply]

/-- **Equal-stepsize three-point descent (`(\ref{to_sum})`, `main.tex:460–475`)**: for
`0 < η ≤ 1 / L_G` and any `w ∈ nonnegCone a b`,
`2 * η * (P.dualFun w - P.dualFun (P.dualAscentStep η η z)) ≤ ‖z - w‖² - ‖z⁺ - w‖²`. -/
theorem two_mul_dualFun_sub_step_le {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / P.dualSmoothnessConst)
    (z : DualSpace a b) {w : DualSpace a b} (hw : w ∈ nonnegCone a b) :
    2 * η * (P.dualFun w - P.dualFun (P.dualAscentStep η η z)) ≤
      ‖z - w‖ ^ 2 - ‖P.dualAscentStep η η z - w‖ ^ 2 := by
  let ηNN : ℝ≥0 := ⟨η, hη.le⟩
  have hηNN : 0 < ηNN := hη
  have hcoe : (ηNN : ℝ) = η := rfl
  have hγL : (ηNN : ℝ) * P.dualSmoothnessConst ≤ 1 := by
    rw [hcoe]
    exact (le_div_iff₀ P.dualSmoothnessConst_pos).1 (by simpa [one_div] using hηL)
  have hf_conv : ∀ x y : DualSpace a b,
      (-P.dualFun) x + ⟪(-P.dualGrad) x, y - x⟫ ≤ (-P.dualFun) y := by
    intro x y
    simp only [Pi.neg_apply, inner_neg_left]
    linarith [P.dualFun_le_add_inner_dualGrad x y]
  have h3 := TauCeti.two_mul_compositeObj_proxGradStep_sub_le
    (isProper_erealIndicator_nonnegCone a b)
    (lowerSemicontinuous_erealIndicator_nonnegCone a b)
    (convex_epigraph_erealIndicator_nonnegCone a b)
    hηNN
    P.hasLipschitzGrad_neg_dualFun.apply_le_add_inner_add_div_norm_sq
    hf_conv
    hγL
    z
    (by simp [hw] : Optimization.erealIndicator (nonnegCone a b) w ≠ ⊤)
  rw [← P.dualAscentStep_eq_proxGradStep hηNN z, hcoe,
    P.compositeObj_neg_dualFun_eq (P.dualAscentStep_mem_nonnegCone η η z),
    P.compositeObj_neg_dualFun_eq hw] at h3
  linarith

/-- **Eq. `(\ref{constrants})` (`main.tex:495–502`) — unconditional `O(1 / k)` dual rate**: for
equal stepsizes `0 < η ≤ 1 / L_G`, ANY `w ∈ nonnegCone a b`, ANY initial `z₀ : DualSpace a b`, and
all `1 ≤ k`,
`P.dualFun w - P.dualFun (P.dualAscentSeq η η z₀ k) ≤ ‖z₀ - w‖² / (2 * η * k)`. -/
theorem dualFun_sub_dualAscentSeq_le {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / P.dualSmoothnessConst)
    (z₀ : DualSpace a b) {w : DualSpace a b} (hw : w ∈ nonnegCone a b) {k : ℕ} (hk : 1 ≤ k) :
    P.dualFun w - P.dualFun (P.dualAscentSeq η η z₀ k) ≤
        (‖z₀ - w‖ ^ 2 - ‖P.dualAscentSeq η η z₀ k - w‖ ^ 2) / (2 * η * k) ∧
      P.dualFun w - P.dualFun (P.dualAscentSeq η η z₀ k) ≤ ‖z₀ - w‖ ^ 2 / (2 * η * k) := by
  let ηNN : ℝ≥0 := ⟨η, hη.le⟩
  have hηNN : 0 < ηNN := hη
  have hcoe : (ηNN : ℝ) = η := rfl
  have hγL : (ηNN : ℝ) * P.dualSmoothnessConst ≤ 1 := by
    rw [hcoe]
    exact (le_div_iff₀ P.dualSmoothnessConst_pos).1 (by simpa [one_div] using hηL)
  have hf_conv : ∀ x y : DualSpace a b,
      (-P.dualFun) x + ⟪(-P.dualGrad) x, y - x⟫ ≤ (-P.dualFun) y := by
    intro x y
    simp only [Pi.neg_apply, inner_neg_left]
    linarith [P.dualFun_le_add_inner_dualGrad x y]
  have hrate1 := TauCeti.compositeObj_proxGradIter_sub_le_sub_div
    (isProper_erealIndicator_nonnegCone a b)
    (lowerSemicontinuous_erealIndicator_nonnegCone a b)
    (convex_epigraph_erealIndicator_nonnegCone a b)
    hηNN
    P.hasLipschitzGrad_neg_dualFun.apply_le_add_inner_add_div_norm_sq
    hf_conv
    hγL
    z₀
    (by simp [hw] : Optimization.erealIndicator (nonnegCone a b) w ≠ ⊤)
    hk
  rw [← P.dualAscentSeq_eq_proxGradIter hηNN z₀ k, hcoe,
    P.compositeObj_neg_dualFun_eq (P.dualAscentSeq_mem_nonnegCone η η z₀ hk),
    P.compositeObj_neg_dualFun_eq hw] at hrate1
  have hrate1' : P.dualFun w - P.dualFun (P.dualAscentSeq η η z₀ k) ≤
      (‖z₀ - w‖ ^ 2 - ‖P.dualAscentSeq η η z₀ k - w‖ ^ 2) / (2 * η * k) := by
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have hrate2 : P.dualFun w - P.dualFun (P.dualAscentSeq η η z₀ k) ≤
      ‖z₀ - w‖ ^ 2 / (2 * η * k) :=
    hrate1'.trans (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity))
  exact ⟨hrate1', hrate2⟩

/-- **Unconditional dual objective convergence (`Theorem 2`, Case II generalized)**: for equal
stepsizes `0 < η ≤ 1 / L_G` and ANY `z₀ : DualSpace a b`, `G(z_k)` converges unconditionally to
`P.primalObj P.primalMinimizer` without assuming existence of a dual maximizer. -/
theorem tendsto_dualFun_dualAscentSeq {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / P.dualSmoothnessConst) (z₀ : DualSpace a b) :
    Tendsto (fun k ↦ P.dualFun (P.dualAscentSeq η η z₀ k)) atTop
      (𝓝 (P.primalObj P.primalMinimizer)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨hbdd, hsup⟩ := P.strongDuality_dualFun
  have hne : (P.dualFun '' nonnegCone a b).Nonempty := ⟨_, ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩⟩
  have hlt : P.primalObj P.primalMinimizer - ε / 2 < sSup (P.dualFun '' nonnegCone a b) := by
    rw [hsup]
    linarith
  obtain ⟨_, ⟨w, hw, rfl⟩, hw_gt⟩ := exists_lt_of_lt_csSup hne hlt
  obtain ⟨K, hK⟩ := exists_nat_gt (‖z₀ - w‖ ^ 2 / (η * ε))
  refine ⟨max 1 K, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 K).trans hk
  have hkK : (K : ℝ) ≤ k := Nat.cast_le.2 ((le_max_right 1 K).trans hk)
  have hupper : P.dualFun (P.dualAscentSeq η η z₀ k) ≤ P.primalObj P.primalMinimizer :=
    P.dualFun_le_primalMinimizer (P.dualAscentSeq_mem_nonnegCone η η z₀ hk1)
  have hrate := (P.dualFun_sub_dualAscentSeq_le hη hηL z₀ hw hk1).2
  have hk_pos : (0 : ℝ) < k := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  have h2ηk : ‖z₀ - w‖ ^ 2 / (2 * η * k) < ε / 2 := by
    have hk_gt : ‖z₀ - w‖ ^ 2 / (η * ε) < k := lt_of_lt_of_le hK hkK
    have hηε : 0 < η * ε := mul_pos hη hε
    have hmul : ‖z₀ - w‖ ^ 2 < k * (η * ε) := (div_lt_iff₀ hηε).1 hk_gt
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith, by linarith⟩

/-! ### Dual optimal set, Fejér monotonicity, Cases I–IV, and Opial weak convergence -/

/-- Set of dual maximizers `{z* ∈ nonnegCone a b | ∀ w ∈ nonnegCone a b, G(w) ≤ G(z*)}`. -/
def dualOptSet : Set (DualSpace a b) :=
  {z ∈ nonnegCone a b | ∀ w ∈ nonnegCone a b, P.dualFun w ≤ P.dualFun z}

/-- Characterization of `dualOptSet` via zero duality gap `G(z) = O(g*)`. -/
@[simp, grind =]
theorem mem_dualOptSet_iff {z : DualSpace a b} :
    z ∈ P.dualOptSet ↔ z ∈ nonnegCone a b ∧ P.dualFun z = P.primalObj P.primalMinimizer := by
  obtain ⟨hbdd, hsup⟩ := P.strongDuality_dualFun
  refine ⟨fun ⟨hz, hmax⟩ ↦ ⟨hz, le_antisymm (P.dualFun_le_primalMinimizer hz) ?_⟩,
    fun ⟨hz, heq⟩ ↦ ⟨hz, fun w hw ↦ heq ▸ P.dualFun_le_primalMinimizer hw⟩⟩
  rw [← hsup]
  exact csSup_le ⟨_, ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hmax w hw)

/-- Convexity of `P.dualOptSet`. -/
theorem convex_dualOptSet : Convex ℝ P.dualOptSet := by
  intro z₁ hz₁ z₂ hz₂ s t hs ht hst
  rw [mem_dualOptSet_iff] at hz₁ hz₂ ⊢
  refine ⟨convex_nonnegCone a b hz₁.1 hz₂.1 hs ht hst, le_antisymm
    (P.dualFun_le_primalMinimizer (convex_nonnegCone a b hz₁.1 hz₂.1 hs ht hst)) ?_⟩
  have hconc := P.concaveOn_dualFun.2 (mem_univ z₁) (mem_univ z₂) hs ht hst
  simp only [smul_eq_mul] at hconc
  rw [hz₁.2, hz₂.2] at hconc
  have hcomb : s * P.primalObj P.primalMinimizer + t * P.primalObj P.primalMinimizer =
      P.primalObj P.primalMinimizer := by
    linear_combination P.primalObj P.primalMinimizer * hst
  linarith

/-- Norm-closedness of `P.dualOptSet`. -/
theorem isClosed_dualOptSet : IsClosed P.dualOptSet := by
  have heq : P.dualOptSet =
      nonnegCone a b ∩ P.dualFun ⁻¹' {P.primalObj P.primalMinimizer} := by
    ext z
    simp [mem_dualOptSet_iff]
  rw [heq]
  have hcont : Continuous P.dualFun := by
    have h := P.hasLipschitzGrad_neg_dualFun.continuous
    simpa only [neg_neg] using h.neg
  exact (isClosed_nonnegCone a b).inter (isClosed_singleton.preimage hcont)

/-- **Eq. `(\ref{decreasing})` (`main.tex:505–517`)**: for equal stepsizes `0 < η ≤ 1 / L_G`,
`P.dualAscentSeq η η z₀` is Fejér monotone (`Metric.IsFejerMonotone`) and quasi-Fejér monotone
with respect to `P.dualOptSet`. -/
theorem isFejerMonotone_dualAscentSeq {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / P.dualSmoothnessConst) (z₀ : DualSpace a b) :
    Metric.IsFejerMonotone P.dualOptSet (P.dualAscentSeq η η z₀) ∧
      Optimization.IsQuasiFejerMonotone P.dualOptSet (P.dualAscentSeq η η z₀) := by
  have hfejer : Metric.IsFejerMonotone P.dualOptSet (P.dualAscentSeq η η z₀) := by
    intro z hz k
    rw [mem_dualOptSet_iff] at hz
    rw [dualAscentSeq_succ]
    have h3 := P.two_mul_dualFun_sub_step_le hη hηL (P.dualAscentSeq η η z₀ k) hz.1
    have hgap : P.dualFun (P.dualAscentStep η η (P.dualAscentSeq η η z₀ k)) ≤ P.dualFun z := by
      rw [hz.2]
      exact P.dualFun_le_primalMinimizer (P.dualAscentStep_mem_nonnegCone η η _)
    have hnonneg : 0 ≤ 2 * η * (P.dualFun z -
        P.dualFun (P.dualAscentStep η η (P.dualAscentSeq η η z₀ k))) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hgap)
    have hsq : ‖P.dualAscentStep η η (P.dualAscentSeq η η z₀ k) - z‖ ^ 2 ≤
        ‖P.dualAscentSeq η η z₀ k - z‖ ^ 2 := by linarith
    rw [dist_eq_norm, dist_eq_norm]
    exact abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _) |>.2
  exact ⟨hfejer, Optimization.isQuasiFejerMonotone_of_isFejerMonotone hfejer⟩

/-- Every weak sequential cluster point of `P.dualAscentSeq η η z₀` (`0 < η ≤ 1 / L_G`) belongs
to `P.dualOptSet`. -/
theorem weakSeqClusterSet_dualAscentSeq_subset {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / P.dualSmoothnessConst) (z₀ : DualSpace a b) :
    Optimization.weakSeqClusterSet (P.dualAscentSeq η η z₀) ⊆ P.dualOptSet := by
  intro y hy
  rw [← Optimization.weakSeqClusterSet_shift (P.dualAscentSeq η η z₀) 1,
    Optimization.mem_weakSeqClusterSet_iff] at hy
  obtain ⟨φ, hφ, hlim⟩ := hy
  have hy_cone : y ∈ nonnegCone a b := by
    have hwsc : TauCeti.IsWeakSeqClosed (nonnegCone a b) :=
      (isClosed_nonnegCone a b).isWeakSeqClosed_of_convex (convex_nonnegCone a b)
    exact (TauCeti.isWeakSeqClosed_iff.1 hwsc)
      (fun k ↦ P.dualAscentSeq_mem_nonnegCone η η z₀ (by omega)) hlim
  have hneg_cont : Continuous (-P.dualFun) := P.hasLipschitzGrad_neg_dualFun.continuous
  have hneg_conv : ConvexOn ℝ univ (-P.dualFun) := by
    refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
    have hc := P.concaveOn_dualFun.2 (mem_univ u) (mem_univ v) hs ht hst
    simp only [Pi.neg_apply, smul_eq_mul] at hc ⊢
    linarith
  have htend_obj : Tendsto (fun k ↦ (-P.dualFun) (P.dualAscentSeq η η z₀ (φ k + 1))) atTop
      (𝓝 (-(P.primalObj P.primalMinimizer))) :=
    ((P.tendsto_dualFun_dualAscentSeq hη hηL z₀).comp
      (tendsto_add_atTop_nat 1 |>.comp hφ.tendsto_atTop)).neg
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun k ↦ (-P.dualFun) (P.dualAscentSeq η η z₀ (φ k + 1))) :=
    htend_obj.isCoboundedUnder_ge
  have hlsc := hneg_conv.le_liminf_of_tendsto_toWeakSpace isClosed_univ
    (hneg_cont.lowerSemicontinuous.lowerSemicontinuousOn univ) (mem_univ y)
    (fun k ↦ mem_univ _) hlim hcobdd
  rw [htend_obj.liminf_eq] at hlsc
  rw [mem_dualOptSet_iff]
  refine ⟨hy_cone, le_antisymm (P.dualFun_le_primalMinimizer hy_cone) ?_⟩
  simp only [Pi.neg_apply] at hlsc
  linarith

/-- **Theorem 2 (`\ref{lambda_mu}`, `main.tex:330–545`) — Opial weak convergence**: when
`P.dualOptSet.Nonempty` and `0 < η ≤ 1 / L_G`, `P.dualAscentSeq η η z₀` converges weakly in
`DualSpace a b = L²(a, b) × L²(a, b)` to a unique dual optimum `z* ∈ P.dualOptSet` (covering
Cases I, III, IV). -/
theorem existsUnique_mem_dualOptSet_and_tendsto_weak {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / P.dualSmoothnessConst) (hne : P.dualOptSet.Nonempty) (z₀ : DualSpace a b) :
    ∃! zStar : DualSpace a b, zStar ∈ P.dualOptSet ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (DualSpace a b) (P.dualAscentSeq η η z₀ k)) atTop
        (𝓝 (toWeakSpace ℝ (DualSpace a b) zStar)) :=
  Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub hne
    (fun _ hz ↦ let ⟨l, _, hl⟩ :=
      (P.isFejerMonotone_dualAscentSeq hη hηL z₀).2.exists_tendsto_norm_sub hz; ⟨l, hl⟩)
    (P.weakSeqClusterSet_dualAscentSeq_subset hη hηL z₀)

/-- First-order variational inequality at any dual optimum `z* ∈ P.dualOptSet`:
`∀ w ∈ nonnegCone a b, ⟪P.dualGrad z*, w - z*⟫ ≤ 0`. -/
theorem inner_dualGrad_sub_le_zero_of_mem_dualOptSet {zStar : DualSpace a b}
    (hz : zStar ∈ P.dualOptSet) {w : DualSpace a b} (hw : w ∈ nonnegCone a b) :
    ⟪P.dualGrad zStar, w - zStar⟫ ≤ 0 := by
  have hle : ∀ t ∈ Ioc (0 : ℝ) 1,
      ⟪P.dualGrad zStar, w - zStar⟫ ≤ (P.dualSmoothnessConst / 2) * t * ‖w - zStar‖ ^ 2 := by
    intro t ht
    have hmem : (1 - t) • zStar + t • w ∈ nonnegCone a b :=
      convex_nonnegCone a b (P.mem_dualOptSet_iff.1 hz).1 hw (sub_nonneg.2 ht.2) ht.1.le
        (sub_add_cancel 1 t)
    have hmax : P.dualFun ((1 - t) • zStar + t • w) ≤ P.dualFun zStar := hz.2 _ hmem
    have hstep : (1 - t) • zStar + t • w - zStar = t • (w - zStar) := by module
    have hquad := P.curvatureBilin_dualSubproblemSol_sub_le zStar ((1 - t) • zStar + t • w)
    have hid := P.dualFun_sub_sub_inner_dualGrad zStar ((1 - t) • zStar + t • w)
    rw [hstep, real_inner_smul_right] at hid
    rw [norm_sub_rev zStar ((1 - t) • zStar + t • w), hstep, norm_smul,
      Real.norm_of_nonneg ht.1.le, mul_pow] at hquad
    have hineq : t * ⟪P.dualGrad zStar, w - zStar⟫ ≤
        P.dualSmoothnessConst / 2 * (t ^ 2 * ‖w - zStar‖ ^ 2) := by linarith
    have hineq' : t * ⟪P.dualGrad zStar, w - zStar⟫ ≤
        t * ((P.dualSmoothnessConst / 2) * t * ‖w - zStar‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hineq' ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (P.dualSmoothnessConst / 2) * t * ‖w - zStar‖ ^ 2)
      (𝓝[>] 0) (𝓝 ((P.dualSmoothnessConst / 2) * 0 * ‖w - zStar‖ ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪P.dualGrad zStar, w - zStar⟫ ≤ (P.dualSmoothnessConst / 2) * t * ‖w - zStar‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hle t ⟨ht.1, ht.2.le⟩
  simpa using ge_of_tendsto hlim hev

/-- **Case IV orthogonality (`main.tex:537–540`)**: for any two dual optima
`z*₁, z*₂ ∈ P.dualOptSet`, `⟪P.dualGrad z*₁, z*₂ - z*₁⟫ = 0`. -/
theorem inner_dualGrad_dualOpt_eq_zero {z₁ z₂ : DualSpace a b}
    (hz₁ : z₁ ∈ P.dualOptSet) (hz₂ : z₂ ∈ P.dualOptSet) :
    ⟪P.dualGrad z₁, z₂ - z₁⟫ = 0 := by
  have hle := P.inner_dualGrad_sub_le_zero_of_mem_dualOptSet hz₁ (P.mem_dualOptSet_iff.1 hz₂).1
  have hge := P.dualFun_le_add_inner_dualGrad z₁ z₂
  rw [(P.mem_dualOptSet_iff.1 hz₁).2, (P.mem_dualOptSet_iff.1 hz₂).2] at hge
  linarith

/-- **Cases III & IV fixed-point invariance (`main.tex:524, 542`)**: every dual optimum
`z* ∈ P.dualOptSet` is fixed by `P.dualAscentStep θ γ` for ALL `0 ≤ θ, γ`. -/
theorem dualAscentStep_eq_self_of_mem_dualOptSet {θ γ : ℝ} (hθ : 0 ≤ θ) (hγ : 0 ≤ γ)
    {zStar : DualSpace a b} (hz : zStar ∈ P.dualOptSet) :
    P.dualAscentStep θ γ zStar = zStar := by
  have hz_cone := (P.mem_dualOptSet_iff.1 hz).1
  have h1 : ∀ u : L2Interval a b, 0 ≤ u →
      ⟪(WithLp.ofLp (P.dualAscentPre θ γ zStar)).1 - (WithLp.ofLp zStar).1,
        u - (WithLp.ofLp zStar).1⟫ ≤ 0 := by
    intro u hu
    have hw : dualMk u (WithLp.ofLp zStar).2 ∈ nonnegCone a b := ⟨hu, hz_cone.2⟩
    have hvi := P.inner_dualGrad_sub_le_zero_of_mem_dualOptSet hz hw
    rw [WithLp.prod_inner_apply] at hvi
    simp only [ofLp_dualMk, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_self,
      inner_zero_right, add_zero] at hvi
    have hdiff : (WithLp.ofLp (P.dualAscentPre θ γ zStar)).1 - (WithLp.ofLp zStar).1 =
        θ • (WithLp.ofLp (P.dualGrad zStar)).1 := by
      simp only [dualAscentPre, P.dualGrad_def, ofLp_dualMk, WithLp.ofLp_toLp]
      abel
    rw [hdiff, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hθ hvi
  have h2 : ∀ v : L2Interval a b, 0 ≤ v →
      ⟪(WithLp.ofLp (P.dualAscentPre θ γ zStar)).2 - (WithLp.ofLp zStar).2,
        v - (WithLp.ofLp zStar).2⟫ ≤ 0 := by
    intro v hv
    have hw : dualMk (WithLp.ofLp zStar).1 v ∈ nonnegCone a b := ⟨hz_cone.1, hv⟩
    have hvi := P.inner_dualGrad_sub_le_zero_of_mem_dualOptSet hz hw
    rw [WithLp.prod_inner_apply] at hvi
    simp only [ofLp_dualMk, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, sub_self,
      inner_zero_right, zero_add] at hvi
    have hdiff : (WithLp.ofLp (P.dualAscentPre θ γ zStar)).2 - (WithLp.ofLp zStar).2 =
        γ • (WithLp.ofLp (P.dualGrad zStar)).2 := by
      simp only [dualAscentPre, P.dualGrad_def, ofLp_dualMk, WithLp.ofLp_toLp]
      abel
    rw [hdiff, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hγ hvi
  have hall : ∀ w ∈ nonnegCone a b, ⟪P.dualAscentPre θ γ zStar - zStar, w - zStar⟫ ≤ 0 := by
    intro w hw
    rw [WithLp.prod_inner_apply]
    exact add_nonpos (h1 _ hw.1) (h2 _ hw.2)
  have hproj : zStar = coneProj (P.dualAscentPre θ γ zStar) := by
    rw [coneProj_eq_hilbertProjection]
    exact (GameTheory.eq_hilbertProjection_iff (nonempty_nonnegCone a b)
      (isComplete_nonnegCone a b) (convex_nonnegCone a b)).2 ⟨hz_cone, hall⟩
  exact hproj.symm

end DualAscent

/-! ### Arzelà–Ascoli uniform subsequence convergence (`main.tex:331, 518–519`) -/

section ArzelaAscoliConvergence

variable {a b : ℝ} (P : VariationalBaseline a b)

private lemma pointwise_bounded_of_equicontinuous_l2_bounded {a b : ℝ} (hab : a < b)
    (u : ℕ → C(Icc a b, ℝ)) (uL2 : ℕ → L2Interval a b)
    (hae : ∀ k, (uL2 k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ u k (projIcc a b hab.le t))
    (hequi : Equicontinuous fun k ↦ ⇑(u k)) {R : ℝ} (hR : ∀ k, ‖uL2 k‖ ≤ R) :
    ∀ x : Icc a b, ∃ B : ℝ, ∀ k, |u k x| ≤ B := by
  intro x
  have hev := hequi x {p : ℝ × ℝ | dist p.1 p.2 < 1} (Metric.dist_mem_uniformity zero_lt_one)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let r : ℝ := min ((b - a) / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by positivity)
  have hsubint : ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧
      ∀ t ∈ Ioo c d, |t - x.1| < δ := by
    by_cases hx_mid : x.1 ≤ (a + b) / 2
    · refine ⟨x.1, x.1 + r, by linarith, fun t ht ↦ ⟨x.2.1.trans_lt ht.1, ?_⟩, fun t ht ↦ ?_⟩
      · have hxr : x.1 + r ≤ (a + b) / 2 + (b - a) / 2 :=
          add_le_add hx_mid (min_le_left _ _)
        linarith [ht.2]
      · rw [abs_lt]
        have hrδ : r ≤ δ / 2 := min_le_right _ _
        refine ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · refine ⟨x.1 - r, x.1, by linarith, fun t ht ↦ ⟨?_, ht.2.trans_le x.2.2⟩, fun t ht ↦ ?_⟩
      · have hxr : (a + b) / 2 - (b - a) / 2 ≤ x.1 - r :=
          sub_le_sub (le_of_not_ge hx_mid) (min_le_left _ _)
        linarith [ht.1]
      · rw [abs_lt]
        have hrδ : r ≤ δ / 2 := min_le_right _ _
        refine ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨c, d, hcd, hsub_oo, hdist⟩ := hsubint
  let len : ℝ := d - c
  have hlen_pos : 0 < len := sub_pos.2 hcd
  refine ⟨Real.sqrt len⁻¹ * R + 1, fun k ↦ ?_⟩
  have hint_uk : IntervalIntegrable (fun t ↦ |u k (projIcc a b hab.le t)|) volume c d := by
    have hcont : Continuous (fun t ↦ |u k (projIcc a b hab.le t)|) :=
      ((u k).continuous.comp continuous_projIcc).abs
    exact hcont.intervalIntegrable c d
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ |u k x| - 1) volume c d :=
    intervalIntegrable_const
  have hpt : ∀ t ∈ Ioo c d, |u k x| - 1 ≤ |u k (projIcc a b hab.le t)| := by
    intro t ht
    have ht_oo : t ∈ Ioo a b := hsub_oo ht
    have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht_oo
    have hpt_eq : projIcc a b hab.le t = ⟨t, ht_cc⟩ := projIcc_of_mem hab.le ht_cc
    have hdist_lt : dist (⟨t, ht_cc⟩ : Icc a b) x < δ := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using hdist t ht
    have huv := hδ (y := ⟨t, ht_cc⟩) hdist_lt k
    simp only [mem_ofPred_eq] at huv
    rw [hpt_eq]
    have hdiff : |u k x - u k ⟨t, ht_cc⟩| < 1 := by
      simpa only [Real.dist_eq] using huv
    have htri : |u k x| ≤ |u k ⟨t, ht_cc⟩| + |u k x - u k ⟨t, ht_cc⟩| := by
      calc |u k x| = |u k ⟨t, ht_cc⟩ + (u k x - u k ⟨t, ht_cc⟩)| := by ring_nf
        _ ≤ |u k ⟨t, ht_cc⟩| + |u k x - u k ⟨t, ht_cc⟩| := abs_add_le _ _
    linarith
  have hmono_int : ∫ _ in c..d, (|u k x| - 1) ≤ ∫ t in c..d, |u k (projIcc a b hab.le t)| := by
    rw [intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_of_le hcd.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_mono_ae (hint_const.1.mono_set Ioo_subset_Ioc_self)
      (hint_uk.1.mono_set Ioo_subset_Ioc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hpt t ht
  have hleft : ∫ _ in c..d, (|u k x| - 1) = len * (|u k x| - 1) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hcs : ∫ t in c..d, |u k (projIcc a b hab.le t)| ≤ Real.sqrt len * ‖uL2 k‖ := by
    have hae_sub : (fun t ↦ |u k (projIcc a b hab.le t)|) =ᵐ[volume.restrict (Ioo c d)]
        fun t ↦ ‖uL2 k t‖ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oo (hae k)] with t ht
      rw [ht, Real.norm_eq_abs]
    have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo c d)) :=
      memLp_const (1 : ℝ)
    have h2_mem : MemLp (fun t ↦ ‖uL2 k t‖) 2 (volume.restrict (Ioo c d)) :=
      (Lp.memLp (uL2 k)).norm.mono_measure (Measure.restrict_mono hsub_oo le_rfl)
    let f₁ : Lp ℝ 2 (volume.restrict (Ioo c d)) := h1_mem.toLp _
    let f₂ : Lp ℝ 2 (volume.restrict (Ioo c d)) := h2_mem.toLp _
    have hcs_l2 : ⟪f₁, f₂⟫ ≤ ‖f₁‖ * ‖f₂‖ := (le_abs_self _).trans (abs_real_inner_le_norm f₁ f₂)
    have hinner_eq : ⟪f₁, f₂⟫ = ∫ t in c..d, |u k (projIcc a b hab.le t)| := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [h1_mem.coeFn_toLp, h2_mem.coeFn_toLp, hae_sub] with t ht1 ht2 hsub
      rw [RCLike.inner_apply, conj_trivial, ht1, ht2, mul_one, hsub]
    have hf1_norm : ‖f₁‖ = Real.sqrt len := by
      have hsq : ‖f₁‖ ^ 2 = len := by
        rw [← Lp.integral_norm_sq_eq_norm_sq f₁]
        have hc : ∫ t in Ioo c d, ‖f₁ t‖ ^ 2 = ∫ _ in Ioo c d, (1 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [h1_mem.coeFn_toLp] with t ht1
          rw [ht1, norm_one, one_pow]
        rw [hc]
        simp [len, hcd.le]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hf2_norm : ‖f₂‖ ≤ ‖uL2 k‖ := by
      have hsq : ‖f₂‖ ^ 2 ≤ ‖uL2 k‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq f₂, ← Lp.integral_norm_sq_eq_norm_sq (uL2 k)]
        have hc : ∫ t in Ioo c d, ‖f₂ t‖ ^ 2 = ∫ t in Ioo c d, ‖uL2 k t‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [h2_mem.coeFn_toLp] with t ht2
          rw [ht2, norm_norm]
        rw [hc]
        refine setIntegral_mono_set ((Lp.memLp (uL2 k)).norm.integrable_sq)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (ae_of_all _ fun _ h ↦ hsub_oo h)
      nlinarith [norm_nonneg f₂, norm_nonneg (uL2 k)]
    calc ∫ t in c..d, |u k (projIcc a b hab.le t)| = ⟪f₁, f₂⟫ := hinner_eq.symm
      _ ≤ ‖f₁‖ * ‖f₂‖ := hcs_l2
      _ ≤ Real.sqrt len * ‖uL2 k‖ := by
          rw [hf1_norm]
          exact mul_le_mul_of_nonneg_left hf2_norm (Real.sqrt_nonneg _)
  have hcomb : len * (|u k x| - 1) ≤ Real.sqrt len * R :=
    hleft ▸ hmono_int.trans (hcs.trans (mul_le_mul_of_nonneg_left (hR k) (Real.sqrt_nonneg _)))
  have hdiv : |u k x| - 1 ≤ Real.sqrt len⁻¹ * R := by
    have h1 : |u k x| - 1 ≤ (Real.sqrt len * R) / len := (le_div_iff₀ hlen_pos).2 (by linarith)
    have heq : (Real.sqrt len * R) / len = Real.sqrt len⁻¹ * R := by
      have hs : Real.sqrt len * Real.sqrt len = len := Real.mul_self_sqrt hlen_pos.le
      have hs_ne : Real.sqrt len ≠ 0 := (Real.sqrt_pos.2 hlen_pos).ne'
      calc (Real.sqrt len * R) / len
          = (Real.sqrt len * R) / (Real.sqrt len * Real.sqrt len) := by rw [hs]
        _ = (Real.sqrt len)⁻¹ * R := by field_simp [hs_ne]
        _ = Real.sqrt len⁻¹ * R := by rw [Real.sqrt_inv]
    linarith
  linarith

private lemma l2_tendsto_of_tendstoUniformly_Icc {a b : ℝ} (hab : a < b)
    (u : ℕ → C(Icc a b, ℝ)) (uL2 : ℕ → L2Interval a b) (g : C(Icc a b, ℝ))
    (gL2 : L2Interval a b)
    (hae : ∀ k, (uL2 k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ u k (projIcc a b hab.le t))
    (hgae : (gL2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ g (projIcc a b hab.le t))
    (hunif : TendstoUniformly (fun k ↦ ⇑(u k)) (⇑g) atTop) :
    Tendsto uL2 atTop (𝓝 gL2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba : 0 < b - a := sub_pos.2 hab
  set δ : ℝ := ε / (Real.sqrt (b - a) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hunif' := Metric.tendstoUniformly_iff.1 hunif δ hδ
  rw [eventually_atTop] at hunif'
  obtain ⟨N, hN⟩ := hunif'
  refine ⟨N, fun k hk ↦ ?_⟩
  have hpt : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖(uL2 k - gL2) t‖ ≤ δ := by
    filter_upwards [Lp.coeFn_sub (uL2 k) gL2, hae k, hgae] with t hsub hu1 hg1
    rw [hsub, Pi.sub_apply, hu1, hg1, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
    exact (hN k hk (projIcc a b hab.le t)).le
  have hint_sq : Integrable (fun _ : ℝ ↦ δ ^ 2) (volume.restrict (Ioo a b)) :=
    integrableOn_const (by simp)
  have hnorm_sq : ‖uL2 k - gL2‖ ^ 2 ≤ (b - a) * δ ^ 2 := by
    have hsq := Lp.integral_norm_sq_eq_norm_sq (uL2 k - gL2)
    have hle : ∫ t in Ioo a b, ‖(uL2 k - gL2) t‖ ^ 2 ≤ ∫ _ in Ioo a b, δ ^ 2 := by
      refine integral_mono_ae ((Lp.memLp (uL2 k - gL2)).norm.integrable_sq) hint_sq ?_
      filter_upwards [hpt] with t ht
      exact pow_le_pow_left₀ (norm_nonneg _) ht 2
    have hconst : ∫ _ in Ioo a b, δ ^ 2 = (b - a) * δ ^ 2 := by
      simp [hab.le]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hba.le, Real.sqrt_sq hδ.le] at hsqrt
  have hlt : Real.sqrt (b - a) * δ < ε := by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (b - a)]
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hsqrt hlt

/-- Two continuous functions on `[a, b]` (`a < b`) whose `projIcc` extensions agree almost
everywhere on `(a, b)` are equal everywhere on `[a, b]`. -/
theorem continuousMap_eq_of_ae_eq_Ioo {a b : ℝ} (hab : a < b) {g₁ g₂ : C(Icc a b, ℝ)}
    (hae : (fun t ↦ g₁ (projIcc a b hab.le t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ g₂ (projIcc a b hab.le t)) :
    g₁ = g₂ := by
  ext x
  by_contra hne
  let φ₁ : ℝ → ℝ := fun t ↦ g₁ (projIcc a b hab.le t)
  let φ₂ : ℝ → ℝ := fun t ↦ g₂ (projIcc a b hab.le t)
  have hcont1 : Continuous φ₁ := g₁.continuous.comp continuous_projIcc
  have hcont2 : Continuous φ₂ := g₂.continuous.comp continuous_projIcc
  have hopen : IsOpen (Ioo a b ∩ {t | φ₁ t ≠ φ₂ t}) :=
    isOpen_Ioo.inter (isClosed_eq hcont1 hcont2).isOpen_compl
  have hne_set : (Ioo a b ∩ {t | φ₁ t ≠ φ₂ t}).Nonempty := by
    have hφx : φ₁ x.1 ≠ φ₂ x.1 := by
      simpa only [φ₁, φ₂, projIcc_of_mem hab.le x.2] using hne
    have hopen_ne : IsOpen {t | φ₁ t ≠ φ₂ t} := (isClosed_eq hcont1 hcont2).isOpen_compl
    have hnhds : {t | φ₁ t ≠ φ₂ t} ∈ 𝓝 x.1 := hopen_ne.mem_nhds hφx
    have hx_clo : x.1 ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]; exact x.2
    obtain ⟨t, ht_ne, ht_oo⟩ := mem_closure_iff_nhds.1 hx_clo _ hnhds
    exact ⟨t, ht_oo, ht_ne⟩
  have hpos : 0 < volume (Ioo a b ∩ {t | φ₁ t ≠ φ₂ t}) := hopen.measure_pos volume hne_set
  have hzero : volume (Ioo a b ∩ {t | φ₁ t ≠ φ₂ t}) = 0 := by
    have hvol : (volume.restrict (Ioo a b)) {t | φ₁ t ≠ φ₂ t} = 0 := ae_iff.1 hae
    rwa [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at hvol
  exact hpos.ne' hzero

private lemma extract_unif_pair_subseq {a b : ℝ} (hab : a < b)
    (Λ M : ℕ → C(Icc a b, ℝ)) (x : ℕ → DualSpace a b) (zStar : DualSpace a b)
    (hΛ_cpt : IsCompact (closure (range Λ))) (hM_cpt : IsCompact (closure (range M)))
    (hΛ_ae : ∀ k, ((WithLp.ofLp (x k)).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ Λ k (projIcc a b hab.le t))
    (hM_ae : ∀ k, ((WithLp.ofLp (x k)).2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ M k (projIcc a b hab.le t))
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (DualSpace a b) (x k)) atTop
      (𝓝 (toWeakSpace ℝ (DualSpace a b) zStar)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Λ₀ M₀ : C(Icc a b, ℝ),
      ((WithLp.ofLp zStar).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          (fun t ↦ Λ₀ (projIcc a b hab.le t)) ∧
        ((WithLp.ofLp zStar).2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          (fun t ↦ M₀ (projIcc a b hab.le t)) ∧
        Tendsto (fun k ↦ Λ (φ (σ k))) atTop (𝓝 Λ₀) ∧
        Tendsto (fun k ↦ M (φ (σ k))) atTop (𝓝 M₀) := by
  have hΛ_cpt' : IsCompact (closure (range (Λ ∘ φ))) :=
    hΛ_cpt.of_isClosed_subset isClosed_closure
      (closure_minimal (range_subset_iff.2 fun k ↦ subset_closure (mem_range_self (φ k)))
        isClosed_closure)
  obtain ⟨Λ₀, -, τ, hτ, hlimΛ₀⟩ :=
    hΛ_cpt'.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  let σ₁ : ℕ → ℕ := φ ∘ τ
  have hσ₁ : StrictMono σ₁ := hφ.comp hτ
  have hM_cpt' : IsCompact (closure (range (M ∘ σ₁))) :=
    hM_cpt.of_isClosed_subset isClosed_closure
      (closure_minimal (range_subset_iff.2 fun k ↦ subset_closure (mem_range_self (σ₁ k)))
        isClosed_closure)
  obtain ⟨M₀, -, ω, hω, hlimM₀⟩ :=
    hM_cpt'.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  let σ : ℕ → ℕ := τ ∘ ω
  have hσ : StrictMono σ := hτ.comp hω
  let σ' : ℕ → ℕ := φ ∘ σ
  have hσ' : StrictMono σ' := hφ.comp hσ
  have hlimΛ' : Tendsto (fun k ↦ Λ (σ' k)) atTop (𝓝 Λ₀) := hlimΛ₀.comp hω.tendsto_atTop
  have hunifΛ : TendstoUniformly (fun k ↦ ⇑(Λ (σ' k))) (⇑Λ₀) atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.1 hlimΛ'
  have hunifM : TendstoUniformly (fun k ↦ ⇑(M (σ' k))) (⇑M₀) atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.1 hlimM₀
  have hΛ₀_mem : MemLp (fun t ↦ Λ₀ (projIcc a b hab.le t)) 2 (volume.restrict (Ioo a b)) :=
    (Λ₀.continuous.comp continuous_projIcc).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hM₀_mem : MemLp (fun t ↦ M₀ (projIcc a b hab.le t)) 2 (volume.restrict (Ioo a b)) :=
    (M₀.continuous.comp continuous_projIcc).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  let l0 : L2Interval a b := hΛ₀_mem.toLp _
  let m0 : L2Interval a b := hM₀_mem.toLp _
  have hl0_ae : (l0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ Λ₀ (projIcc a b hab.le t) :=
    hΛ₀_mem.coeFn_toLp
  have hm0_ae : (m0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ M₀ (projIcc a b hab.le t) :=
    hM₀_mem.coeFn_toLp
  have hlim_l0 := l2_tendsto_of_tendstoUniformly_Icc hab (fun k ↦ Λ (σ' k))
    (fun k ↦ (WithLp.ofLp (x (σ' k))).1) Λ₀ l0 (fun k ↦ hΛ_ae (σ' k)) hl0_ae hunifΛ
  have hlim_m0 := l2_tendsto_of_tendstoUniformly_Icc hab (fun k ↦ M (σ' k))
    (fun k ↦ (WithLp.ofLp (x (σ' k))).2) M₀ m0 (fun k ↦ hM_ae (σ' k)) hm0_ae hunifM
  have hstrong : Tendsto (fun k ↦ x (σ' k)) atTop (𝓝 (dualMk l0 m0)) := by
    have heq_cont : Continuous (fun p : L2Interval a b × L2Interval a b ↦ dualMk p.1 p.2) :=
      WithLp.prod_continuous_toLp (p := 2) (α := L2Interval a b) (β := L2Interval a b)
    exact (heq_cont.tendsto (l0, m0)).comp (hlim_l0.prodMk_nhds hlim_m0)
  have hweak_sub : Tendsto (fun k ↦ toWeakSpace ℝ (DualSpace a b) (x (σ' k))) atTop
      (𝓝 (toWeakSpace ℝ (DualSpace a b) (dualMk l0 m0))) := by
    simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using
      ((toWeakSpaceCLM ℝ (DualSpace a b)).continuous.tendsto _).comp hstrong
  have hz_eq : dualMk l0 m0 = zStar :=
    (toWeakSpace ℝ (DualSpace a b)).injective
      (tendsto_nhds_unique hweak_sub (hweak.comp hσ'.tendsto_atTop))
  refine ⟨σ, hσ, Λ₀, M₀, ?_, ?_, hlimΛ', hlimM₀⟩
  · rw [← hz_eq, ofLp_dualMk]; exact hl0_ae
  · rw [← hz_eq, ofLp_dualMk]; exact hm0_ae

/-- **Arzelà–Ascoli theorem for Theorem 2 (`main.tex:331, 518–519`)**: when `P.dualOptSet.Nonempty`,
`0 < η ≤ 1 / L_G`, and continuous representatives `(Λ_k, M_k)` of `P.dualAscentSeq η η z₀ k` are
equicontinuous on `[a, b]`:
1. Some subsequence `(Λ_{φ k}, M_{φ k})` converges uniformly on `[a, b]` to a continuous pair
   `(Λlim, Mlim)` representing a dual optimum `z* ∈ P.dualOptSet`.
2. In fact, because `P.dualAscentSeq η η z₀` converges weakly to a unique `z* ∈ P.dualOptSet`,
   the **full** continuous sequence `(Λ_k, M_k)` converges uniformly on `[a, b]` to `(Λlim, Mlim)`
   and `z_k → z*` strongly in `L²(a, b) × L²(a, b)`. -/
theorem exists_subseq_tendstoUniformly_dualAscentSeq {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / P.dualSmoothnessConst) (hne : P.dualOptSet.Nonempty) (z₀ : DualSpace a b)
    (Λ M : ℕ → C(Icc a b, ℝ))
    (hΛ_ae : ∀ k, ((WithLp.ofLp (P.dualAscentSeq η η z₀ k)).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ Λ k (projIcc a b P.hab.le t))
    (hM_ae : ∀ k, ((WithLp.ofLp (P.dualAscentSeq η η z₀ k)).2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ M k (projIcc a b P.hab.le t))
    (hΛ_eq : Equicontinuous fun k ↦ ⇑(Λ k))
    (hM_eq : Equicontinuous fun k ↦ ⇑(M k)) :
    ∃ zStar ∈ P.dualOptSet, ∃ Λlim Mlim : C(Icc a b, ℝ),
      ((WithLp.ofLp zStar).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          (fun t ↦ Λlim (projIcc a b P.hab.le t)) ∧
        ((WithLp.ofLp zStar).2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          (fun t ↦ Mlim (projIcc a b P.hab.le t)) ∧
        TendstoUniformly (fun k ↦ ⇑(Λ k)) (⇑Λlim) atTop ∧
        TendstoUniformly (fun k ↦ ⇑(M k)) (⇑Mlim) atTop ∧
        Tendsto (P.dualAscentSeq η η z₀) atTop (𝓝 zStar) := by
  have hfejer := (P.isFejerMonotone_dualAscentSeq hη hηL z₀).2
  have hbdd : Bornology.IsBounded (range (P.dualAscentSeq η η z₀)) :=
    hfejer.isBounded_range hne
  rw [isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨R, hR⟩ := hbdd
  have hR_comp : ∀ k, ‖(WithLp.ofLp (P.dualAscentSeq η η z₀ k)).1‖ ≤ R ∧
      ‖(WithLp.ofLp (P.dualAscentSeq η η z₀ k)).2‖ ≤ R := by
    intro k
    have hk := hR _ (mem_range_self k)
    have hsq : ‖(WithLp.ofLp (P.dualAscentSeq η η z₀ k)).1‖ ^ 2 +
        ‖(WithLp.ofLp (P.dualAscentSeq η η z₀ k)).2‖ ^ 2 =
        ‖P.dualAscentSeq η η z₀ k‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    have h1 : ‖(WithLp.ofLp (P.dualAscentSeq η η z₀ k)).1‖ ≤ ‖P.dualAscentSeq η η z₀ k‖ := by
      nlinarith [norm_nonneg (WithLp.ofLp (P.dualAscentSeq η η z₀ k)).1,
        norm_nonneg (WithLp.ofLp (P.dualAscentSeq η η z₀ k)).2,
        norm_nonneg (P.dualAscentSeq η η z₀ k)]
    have h2 : ‖(WithLp.ofLp (P.dualAscentSeq η η z₀ k)).2‖ ≤ ‖P.dualAscentSeq η η z₀ k‖ := by
      nlinarith [norm_nonneg (WithLp.ofLp (P.dualAscentSeq η η z₀ k)).1,
        norm_nonneg (WithLp.ofLp (P.dualAscentSeq η η z₀ k)).2,
        norm_nonneg (P.dualAscentSeq η η z₀ k)]
    exact ⟨h1.trans hk, h2.trans hk⟩
  have hΛ_pt := pointwise_bounded_of_equicontinuous_l2_bounded P.hab Λ
    (fun k ↦ (WithLp.ofLp (P.dualAscentSeq η η z₀ k)).1) hΛ_ae hΛ_eq fun k ↦ (hR_comp k).1
  have hM_pt := pointwise_bounded_of_equicontinuous_l2_bounded P.hab M
    (fun k ↦ (WithLp.ofLp (P.dualAscentSeq η η z₀ k)).2) hM_ae hM_eq fun k ↦ (hR_comp k).2
  have hΛ_cpt : IsCompact (closure (range Λ)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hΛ_eq fun x ↦
      let ⟨B, hB⟩ := hΛ_pt x
      ⟨Metric.closedBall 0 B, isCompact_closedBall 0 B, fun k ↦
        by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hB k⟩
  have hM_cpt : IsCompact (closure (range M)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hM_eq fun x ↦
      let ⟨B, hB⟩ := hM_pt x
      ⟨Metric.closedBall 0 B, isCompact_closedBall 0 B, fun k ↦
        by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hB k⟩
  obtain ⟨zStar, ⟨hzStar, hweak⟩, -⟩ :=
    P.existsUnique_mem_dualOptSet_and_tendsto_weak hη hηL hne z₀
  obtain ⟨_, _, Λlim, Mlim, hz1_ae, hz2_ae, -, -⟩ := extract_unif_pair_subseq P.hab Λ M
    (P.dualAscentSeq η η z₀) zStar hΛ_cpt hM_cpt hΛ_ae hM_ae hweak strictMono_id
  have hfullΛ : Tendsto Λ atTop (𝓝 Λlim) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨ρ, -, hνρ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨σ, _, Λ₁, _, hz1_ae', _, hlimΛ₁, _⟩ := extract_unif_pair_subseq P.hab Λ M
      (P.dualAscentSeq η η z₀) zStar hΛ_cpt hM_cpt hΛ_ae hM_ae hweak hνρ
    have hΛ_eq_pts : Λ₁ = Λlim := continuousMap_eq_of_ae_eq_Ioo P.hab (hz1_ae'.symm.trans hz1_ae)
    exact ⟨fun k ↦ ρ (σ k), by simpa only [Function.comp_def, hΛ_eq_pts] using hlimΛ₁⟩
  have hfullM : Tendsto M atTop (𝓝 Mlim) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨ρ, -, hνρ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨σ, _, _, M₁, _, hz2_ae', _, hlimM₁⟩ := extract_unif_pair_subseq P.hab Λ M
      (P.dualAscentSeq η η z₀) zStar hΛ_cpt hM_cpt hΛ_ae hM_ae hweak hνρ
    have hM_eq_pts : M₁ = Mlim := continuousMap_eq_of_ae_eq_Ioo P.hab (hz2_ae'.symm.trans hz2_ae)
    exact ⟨fun k ↦ ρ (σ k), by simpa only [Function.comp_def, hM_eq_pts] using hlimM₁⟩
  have hunifΛ_full : TendstoUniformly (fun k ↦ ⇑(Λ k)) (⇑Λlim) atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.1 hfullΛ
  have hunifM_full : TendstoUniformly (fun k ↦ ⇑(M k)) (⇑Mlim) atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.1 hfullM
  have hstrong_full : Tendsto (P.dualAscentSeq η η z₀) atTop (𝓝 zStar) := by
    have hl_full := l2_tendsto_of_tendstoUniformly_Icc P.hab Λ
      (fun k ↦ (WithLp.ofLp (P.dualAscentSeq η η z₀ k)).1) Λlim (WithLp.ofLp zStar).1
      hΛ_ae hz1_ae hunifΛ_full
    have hm_full := l2_tendsto_of_tendstoUniformly_Icc P.hab M
      (fun k ↦ (WithLp.ofLp (P.dualAscentSeq η η z₀ k)).2) Mlim (WithLp.ofLp zStar).2
      hM_ae hz2_ae hunifM_full
    have heq_cont : Continuous (fun p : L2Interval a b × L2Interval a b ↦ dualMk p.1 p.2) :=
      WithLp.prod_continuous_toLp (p := 2) (α := L2Interval a b) (β := L2Interval a b)
    have hzStar_eq : dualMk (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 = zStar := by
      apply (WithLp.equiv 2 (L2Interval a b × L2Interval a b)).injective
      simp only [WithLp.equiv_apply, ofLp_dualMk, Prod.mk.eta]
    rw [← hzStar_eq]
    exact (heq_cont.tendsto ((WithLp.ofLp zStar).1, (WithLp.ofLp zStar).2)).comp
      (hl_full.prodMk_nhds hm_full)
  exact ⟨zStar, hzStar, Λlim, Mlim, hz1_ae, hz2_ae, hunifΛ_full, hunifM_full, hstrong_full⟩

end ArzelaAscoliConvergence

end VariationalBaseline

end Papers.arxiv_2601_01343
