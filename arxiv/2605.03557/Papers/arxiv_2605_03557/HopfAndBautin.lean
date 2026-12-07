module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Claire Postlethwaite, Jan
   Sieber, "Local interaction of two systems with saddle-node bifurcations: mutualistic and
   mixed cases", arXiv:2605.03557 (v1), https://arxiv.org/abs/2605.03557, DOI:
   https://doi.org/10.1088/1361-6544/ae788a. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarNormalForm.Basic
public import PaperLib.Analysis.ODE.PlanarNormalForm.Bautin
public import PaperLib.Analysis.ODE.PlanarNormalForm.CrossingSpeed
public import Papers.arxiv_2605_03557.SaddleNodeAndCusp

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Hopf vs. Neutral-Saddle Classification, First Lyapunov Coefficient, Crossing Speed, and Bautin

Formalization under standard Lean axioms of the trace-zero equilibrium Hopf vs. neutral-saddle
classification, local Hurwitz stability transition across `μ = 0`, the repaired Hopf frequency and
first Lyapunov coefficient Eq. (11), eigenbasis sign-invariance, the eigenvalue
real-part crossing speed, and the Bautin second Lyapunov coefficient from Section 2.3 (lines
231–273) and Section 4 (lines 389–392, 439–445, 475, 487) of `arXiv:2605.03557v1` (`main-new.tex`
in `arXiv:2605.03557`):

1. **Trace-zero equilibrium, repaired Hopf frequency, and Hopf vs. neutral-saddle classification
   (Section 2.3, lines 240–260, 272; Section 4, lines 440, 444)**: `traceZeroEq`, `hopfOmega`,
   `isNeutralSaddle_traceZeroEq_iff`, `isHopfLinear_traceZeroEq_iff`, and local smooth equilibrium
   branch stability transition `exists_equilibrium_branch_stability_near_hopf` (`μ > 0` Hurwitz
   sink vs. `μ < 0` Lyapunov-unstable source when `0 < α + β`).
2. **First Lyapunov coefficient Eq. (11), eigenbasis invariance, and crossing speed
   (Section 2.3, lines 255–262, 266–272)**: general nonzero-basis formula
   `firstLyapunov_traceZeroEq_arbitrary_basis`, unit-basis evaluation
   `firstLyapunov_traceZeroEq_unit`, scaled-basis identity
   `firstLyapunov_traceZeroEq_omega_basis`, sign-invariance `firstLyapunovKuznetsov_neg_iff` /
   `firstLyapunovKuznetsov_pos_iff`, and exact eigenvalue crossing speed
   `hopfCrossSpeed_vectorFieldMu` (`= -2 * (α + β) / ω ^ 2`).
3. **Bautin point (`γ = 0, λ = 0`, and `μ = 0` when `α + β ≠ 0`) and exact second Lyapunov
   coefficient (Section 2.3, line 263; Section 4.3, lines 390, 475, 487)**: division-free
   `bautin_at_zero` and `bautinSecondLyapunov_vectorField_zero` (`= β ^ 2 * (α + β) / ω ^ 6`),
   `α + β ≠ 0`-guarded `bautin_traceZeroEq_at_zero` and `bautinSecondLyapunov_vectorFieldMu_zero`,
   nonvanishing characterization `bautinSecondLyapunov_ne_zero_iff`
   (`↔ α + β ≠ 0 ↔ β ≠ α ∧ β ≠ -α`), and the Figure 2 benchmark witness
   `mixed_bautin_benchmark_witness` at `(α, β) = (31/10, -13/10)`.

## Main declarations

- `Papers.arxiv_2605_03557.traceZeroEq`, `Papers.arxiv_2605_03557.hopfOmega`,
  `Papers.arxiv_2605_03557.isEquilibrium_traceZeroEq`,
  `Papers.arxiv_2605_03557.jacobian_det_traceZeroEq`,
  `Papers.arxiv_2605_03557.isNeutralSaddle_traceZeroEq_iff`,
  `Papers.arxiv_2605_03557.isHopfLinear_traceZeroEq_iff`,
  `Papers.arxiv_2605_03557.exists_equilibrium_branch_stability_near_hopf`.
- `Papers.arxiv_2605_03557.firstLyapunov_traceZeroEq_arbitrary_basis`,
  `Papers.arxiv_2605_03557.firstLyapunov_traceZeroEq_unit`,
  `Papers.arxiv_2605_03557.firstLyapunov_traceZeroEq_omega_basis`,
  `Papers.arxiv_2605_03557.firstLyapunovKuznetsov_neg_iff`,
  `Papers.arxiv_2605_03557.firstLyapunovKuznetsov_pos_iff`,
  `Papers.arxiv_2605_03557.hopfCrossSpeed_vectorFieldMu`.
- `Papers.arxiv_2605_03557.bautin_at_zero`,
  `Papers.arxiv_2605_03557.bautin_traceZeroEq_at_zero`,
  `Papers.arxiv_2605_03557.bautinSecondLyapunov_vectorField_zero`,
  `Papers.arxiv_2605_03557.bautinSecondLyapunov_vectorFieldMu_zero`,
  `Papers.arxiv_2605_03557.bautinSecondLyapunov_ne_zero_iff`,
  `Papers.arxiv_2605_03557.mixed_bautin_benchmark_witness`.

## Source correspondence

- Section 2.3 (Eq. (11), Eq. (12), `main-new.tex`,
  lines 231–273): trace-zero Hopf vs. neutral-saddle classification, first Lyapunov coefficient,
  eigenbasis scaling, and Bautin point at `γ = 0`.
- Section 4 & Section 4.3 (`main-new.tex`, lines 389–392, 439–445, 475, 487): equilibrium gain of
  stability across `μ = 0` and Bautin codimension-two locus.

## Formalization Notes

- Section 2.3, line 245: the prose reverses the Hopf existence inequalities as
  `x ^ 2 > -α * β` and `γ ^ 2 > -α * β * (α + β) ^ 2`. Since `det(J) = -4 * (x ^ 2 + α * β)` on
  `y = -x`, `ODE.IsHopfLinear` (`det(J) > 0`) requires `<` (`isHopfLinear_traceZeroEq_iff`), while
  `>` characterizes neutral saddles (`det(J) < 0`, `isNeutralSaddle_traceZeroEq_iff`; see
  `README.md#formalization-notes`, Item 8).
- Section 2.3, line 257 (Eq. (11)): `\sqrt{\det(J)}` equals
  `2 * √(-γ ^ 2 - α * β * (α + β) ^ 2) / |α + β|` (`hopfOmega`), including `/ |α + β|` (preserving
  the sign of `ℓ₁`; see `README.md#formalization-notes`, Item 3).
- Section 4, line 442: *"For `μ > 0`, the Hopf bifurcation is supercritical"* is a prose typo for
  `γ > 0` at `μ = 0` (`README.md#formalization-notes`, Item 5).
-/

public section

open Asymptotics Filter Matrix Metric Set Topology

namespace Papers.arxiv_2605_03557

/-! ### 1. Trace-Zero Equilibrium, Repaired Hopf Frequency, and Stability Transition -/

section HopfAndNeutralSaddleLocus

/-- Unique trace-zero equilibrium `(-gam / (α + β), gam / (α + β))` along `λ = lambdaTr0 gam α β`
(`μ = 0`) when `α + β ≠ 0`. -/
noncomputable def traceZeroEq (α β gam : ℝ) : ℝ × ℝ :=
  (-gam / (α + β), gam / (α + β))

/-- Function-level defining equality for `traceZeroEq`. -/
theorem traceZeroEq_def (α β : ℝ) :
    traceZeroEq α β = fun gam : ℝ ↦ (-gam / (α + β), gam / (α + β)) := by rfl

/-- Pointwise evaluation of `traceZeroEq`. -/
@[simp, grind =] theorem traceZeroEq_apply (α β gam : ℝ) :
    traceZeroEq α β gam = (-gam / (α + β), gam / (α + β)) := by rfl

/-- Repaired Hopf frequency `ω = 2 * √(-gam ^ 2 - α * β * (α + β) ^ 2) / |α + β|` matching
`√(det J)` along the trace-zero curve (Eq. (11)). -/
noncomputable def hopfOmega (α β gam : ℝ) : ℝ :=
  2 * Real.sqrt (-gam ^ 2 - α * β * (α + β) ^ 2) / |α + β|

/-- Function-level defining equality for `hopfOmega`. -/
theorem hopfOmega_def (α β : ℝ) :
    hopfOmega α β =
      fun gam : ℝ ↦ 2 * Real.sqrt (-gam ^ 2 - α * β * (α + β) ^ 2) / |α + β| := by rfl

/-- Pointwise evaluation of `hopfOmega`. -/
@[simp, grind =] theorem hopfOmega_apply (α β gam : ℝ) :
    hopfOmega α β gam = 2 * Real.sqrt (-gam ^ 2 - α * β * (α + β) ^ 2) / |α + β| := by rfl

/-- When `α + β ≠ 0`, `traceZeroEq α β gam` is a trace-zero equilibrium of
`vectorField α β (lambdaTr0 gam α β) gam` and `vectorFieldMu α β 0 gam`. -/
theorem isEquilibrium_traceZeroEq {α β : ℝ} (hab : α + β ≠ 0) (gam : ℝ) :
    IsEquilibrium α β (lambdaTr0 gam α β) gam (traceZeroEq α β gam) ∧
      vectorFieldMu α β 0 gam (traceZeroEq α β gam) = 0 ∧
      (jacobian α β (traceZeroEq α β gam).1 (traceZeroEq α β gam).2).trace = 0 := by
  obtain ⟨heq, htr⟩ := (isEquilibrium_and_trace_zero_iff hab (lambdaTr0 gam α β) gam
    (traceZeroEq α β gam)).mpr ⟨rfl, rfl⟩
  have hmu : vectorFieldMu α β 0 gam (traceZeroEq α β gam) = 0 :=
    ((isEquilibrium_mu_and_trace_zero_iff hab 0 gam (traceZeroEq α β gam)).mpr ⟨rfl, rfl⟩).1
  exact ⟨heq, hmu, htr⟩

/-- Exact Jacobian determinant at `traceZeroEq α β gam` when `α + β ≠ 0`. -/
theorem jacobian_det_traceZeroEq {α β : ℝ} (hab : α + β ≠ 0) (gam : ℝ) :
    (jacobian α β (traceZeroEq α β gam).1 (traceZeroEq α β gam).2).det =
      4 * (-gam ^ 2 - α * β * (α + β) ^ 2) / (α + β) ^ 2 := by
  rw [traceZeroEq_apply, jacobian_det]
  dsimp
  field_simp [hab]

/-- Neutral-saddle characterization along the trace-zero locus (`Section 2.3`, line 253): when
`α + β ≠ 0`, `det J < 0 ↔ -α * β * (α + β) ^ 2 < gam ^ 2`, implying Lyapunov instability of
`traceZeroEq`, holding for all `gam` in `IsMutualistic`, and outside `[gammaTB-, gammaTB+]`
in `IsMixed`. -/
theorem isNeutralSaddle_traceZeroEq_iff {α β : ℝ} (hab : α + β ≠ 0) (gam : ℝ) :
    let p₀ := traceZeroEq α β gam
    let J := jacobian α β p₀.1 p₀.2
    (J.det < 0 ↔ -α * β * (α + β) ^ 2 < gam ^ 2) ∧
    (-α * β * (α + β) ^ 2 < gam ^ 2 →
      ¬ ODE.IsLyapunovStable (vectorField α β (lambdaTr0 gam α β) gam) p₀ ∧
        ¬ ODE.IsLyapunovStable (vectorFieldMu α β 0 gam) p₀) ∧
    (IsMutualistic α β → -α * β * (α + β) ^ 2 < gam ^ 2) ∧
    (IsMixed α β →
      (-α * β * (α + β) ^ 2 < gam ^ 2 ↔ Real.sqrt (-α * β) * |α + β| < |gam|) ∧
      (0 < α + β → (-α * β * (α + β) ^ 2 < gam ^ 2 ↔
        gam < gammaTBNeg α β ∨ gammaTBPos α β < gam))) := by
  intro p₀ J
  have hden_pos : 0 < (α + β) ^ 2 := sq_pos_of_ne_zero hab
  have hdet_lt : J.det < 0 ↔ -α * β * (α + β) ^ 2 < gam ^ 2 := by
    dsimp [J, p₀]
    rw [jacobian_det_traceZeroEq hab gam, div_neg_iff]
    constructor
    · rintro (⟨_, hbad⟩ | ⟨hneg, _⟩)
      · linarith
      · linarith
    · intro h; exact Or.inr ⟨by linarith, hden_pos⟩
  refine ⟨hdet_lt, fun hgt ↦ ?_, fun hmut ↦ ?_, fun hmix ↦ ?_⟩
  · have heq := (isEquilibrium_traceZeroEq hab gam).1
    have hunst := not_isLyapunovStable_of_det_neg heq (hdet_lt.mpr hgt)
    have hvf_eq : vectorFieldMu α β 0 gam = vectorField α β (lambdaTr0 gam α β) gam := by
      rw [vectorFieldMu_def, zero_add]
    exact ⟨hunst, hvf_eq ▸ hunst⟩
  · have hpos : 0 < α * β * (α + β) ^ 2 := mul_pos (isMutualistic_iff.mp hmut) hden_pos
    nlinarith [sq_nonneg gam]
  · have hnn : 0 ≤ -α * β := by linarith [isMixed_iff.mp hmix]
    have hsq_eq : (Real.sqrt (-α * β) * |α + β|) ^ 2 = -α * β * (α + β) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn, sq_abs]
    have h1 : -α * β * (α + β) ^ 2 < gam ^ 2 ↔ Real.sqrt (-α * β) * |α + β| < |gam| := by
      rw [← hsq_eq, ← sq_abs gam]
      have hr : 0 ≤ Real.sqrt (-α * β) * |α + β| := by positivity
      exact ⟨fun h ↦ by nlinarith [abs_nonneg gam, hr], fun h ↦ by nlinarith [hr]⟩
    refine ⟨h1, fun hadd ↦ ?_⟩
    rw [h1, abs_of_pos hadd, lt_abs, ← gammaTBPos_apply, gammaTBNeg_eq_neg_gammaTBPos]
    exact ⟨fun h ↦ h.elim Or.inr (fun hn ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun hn ↦ Or.inr (by linarith)) Or.inl⟩

/-- Hopf linearization characterization along the trace-zero locus (`Section 2.3`, lines 245, 253,
257, 272): when `α + β ≠ 0`, `traceZeroEq α β gam` is a Hopf equilibrium iff
`gam ^ 2 < -α * β * (α + β) ^ 2`, with unique frequency `ω = hopfOmega α β gam = √(det J)`. -/
theorem isHopfLinear_traceZeroEq_iff {α β : ℝ} (hab : α + β ≠ 0) (gam : ℝ) :
    let p₀ := traceZeroEq α β gam
    let J := jacobian α β p₀.1 p₀.2
    ((∃ ω : ℝ, ODE.IsHopfLinear J ω) ↔ gam ^ 2 < -α * β * (α + β) ^ 2) ∧
    (gam ^ 2 < -α * β * (α + β) ^ 2 →
      IsMixed α β ∧
        |gam| < Real.sqrt (-α * β) * |α + β| ∧
        (0 < α + β → gammaTBNeg α β < gam ∧ gam < gammaTBPos α β) ∧
        0 < hopfOmega α β gam ∧
        hopfOmega α β gam = Real.sqrt J.det ∧
        ODE.IsHopfLinear J (hopfOmega α β gam) ∧
        ∀ ω : ℝ, ODE.IsHopfLinear J ω ↔ ω = hopfOmega α β gam) := by
  intro p₀ J
  have htr : J.trace = 0 := (isEquilibrium_traceZeroEq hab gam).2.2
  have hden_pos : 0 < (α + β) ^ 2 := sq_pos_of_ne_zero hab
  have hdet_eq : J.det = 4 * (-gam ^ 2 - α * β * (α + β) ^ 2) / (α + β) ^ 2 :=
    jacobian_det_traceZeroEq hab gam
  have homega_eq : gam ^ 2 < -α * β * (α + β) ^ 2 → hopfOmega α β gam = Real.sqrt J.det := by
    intro hlt
    have hrad : 0 ≤ -gam ^ 2 - α * β * (α + β) ^ 2 := by linarith
    have habs_ne : |α + β| ≠ 0 := abs_ne_zero.mpr hab
    have hdet_rew : J.det = (2 / |α + β|) ^ 2 * (-gam ^ 2 - α * β * (α + β) ^ 2) := by
      rw [hdet_eq, div_pow, sq_abs]; ring
    rw [hdet_rew, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hopfOmega_apply]
    ring
  have hex_iff : (∃ ω : ℝ, ODE.IsHopfLinear J ω) ↔ gam ^ 2 < -α * β * (α + β) ^ 2 := by
    constructor
    · rintro ⟨ω, hω, _, hsq⟩
      have hpos : 0 < J.det := hsq ▸ sq_pos_of_pos hω
      rw [hdet_eq, div_pos_iff_of_pos_right hden_pos] at hpos
      linarith
    · intro hlt
      have hdet_pos : 0 < J.det := by
        rw [hdet_eq, div_pos_iff_of_pos_right hden_pos]; linarith
      refine ⟨Real.sqrt J.det, Real.sqrt_pos.mpr hdet_pos, htr, (Real.sq_sqrt hdet_pos.le).symm⟩
  refine ⟨hex_iff, fun hlt ↦ ?_⟩
  have hmix : IsMixed α β := by
    rw [isMixed_iff]
    by_contra hge; push Not at hge
    have hnn : 0 ≤ α * β * (α + β) ^ 2 := mul_nonneg hge hden_pos.le
    nlinarith [sq_nonneg gam]
  have habs_iff := abs_lt_gammaTB_iff_sq_lt hmix gam
  have hdet_pos : 0 < J.det := by
    rw [hdet_eq, div_pos_iff_of_pos_right hden_pos]; linarith
  have hom_eq : hopfOmega α β gam = Real.sqrt J.det := homega_eq hlt
  have hom_pos : 0 < hopfOmega α β gam := hom_eq ▸ Real.sqrt_pos.mpr hdet_pos
  have hhopf : ODE.IsHopfLinear J (hopfOmega α β gam) :=
    ⟨hom_pos, htr, by rw [hom_eq, Real.sq_sqrt hdet_pos.le]⟩
  refine ⟨hmix, habs_iff.1.mpr hlt, fun hadd ↦ (habs_iff.2 hadd).mp hlt,
    hom_pos, hom_eq, hhopf, fun ω ↦ ⟨fun hJ ↦ ?_, fun h ↦ h ▸ hhopf⟩⟩
  have hsq : ω ^ 2 = (hopfOmega α β gam) ^ 2 := hJ.2.2.symm.trans hhopf.2.2
  nlinarith [hJ.1, hom_pos]

private lemma contDiff_uncurry_vectorFieldMu (α β gam : ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × (ℝ × ℝ) ↦ vectorFieldMu α β q.1 gam q.2) := by
  have hfun : (fun q : ℝ × (ℝ × ℝ) ↦ vectorFieldMu α β q.1 gam q.2) =
      fun q : ℝ × (ℝ × ℝ) ↦
        (q.2.1 ^ 2 - q.1 - lambdaTr0 gam α β - gam + 2 * α * q.2.2,
          q.2.2 ^ 2 - q.1 - lambdaTr0 gam α β + gam + 2 * β * q.2.1) := by
    funext ⟨mu, x, y⟩; exact vectorFieldMu_apply α β mu gam x y
  rw [hfun]
  have hp₁ : ContDiff ℝ ⊤ (fun q : ℝ × (ℝ × ℝ) ↦ q.1) := contDiff_fst
  have hx₁ : ContDiff ℝ ⊤ (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have hy₁ : ContDiff ℝ ⊤ (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) := contDiff_snd.comp contDiff_snd
  refine ContDiff.prodMk ?_ ?_
  · exact (((hx₁.pow 2).sub hp₁).sub contDiff_const).sub contDiff_const |>.add
      (contDiff_const.mul hy₁)
  · exact (((hy₁.pow 2).sub hp₁).sub contDiff_const).add contDiff_const |>.add
      (contDiff_const.mul hx₁)

private lemma prodFDerivMatrix_vectorFieldMu (α β mu gam : ℝ) (p : ℝ × ℝ) :
    ODE.prodFDerivMatrix (vectorFieldMu α β mu gam) p = jacobian α β p.1 p.2 := by
  rw [ODE.prodFDerivMatrix_def, vectorFieldMu_def,
    (hasFDerivAt_vectorField α β (mu + lambdaTr0 gam α β) gam p).fderiv,
    ODE.prodCLMMatrix_prodMatrixCLM]

private lemma exists_smooth_eqBranch_near_zero {α β gam : ℝ} (hab : α + β ≠ 0)
    (hdet : (jacobian α β (traceZeroEq α β gam).1 (traceZeroEq α β gam).2).det ≠ 0) :
    ∃ pEq : ℝ → ℝ × ℝ,
      pEq 0 = traceZeroEq α β gam ∧
        ContDiffAt ℝ 2 pEq 0 ∧
        ∀ᶠ mu in 𝓝 (0 : ℝ), vectorFieldMu α β mu gam (pEq mu) = 0 := by
  let p₀ := traceZeroEq α β gam
  let J := jacobian α β p₀.1 p₀.2
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ vectorFieldMu α β q.1 gam q.2
  have hG_cd : ContDiffAt ℝ (2 : WithTop ℕ∞) G (0, p₀) :=
    ((contDiff_uncurry_vectorFieldMu α β gam).of_le le_top).contDiffAt
  have hG0 : G (0, p₀) = 0 := (isEquilibrium_traceZeroEq hab gam).2.1
  have hfd_G : HasFDerivAt (vectorFieldMu α β 0 gam)
      (fderiv ℝ G (0, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p₀ :=
    (hG_cd.differentiableAt (by norm_num)).hasFDerivAt.comp p₀ (hasFDerivAt_prodMk_right 0 p₀)
  have hfd_vf : HasFDerivAt (vectorFieldMu α β 0 gam) (ODE.prodMatrixCLM J) p₀ := by
    rw [vectorFieldMu_def]
    exact hasFDerivAt_vectorField α β (0 + lambdaTr0 gam α β) gam p₀
  have hp_fderiv : fderiv ℝ G (0, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      ODE.prodMatrixCLM J := hfd_G.unique hfd_vf
  have hinv : (fderiv ℝ G (0, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hp_fderiv]
    exact ⟨ContinuousLinearEquiv.equivOfInverse (ODE.prodMatrixCLM J) (ODE.prodMatrixCLM J⁻¹)
      (ODE.prodMatrixCLM_inv_mul_cancel hdet) (ODE.prodMatrixCLM_mul_inv_cancel hdet), rfl⟩
  refine ⟨hG_cd.implicitFunction (by norm_num) hinv,
    hG_cd.implicitFunction_apply_self (by norm_num) hinv,
    by exact_mod_cast hG_cd.contDiffAt_implicitFunction (by norm_num) hinv, ?_⟩
  simpa only [G, hG0] using hG_cd.eventually_apply_implicitFunction (by norm_num) hinv

private lemma not_isLyapunovStable_of_bwd_asymptoticallyStable
    {f : (ℝ × ℝ) → (ℝ × ℝ)} {q₀ : ℝ × ℝ}
    (hf : LocallyLipschitzOn univ f) (hbwd : ODE.IsLocallyAsymptoticallyStable (-f) q₀)
    (hfwd : ODE.IsLyapunovStable f q₀) : False := by
  obtain ⟨δ₀, hδ₀, hattr⟩ := hbwd.2
  obtain ⟨δ₁, hδ₁, htrap₁⟩ := hbwd.1.2 1 zero_lt_one
  let r : ℝ := min (min (δ₀ / 2) (δ₁ / 2)) (1 / 2)
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hδ₀) (half_pos hδ₁)) (by norm_num)
  let q : ℝ × ℝ := q₀ + (r, 0)
  have hq_norm : ‖q - q₀‖ = r := by simp [q, Prod.norm_def, abs_of_pos hr_pos, hr_pos.le]
  have hq_mem : q ∈ closedBall q₀ 1 := by
    rw [mem_closedBall, dist_eq_norm, hq_norm]; exact (min_le_right _ _).trans (by norm_num)
  have htrap : ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ, ODE.IsLocalForwardODESol (-f) univ q T z →
      ∀ t ∈ Icc 0 T, z t ∈ closedBall q₀ 1 := fun T hT z hz t ht ↦ by
    have hlt := htrap₁ T hT z (by rw [hz.apply_zero]; exact hz)
      (by rw [hz.apply_zero, hq_norm]
          exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁))) t ht
    rw [mem_closedBall, dist_eq_norm]; exact hlt.le
  obtain ⟨x, hx_sol, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ hf.neg
    (isCompact_closedBall q₀ 1) (subset_univ _) hq_mem htrap
  have hx_tend : Tendsto x atTop (𝓝 q₀) := hattr x (by rw [hx_sol.apply_zero]; exact hx_sol)
    (by rw [hx_sol.apply_zero, hq_norm]
        exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀)))
  obtain ⟨δ₂, hδ₂, hstab₂⟩ := hfwd.2 r hr_pos
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hx_tend δ₂ hδ₂
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hxT : ‖x T - q₀‖ < δ₂ := by simpa only [dist_eq_norm] using hT₀ T (le_max_left _ _)
  let y : ℝ → ℝ × ℝ := fun t ↦ x (T - t)
  have hy_sol : ODE.IsLocalForwardODESol f univ (x T) T y := by
    refine ⟨hT_nn, by simp [y], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hmaps : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Ici 0) := fun _ hs ↦ sub_nonneg.mpr hs.2
    have hcomp : HasDerivWithinAt (fun s ↦ x (T - s)) (-((-f) (x (T - t)))) (Icc 0 T) t := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hx_sol.hasDerivWithinAt (hmaps ht)).scomp t
          ((hasDerivAt_id' t).const_sub T).hasDerivWithinAt hmaps
    simpa only [Pi.neg_apply, neg_neg] using hcomp
  have hbad := hstab₂ T hT_nn y (by simpa only [y, sub_zero] using hy_sol)
    (by simpa only [y, sub_zero] using hxT) T ⟨hT_nn, le_rfl⟩
  simp only [y, sub_self, hx_sol.apply_zero, hq_norm] at hbad
  exact lt_irrefl r hbad

/-- Local equilibrium stability transition across the Hopf locus `μ = 0` (`Section 4`, lines 440 &
444): when `0 < α + β` and `gam ^ 2 < -α * β * (α + β) ^ 2`, a smooth branch `pEq` through
`traceZeroEq α β gam` transitions from a Lyapunov-unstable source on `(-δ, 0)` to a locally
asymptotically stable Hurwitz sink on `(0, δ)`. -/
theorem exists_equilibrium_branch_stability_near_hopf {α β gam : ℝ} (hadd : 0 < α + β)
    (hgam : gam ^ 2 < -α * β * (α + β) ^ 2) :
    ∃ δ > (0 : ℝ), ∃ pEq : ℝ → ℝ × ℝ,
      pEq 0 = traceZeroEq α β gam ∧
      ContDiffAt ℝ 2 pEq 0 ∧
      (∀ mu ∈ Ioo (-δ) δ,
        vectorFieldMu α β mu gam (pEq mu) = 0 ∧
          0 < (jacobian α β (pEq mu).1 (pEq mu).2).det) ∧
      (∀ mu ∈ Ioo 0 δ,
        (jacobian α β (pEq mu).1 (pEq mu).2).trace < 0 ∧
          ODE.IsLocallyAsymptoticallyStable (vectorFieldMu α β mu gam) (pEq mu)) ∧
      (∀ mu ∈ Ioo (-δ) 0,
        0 < (jacobian α β (pEq mu).1 (pEq mu).2).trace ∧
          ODE.IsLocallyAsymptoticallyStable (-vectorFieldMu α β mu gam) (pEq mu) ∧
          ¬ ODE.IsLyapunovStable (vectorFieldMu α β mu gam) (pEq mu)) := by
  have hab : α + β ≠ 0 := hadd.ne'
  have hhopf := ((isHopfLinear_traceZeroEq_iff hab gam).2 hgam).2.2.2.2.2.1
  have hdet0_pos : 0 < (jacobian α β (traceZeroEq α β gam).1 (traceZeroEq α β gam).2).det := by
    rw [hhopf.2.2]; exact sq_pos_of_pos hhopf.1
  obtain ⟨pEq, hp0, hp_cd, heq_ev⟩ := exists_smooth_eqBranch_near_zero hab hdet0_pos.ne'
  have hp_diff : DifferentiableAt ℝ pEq 0 := hp_cd.differentiableAt (by norm_num)
  have hx : HasDerivAt (fun m ↦ (pEq m).1) (deriv pEq 0).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hp_diff.hasDerivAt
  have hy : HasDerivAt (fun m ↦ (pEq m).2) (deriv pEq 0).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hp_diff.hasDerivAt
  have htr0 : (jacobian α β (pEq 0).1 (pEq 0).2).trace = 0 := by
    rw [hp0]; exact (isEquilibrium_traceZeroEq hab gam).2.2
  have hdet0_ne : (jacobian α β (pEq 0).1 (pEq 0).2).det ≠ 0 := by rw [hp0]; exact hdet0_pos.ne'
  have htr_deriv := hasDerivAt_trace_along_branch hab hx hy heq_ev htr0 hdet0_ne
  set d := -4 * (α + β) / (jacobian α β (pEq 0).1 (pEq 0).2).det
  have hd_neg : d < 0 := by
    dsimp [d]; rw [hp0, div_neg_iff]
    exact Or.inr ⟨by linarith, hdet0_pos⟩
  have hlo : (fun m : ℝ ↦ (jacobian α β (pEq m).1 (pEq m).2).trace -
      (jacobian α β (pEq 0).1 (pEq 0).2).trace - m * d) =o[𝓝 0] fun m : ℝ ↦ m - 0 := by
    simpa only [sub_zero, smul_eq_mul] using htr_deriv.isLittleO
  have hlo_bnd : ∀ᶠ m in 𝓝 (0 : ℝ),
      |(jacobian α β (pEq m).1 (pEq m).2).trace - m * d| ≤ (-d / 2) * |m| := by
    filter_upwards [hlo.bound (by linarith : 0 < -d / 2)] with m hm
    simpa only [htr0, sub_zero, Real.norm_eq_abs] using hm
  have hdet_cont : ContinuousAt (fun m ↦ (jacobian α β (pEq m).1 (pEq m).2).det) 0 := by
    have hfun : (fun m ↦ (jacobian α β (pEq m).1 (pEq m).2).det) =
        fun m ↦ 4 * ((pEq m).1 * (pEq m).2 - α * β) := by funext m; exact jacobian_det ..
    rw [hfun]
    exact continuousAt_const.mul ((hx.continuousAt.mul hy.continuousAt).sub continuousAt_const)
  have hdet_ev : ∀ᶠ m in 𝓝 (0 : ℝ), 0 < (jacobian α β (pEq m).1 (pEq m).2).det :=
    hdet_cont.tendsto.eventually (Ioi_mem_nhds (by rwa [hp0]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (heq_ev.and (hdet_ev.and hlo_bnd))
  refine ⟨δ, hδ, pEq, hp0, hp_cd, ?_, ?_, ?_⟩
  · intro mu hmu
    have hb : mu ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hmu
    exact ⟨(hball mu hb).1, (hball mu hb).2.1⟩
  · intro mu hmu
    have hb : mu ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hmu.1]; exact hmu.2
    obtain ⟨heq_m, hdet_m, hbnd_m⟩ := hball mu hb
    rw [abs_of_pos hmu.1] at hbnd_m
    have htr_lt : (jacobian α β (pEq mu).1 (pEq mu).2).trace < 0 := by
      have h1 := (abs_le.mp hbnd_m).2
      nlinarith [hmu.1, hd_neg]
    have heq_vf : IsEquilibrium α β (mu + lambdaTr0 gam α β) gam (pEq mu) := by
      rw [isEquilibrium_def, ← vectorFieldMu_def]; exact heq_m
    refine ⟨htr_lt, ?_⟩
    rw [vectorFieldMu_def]
    exact isLocallyAsymptoticallyStable_of_hurwitz heq_vf htr_lt hdet_m
  · intro mu hmu
    have hb : mu ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hmu.2]; linarith [hmu.1]
    obtain ⟨heq_m, hdet_m, hbnd_m⟩ := hball mu hb
    rw [abs_of_neg hmu.2] at hbnd_m
    have htr_gt : 0 < (jacobian α β (pEq mu).1 (pEq mu).2).trace := by
      have h1 := (abs_le.mp hbnd_m).1
      nlinarith [hmu.2, hd_neg]
    have hfd_neg : HasFDerivAt (-vectorFieldMu α β mu gam)
        (ODE.prodMatrixCLM (-jacobian α β (pEq mu).1 (pEq mu).2)) (pEq mu) := by
      rw [vectorFieldMu_def]
      exact (hasFDerivAt_vectorField α β (mu + lambdaTr0 gam α β) gam (pEq mu)).neg.congr_fderiv
        (ODE.prodMatrixCLM_neg _).symm
    have hbwd : ODE.IsLocallyAsymptoticallyStable (-vectorFieldMu α β mu gam) (pEq mu) :=
      ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
        (by simp [heq_m]) hfd_neg (by rw [Matrix.trace_neg]; linarith)
        (by rw [Matrix.det_fin_two]; simpa [Matrix.det_fin_two] using hdet_m)
    have hlip : LocallyLipschitzOn univ (vectorFieldMu α β mu gam) := by
      rw [vectorFieldMu_def]
      exact locallyLipschitzOn_vectorField α β (mu + lambdaTr0 gam α β) gam univ
    exact ⟨htr_gt, hbwd,
      fun hfwd ↦ not_isLyapunovStable_of_bwd_asymptoticallyStable hlip hbwd hfwd⟩

end HopfAndNeutralSaddleLocus

/-! ### 2. Exact First Lyapunov Coefficient, Basis Invariance, and Crossing Speed -/

section FirstLyapunovAndCrossingSpeed

private lemma deriv_vectorField_line (α β lam gam : ℝ) (q v : ℝ × ℝ) :
    deriv (fun t : ℝ ↦ vectorField α β lam gam (q + t • v)) =
      fun t : ℝ ↦
        (2 * (q.1 + t * v.1) * v.1 + 2 * α * v.2, 2 * β * v.1 + 2 * (q.2 + t * v.2) * v.2) := by
  funext t
  have hline : HasDerivAt (fun r : ℝ ↦ q + r • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add q
  have hd := ((hasFDerivAt_vectorField α β lam gam (q + t • v)).comp_hasDerivAt t hline).deriv
  change deriv (vectorField α β lam gam ∘ fun r ↦ q + r • v) t = _
  rw [hd]
  simp [ODE.prodMatrixCLM_apply]

private lemma deriv_affine_prod (a₀ a₁ b₀ b₁ : ℝ) :
    deriv (fun t : ℝ ↦ (a₀ + t * a₁, b₀ + t * b₁)) = fun _ : ℝ ↦ (a₁, b₁) := by
  funext t
  have h1 : HasDerivAt (fun r : ℝ ↦ a₀ + r * a₁) a₁ t := by
    simpa using ((hasDerivAt_id' t).mul_const a₁).const_add a₀
  have h2 : HasDerivAt (fun r : ℝ ↦ b₀ + r * b₁) b₁ t := by
    simpa using ((hasDerivAt_id' t).mul_const b₁).const_add b₀
  have hp : HasDerivAt (fun r : ℝ ↦ (a₀ + r * a₁, b₀ + r * b₁)) (a₁, b₁) t := by
    simpa using (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
  exact hp.deriv

private lemma deriv_deriv_vectorField_line (α β lam gam : ℝ) (q v : ℝ × ℝ) :
    deriv (deriv fun t : ℝ ↦ vectorField α β lam gam (q + t • v)) =
      fun _ : ℝ ↦ (2 * v.1 ^ 2, 2 * v.2 ^ 2) := by
  rw [deriv_vectorField_line]
  have haff : (fun t : ℝ ↦
      (2 * (q.1 + t * v.1) * v.1 + 2 * α * v.2,
        2 * β * v.1 + 2 * (q.2 + t * v.2) * v.2)) =
      fun t : ℝ ↦
        ((2 * q.1 * v.1 + 2 * α * v.2) + t * (2 * v.1 ^ 2),
          (2 * β * v.1 + 2 * q.2 * v.2) + t * (2 * v.2 ^ 2)) := by
    ext t <;> dsimp only <;> ring
  rw [haff, deriv_affine_prod]

private lemma deriv_mixed_vectorField_line (α β lam gam : ℝ) (p₀ u v : ℝ × ℝ) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ vectorField α β lam gam (p₀ + s • u + t • v)) 0) =
      fun _ : ℝ ↦ (2 * u.1 * v.1, 2 * u.2 * v.2) := by
  have h1 : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ vectorField α β lam gam (p₀ + s • u + t • v)) 0) =
      fun s : ℝ ↦
        ((2 * p₀.1 * v.1 + 2 * α * v.2) + s * (2 * u.1 * v.1),
          (2 * β * v.1 + 2 * p₀.2 * v.2) + s * (2 * u.2 * v.2)) := by
    ext s <;> rw [deriv_vectorField_line] <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_mul,
        add_zero] <;>
      ring
  rw [h1, deriv_affine_prod]

private lemma iteratedDeriv_const_prod {m : ℕ} (hm : 1 ≤ m) (c : ℝ × ℝ) :
    iteratedDeriv m (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ 0 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    exact deriv_const' 0

private lemma iteratedDeriv_zero_const (j : ℕ) :
    iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ × ℝ)) 0 = 0 := by
  cases j with
  | zero => rfl
  | succ j => exact congrFun (iteratedDeriv_const_prod (Nat.succ_pos j) 0) 0

private lemma iteratedFDeriv_vectorField_two (α β lam gam : ℝ) (p₀ u v : ℝ × ℝ) (j k : ℕ)
    (hjk : j + k = 2) :
    iteratedFDeriv ℝ (j + k) (vectorField α β lam gam) p₀
        (fun i : Fin (j + k) ↦ if (i : ℕ) < j then u else v) =
      if j = 2 then (2 * u.1 ^ 2, 2 * u.2 ^ 2)
      else if j = 1 then (2 * u.1 * v.1, 2 * u.2 * v.2)
      else (2 * v.1 ^ 2, 2 * v.2 ^ 2) := by
  rw [ODE.iteratedFDeriv_add_smul_eq_iteratedDeriv
    ((contDiff_vectorField α β lam gam).of_le le_top) p₀ u v]
  have hj : j = 2 ∨ j = 1 ∨ j = 0 := by omega
  rcases hj with rfl | rfl | rfl
  · obtain rfl : k = 0 := by omega
    simp only [iteratedDeriv_zero, zero_smul, add_zero, ↓reduceIte, iteratedDeriv_succ,
      deriv_deriv_vectorField_line]
  · obtain rfl : k = 1 := by omega
    simp only [Nat.reduceEqDiff, ↓reduceIte, iteratedDeriv_succ, iteratedDeriv_zero,
      deriv_mixed_vectorField_line]
  · obtain rfl : k = 2 := by omega
    simp only [Nat.reduceEqDiff, ↓reduceIte, iteratedDeriv_zero, iteratedDeriv_succ,
      deriv_deriv_vectorField_line]

private lemma iteratedFDeriv_vectorField_ge_three (α β lam gam : ℝ) (p₀ u v : ℝ × ℝ) (j k : ℕ)
    (hjk : 3 ≤ j + k) :
    iteratedFDeriv ℝ (j + k) (vectorField α β lam gam) p₀
        (fun i : Fin (j + k) ↦ if (i : ℕ) < j then u else v) = 0 := by
  rw [ODE.iteratedFDeriv_add_smul_eq_iteratedDeriv
    ((contDiff_vectorField α β lam gam).of_le le_top) p₀ u v]
  by_cases hk2 : 2 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    have hinner : (fun s : ℝ ↦
        iteratedDeriv (m + 2) (fun t : ℝ ↦ vectorField α β lam gam (p₀ + s • u + t • v)) 0) =
        fun _ : ℝ ↦ iteratedDeriv m (fun _ : ℝ ↦ (2 * v.1 ^ 2, 2 * v.2 ^ 2)) 0 := by
      funext s
      rw [show m + 2 = m + 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ',
        deriv_deriv_vectorField_line]
    rw [hinner]
    by_cases hm : 1 ≤ m
    · rw [iteratedDeriv_const_prod hm, iteratedDeriv_zero_const]
    · obtain rfl : m = 0 := by omega
      have hj1 : 1 ≤ j := by omega
      rw [iteratedDeriv_const_prod hj1]
  · have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 2 := ⟨j - 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      simp only [iteratedDeriv_zero, zero_smul, add_zero]
      rw [show m + 2 = m + 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ',
        deriv_deriv_vectorField_line, iteratedDeriv_const_prod hm1]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨j - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      simp only [iteratedDeriv_one]
      rw [iteratedDeriv_succ', deriv_mixed_vectorField_line, iteratedDeriv_const_prod hm1]

/-- Exact first Lyapunov coefficients of `vectorFieldMu α β 0 gam` for an arbitrary nonzero
eigenbasis vector `e₁ ≠ 0` (`Section 2.3`, lines 257 & 260). -/
theorem firstLyapunov_traceZeroEq_arbitrary_basis {α β gam : ℝ} (hab : α + β ≠ 0)
    (hgam : gam ^ 2 < -α * β * (α + β) ^ 2) {e₁ : ℝ × ℝ} (he₁ : e₁ ≠ 0) :
    let p₀ := traceZeroEq α β gam
    let ω := hopfOmega α β gam
    let J := jacobian α β p₀.1 p₀.2
    let κ := ((β * e₁.1 - p₀.1 * e₁.2) ^ 2 + (ω / 2) ^ 2 * e₁.2 ^ 2) / β ^ 2
    0 < κ ∧
      ODE.hopfBasisDet J ω e₁ = κ * (2 * β / ω) ∧
      ODE.firstLyapunovGH (vectorFieldMu α β 0 gam) p₀ e₁ J ω =
        κ * (2 * β * gam / ω ^ 4) ∧
      ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ e₁ J ω =
        κ * (4 * β * gam / ω ^ 3) := by
  intro p₀ ω J κ
  have hhopf_all := (isHopfLinear_traceZeroEq_iff hab gam).2 hgam
  have hmix : IsMixed α β := hhopf_all.1
  have hJ : ODE.IsHopfLinear J ω := hhopf_all.2.2.2.2.2.1
  have hω : ω ≠ 0 := hJ.1.ne'
  have hβ : β ≠ 0 := right_ne_zero_of_mul (isMixed_iff.mp hmix).ne
  have hy₀ : p₀.2 = -p₀.1 := by dsimp [p₀]; rw [traceZeroEq_apply]; dsimp; ring
  have hx₀ : (α + β) * p₀.1 + gam = 0 := by
    dsimp [p₀]; rw [traceZeroEq_apply]; dsimp; field_simp [hab]; ring
  have hdet : ω ^ 2 + 4 * p₀.1 ^ 2 + 4 * α * β = 0 := by
    have hd := hJ.2.2
    dsimp [J] at hd; rw [jacobian_det, hy₀] at hd; linarith
  let e₂ := ODE.hopfBasisSecond J ω e₁
  let D := ODE.hopfBasisDet J ω e₁
  have hD_ne : D ≠ 0 := ODE.hopfBasisDet_ne_zero hJ he₁
  have he₂_eq : e₂ = ((2 * p₀.1 * e₁.1 + 2 * α * e₁.2) / ω,
      (2 * β * e₁.1 - 2 * p₀.1 * e₁.2) / ω) := by
    dsimp only [e₂, J]
    rw [ODE.hopfBasisSecond_apply, jacobian_zero_zero, jacobian_zero_one, jacobian_one_zero,
      jacobian_one_one, hy₀]
    ext <;> dsimp <;> ring
  have hD_kap : D = κ * (2 * β / ω) := by
    dsimp only [D, κ]
    rw [ODE.hopfBasisDet_def, show ODE.hopfBasisSecond J ω e₁ = e₂ from rfl, he₂_eq]
    dsimp
    field_simp [hω, hβ]
    linear_combination -e₁.2 ^ 2 * hdet
  have hκ_pos : 0 < κ := by
    have hκ_nn : 0 ≤ κ := by dsimp [κ]; positivity
    have hκ_ne : κ ≠ 0 := fun h0 ↦ hD_ne (by rw [hD_kap, h0, zero_mul])
    exact lt_of_le_of_ne hκ_nn hκ_ne.symm
  let lam := lambdaTr0 gam α β
  have hvf : vectorFieldMu α β 0 gam = vectorField α β lam gam := by
    rw [vectorFieldMu_def, zero_add]
  have hzero3 :
      ODE.hopfJetFst (vectorField α β lam gam) p₀ e₁ J ω 3 0 = 0 ∧
      ODE.hopfJetFst (vectorField α β lam gam) p₀ e₁ J ω 1 2 = 0 ∧
      ODE.hopfJetSnd (vectorField α β lam gam) p₀ e₁ J ω 2 1 = 0 ∧
      ODE.hopfJetSnd (vectorField α β lam gam) p₀ e₁ J ω 0 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_ge_three _ _ _ _ _ _ _ 3 0 (by omega)]
      simp [ODE.hopfCoordFst_def]
    · rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_ge_three _ _ _ _ _ _ _ 1 2 (by omega)]
      simp [ODE.hopfCoordFst_def]
    · rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_ge_three _ _ _ _ _ _ _ 2 1 (by omega)]
      simp [ODE.hopfCoordSnd_def]
    · rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_ge_three _ _ _ _ _ _ _ 0 3 (by omega)]
      simp [ODE.hopfCoordSnd_def]
  have hF20 : ODE.hopfJetFst (vectorField α β lam gam) p₀ e₁ J ω 2 0 =
      (2 * e₁.1 ^ 2 * e₂.2 - 2 * e₁.2 ^ 2 * e₂.1) / D := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 2 0 rfl]
    simp [ODE.hopfCoordFst_def]; rfl
  have hG20 : ODE.hopfJetSnd (vectorField α β lam gam) p₀ e₁ J ω 2 0 =
      (e₁.1 * (2 * e₁.2 ^ 2) - e₁.2 * (2 * e₁.1 ^ 2)) / D := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 2 0 rfl]
    simp [ODE.hopfCoordSnd_def]; rfl
  have hF11 : ODE.hopfJetFst (vectorField α β lam gam) p₀ e₁ J ω 1 1 =
      (2 * e₁.1 * e₂.1 * e₂.2 - 2 * e₁.2 * e₂.2 * e₂.1) / D := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 1 1 rfl]
    simp [ODE.hopfCoordFst_def]; rfl
  have hG11 : ODE.hopfJetSnd (vectorField α β lam gam) p₀ e₁ J ω 1 1 =
      (e₁.1 * (2 * e₁.2 * e₂.2) - e₁.2 * (2 * e₁.1 * e₂.1)) / D := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 1 1 rfl]
    simp [ODE.hopfCoordSnd_def]; rfl
  have hF02 : ODE.hopfJetFst (vectorField α β lam gam) p₀ e₁ J ω 0 2 =
      (2 * e₂.1 ^ 2 * e₂.2 - 2 * e₂.2 ^ 2 * e₂.1) / D := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 0 2 rfl]
    simp [ODE.hopfCoordFst_def]; rfl
  have hG02 : ODE.hopfJetSnd (vectorField α β lam gam) p₀ e₁ J ω 0 2 =
      (e₁.1 * (2 * e₂.2 ^ 2) - e₁.2 * (2 * e₂.1 ^ 2)) / D := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 0 2 rfl]
    simp [ODE.hopfCoordSnd_def]; rfl
  have hquad_fac :
      ODE.hopfJetFst (vectorField α β lam gam) p₀ e₁ J ω 1 1 *
          (ODE.hopfJetFst (vectorField α β lam gam) p₀ e₁ J ω 2 0 +
            ODE.hopfJetFst (vectorField α β lam gam) p₀ e₁ J ω 0 2) -
        ODE.hopfJetSnd (vectorField α β lam gam) p₀ e₁ J ω 1 1 *
          (ODE.hopfJetSnd (vectorField α β lam gam) p₀ e₁ J ω 2 0 +
            ODE.hopfJetSnd (vectorField α β lam gam) p₀ e₁ J ω 0 2) -
        ODE.hopfJetFst (vectorField α β lam gam) p₀ e₁ J ω 2 0 *
          ODE.hopfJetSnd (vectorField α β lam gam) p₀ e₁ J ω 2 0 +
        ODE.hopfJetFst (vectorField α β lam gam) p₀ e₁ J ω 0 2 *
          ODE.hopfJetSnd (vectorField α β lam gam) p₀ e₁ J ω 0 2 =
      4 * (e₁.1 * e₁.2 + e₂.1 * e₂.2) * (e₁.1 ^ 2 - e₁.2 ^ 2 + e₂.1 ^ 2 - e₂.2 ^ 2) / D := by
    rw [hF20, hG20, hF11, hG11, hF02, hG02]
    have hD_def : D = e₁.1 * e₂.2 - e₁.2 * e₂.1 := rfl
    field_simp [hD_ne]
    rw [hD_def]
    ring
  have hGH : ODE.firstLyapunovGH (vectorField α β lam gam) p₀ e₁ J ω = (gam / ω ^ 3) * D := by
    rw [ODE.firstLyapunovGH_def, hzero3.1, hzero3.2.1, hzero3.2.2.1, hzero3.2.2.2,
      add_zero, add_zero, add_zero, mul_zero, zero_add, hquad_fac]
    have hpoly : ω ^ 2 * (e₁.1 * e₁.2 + e₂.1 * e₂.2) *
        (e₁.1 ^ 2 - e₁.2 ^ 2 + e₂.1 ^ 2 - e₂.2 ^ 2) = 4 * gam * D ^ 2 := by
      have hD_def : D = e₁.1 * e₂.2 - e₁.2 * e₂.1 := rfl
      rw [hD_def, he₂_eq]
      dsimp
      field_simp [hω]
      linear_combination
        -16 * (α * e₁.2 ^ 2 - β * e₁.1 ^ 2 + 2 * e₁.1 * e₁.2 * p₀.1) ^ 2 * hx₀ +
        (4 * α ^ 2 * e₁.1 * e₁.2 ^ 3 + 4 * α * e₁.1 ^ 2 * e₁.2 ^ 2 * p₀.1 +
          4 * α * e₁.2 ^ 4 * p₀.1 - 4 * β ^ 2 * e₁.1 ^ 3 * e₁.2 +
          4 * β * e₁.1 ^ 4 * p₀.1 + 4 * β * e₁.1 ^ 2 * e₁.2 ^ 2 * p₀.1 +
          e₁.1 ^ 3 * e₁.2 * ω ^ 2 - 4 * e₁.1 ^ 3 * e₁.2 * p₀.1 ^ 2 -
          e₁.1 * e₁.2 ^ 3 * ω ^ 2 + 4 * e₁.1 * e₁.2 ^ 3 * p₀.1 ^ 2) * hdet
    field_simp [hω, hD_ne]
    linear_combination 4 * hpoly
  have hGH_mu : ODE.firstLyapunovGH (vectorFieldMu α β 0 gam) p₀ e₁ J ω =
      κ * (2 * β * gam / ω ^ 4) := by
    rw [hvf, hGH, hD_kap]; field_simp [hω]
  refine ⟨hκ_pos, hD_kap, hGH_mu, ?_⟩
  rw [ODE.firstLyapunovKuznetsov_def, hGH_mu]; field_simp [hω]; ring

/-- Exact first Lyapunov coefficients (Eq. (11)) in the unit basis `e₁ = (1, 0)`:
`ODE.firstLyapunovGH = 2 * β * gam / ω ^ 4` and
`ODE.firstLyapunovKuznetsov = 4 * β * gam / ω ^ 3`. -/
theorem firstLyapunov_traceZeroEq_unit {α β gam : ℝ} (hab : α + β ≠ 0)
    (hgam : gam ^ 2 < -α * β * (α + β) ^ 2) :
    let p₀ := traceZeroEq α β gam
    let ω := hopfOmega α β gam
    let J := jacobian α β p₀.1 p₀.2
    ODE.firstLyapunovGH (vectorFieldMu α β 0 gam) p₀ (1, 0) J ω = 2 * β * gam / ω ^ 4 ∧
      ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ (1, 0) J ω = 4 * β * gam / ω ^ 3 ∧
      ODE.firstLyapunovGH (vectorField α β (lambdaTr0 gam α β) gam) p₀ (1, 0) J ω =
        2 * β * gam / ω ^ 4 ∧
      ODE.firstLyapunovKuznetsov (vectorField α β (lambdaTr0 gam α β) gam) p₀ (1, 0) J ω =
        4 * β * gam / ω ^ 3 := by
  intro p₀ ω J
  have hmix : IsMixed α β := ((isHopfLinear_traceZeroEq_iff hab gam).2 hgam).1
  have hβ : β ≠ 0 := right_ne_zero_of_mul (isMixed_iff.mp hmix).ne
  have he1 : ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  obtain ⟨_, _, hGH, hKuz⟩ := firstLyapunov_traceZeroEq_arbitrary_basis hab hgam he1
  have hκ1 : ((β * (1 : ℝ) - p₀.1 * 0) ^ 2 + (ω / 2) ^ 2 * (0 : ℝ) ^ 2) / β ^ 2 = 1 := by
    field_simp [hβ]; ring
  dsimp at hGH hKuz
  rw [hκ1, one_mul] at hGH hKuz
  have hvf : vectorFieldMu α β 0 gam = vectorField α β (lambdaTr0 gam α β) gam := by
    rw [vectorFieldMu_def, zero_add]
  exact ⟨hGH, hKuz, hvf ▸ hGH, hvf ▸ hKuz⟩

/-- Eigenvector-basis scaling identity in `((ω, 0), J (ω, 0))` (`Section 2.3`, line 260):
`2 * ω⁻¹ * ODE.firstLyapunovGH (vectorFieldMu α β 0 gam) p₀ (ω, 0) J ω = 4 * β * gam / ω ^ 3`. -/
theorem firstLyapunov_traceZeroEq_omega_basis {α β gam : ℝ} (hab : α + β ≠ 0)
    (hgam : gam ^ 2 < -α * β * (α + β) ^ 2) :
    let p₀ := traceZeroEq α β gam
    let ω := hopfOmega α β gam
    let J := jacobian α β p₀.1 p₀.2
    ODE.firstLyapunovGH (vectorFieldMu α β 0 gam) p₀ (ω, 0) J ω = 2 * β * gam / ω ^ 2 ∧
      2 * ω⁻¹ * ODE.firstLyapunovGH (vectorFieldMu α β 0 gam) p₀ (ω, 0) J ω =
        4 * β * gam / ω ^ 3 := by
  intro p₀ ω J
  have hω_pos : 0 < ω := ((isHopfLinear_traceZeroEq_iff hab gam).2 hgam).2.2.2.1
  have hsmul : (ω, (0 : ℝ)) = ω • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  obtain ⟨hGH, _, _, _⟩ := firstLyapunov_traceZeroEq_unit hab hgam
  change ODE.firstLyapunovGH (vectorFieldMu α β 0 gam) p₀ (1, 0) J ω = 2 * β * gam / ω ^ 4 at hGH
  have h1 : ODE.firstLyapunovGH (vectorFieldMu α β 0 gam) p₀ (ω, 0) J ω =
      2 * β * gam / ω ^ 2 := by
    rw [hsmul, ODE.firstLyapunovGH_smul _ _ _ _ _ hω_pos.ne', hGH]
    field_simp [hω_pos.ne']
  refine ⟨h1, ?_⟩
  rw [h1]; field_simp [hω_pos.ne']; ring

/-- Supercriticality sign criterion across arbitrary nonzero eigenbases `e₁ ≠ 0` (`Section 2.3`,
lines 260 & 262): `firstLyapunovKuznetsov < 0 ↔ β * gam < 0` (and `↔ 0 < gam` when `β < 0`). -/
theorem firstLyapunovKuznetsov_neg_iff {α β gam : ℝ} (hab : α + β ≠ 0)
    (hgam : gam ^ 2 < -α * β * (α + β) ^ 2) {e₁ : ℝ × ℝ} (he₁ : e₁ ≠ 0) :
    let p₀ := traceZeroEq α β gam
    let ω := hopfOmega α β gam
    let J := jacobian α β p₀.1 p₀.2
    (ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ e₁ J ω < 0 ↔ β * gam < 0) ∧
    (β < 0 → (ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ e₁ J ω < 0 ↔ 0 < gam)) := by
  intro p₀ ω J
  have hω_pos : 0 < ω := ((isHopfLinear_traceZeroEq_iff hab gam).2 hgam).2.2.2.1
  have hω3 : 0 < ω ^ 3 := pow_pos hω_pos 3
  obtain ⟨hκ, _, _, hKuz⟩ := firstLyapunov_traceZeroEq_arbitrary_basis hab hgam he₁
  have hiff : ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ e₁ J ω < 0 ↔
      β * gam < 0 := by
    rw [hKuz, mul_neg_iff, or_iff_left (fun h ↦ hκ.not_gt h.1), and_iff_right hκ, div_neg_iff,
      or_iff_right (fun h ↦ hω3.not_gt h.2), and_iff_left hω3]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨hiff, fun hβ ↦ ?_⟩
  rw [hiff, mul_neg_iff, or_iff_right (fun h ↦ hβ.not_gt h.1), and_iff_right hβ]

/-- Subcriticality sign criterion across arbitrary nonzero eigenbases `e₁ ≠ 0` (`Section 2.3`,
lines 260 & 262): `0 < firstLyapunovKuznetsov ↔ 0 < β * gam` (and `↔ gam < 0` when `β < 0`). -/
theorem firstLyapunovKuznetsov_pos_iff {α β gam : ℝ} (hab : α + β ≠ 0)
    (hgam : gam ^ 2 < -α * β * (α + β) ^ 2) {e₁ : ℝ × ℝ} (he₁ : e₁ ≠ 0) :
    let p₀ := traceZeroEq α β gam
    let ω := hopfOmega α β gam
    let J := jacobian α β p₀.1 p₀.2
    (0 < ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ e₁ J ω ↔ 0 < β * gam) ∧
    (β < 0 → (0 < ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ e₁ J ω ↔ gam < 0)) := by
  intro p₀ ω J
  have hω_pos : 0 < ω := ((isHopfLinear_traceZeroEq_iff hab gam).2 hgam).2.2.2.1
  have hω3 : 0 < ω ^ 3 := pow_pos hω_pos 3
  obtain ⟨hκ, _, _, hKuz⟩ := firstLyapunov_traceZeroEq_arbitrary_basis hab hgam he₁
  have hiff : 0 < ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 gam) p₀ e₁ J ω ↔
      0 < β * gam := by
    rw [hKuz, mul_pos_iff_of_pos_left hκ, div_pos_iff_of_pos_right hω3]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨hiff, fun hβ ↦ ?_⟩
  rw [hiff, mul_pos_iff, or_iff_right (fun h ↦ hβ.not_gt h.1), and_iff_right hβ]

/-- Exact eigenvalue real-part crossing speed with respect to `μ` at `μ = 0`:
`ODE.hopfCrossSpeed (fun mu ↦ vectorFieldMu α β mu gam) 0 (traceZeroEq α β gam) =
-2 * (α + β) / (hopfOmega α β gam) ^ 2`. -/
theorem hopfCrossSpeed_vectorFieldMu {α β gam : ℝ} (hab : α + β ≠ 0)
    (hgam : gam ^ 2 < -α * β * (α + β) ^ 2) :
    let p₀ := traceZeroEq α β gam
    let ω := hopfOmega α β gam
    ODE.hopfCrossSpeed (fun mu ↦ vectorFieldMu α β mu gam) 0 p₀ = -2 * (α + β) / ω ^ 2 ∧
      ODE.hopfCrossSpeed (fun mu ↦ vectorFieldMu α β mu gam) 0 p₀ ≠ 0 ∧
      (0 < α + β → ODE.hopfCrossSpeed (fun mu ↦ vectorFieldMu α β mu gam) 0 p₀ < 0) := by
  intro p₀ ω
  have hhopf := ((isHopfLinear_traceZeroEq_iff hab gam).2 hgam).2.2.2.2.2.1
  have hdet_eq : (jacobian α β p₀.1 p₀.2).det = ω ^ 2 := hhopf.2.2
  have hdet_ne : (jacobian α β p₀.1 p₀.2).det ≠ 0 := by
    rw [hdet_eq]; exact pow_ne_zero 2 hhopf.1.ne'
  obtain ⟨pEq, hp0, hp_cd, heq_ev⟩ := exists_smooth_eqBranch_near_zero hab hdet_ne
  have hp_diff : DifferentiableAt ℝ pEq 0 := hp_cd.differentiableAt (by norm_num)
  have hF_cd : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ vectorFieldMu α β q.1 gam q.2) (0, p₀) :=
    ((contDiff_uncurry_vectorFieldMu α β gam).of_le le_top).contDiffAt
  have hdet_fd : (ODE.prodFDerivMatrix (vectorFieldMu α β 0 gam) p₀).det ≠ 0 := by
    rwa [prodFDerivMatrix_vectorFieldMu]
  have hd_cs := ODE.hopfCrossSpeed_eq_of_branch (F := fun mu ↦ vectorFieldMu α β mu gam)
    hF_cd hdet_fd hp0 hp_diff heq_ev
  simp_rw [prodFDerivMatrix_vectorFieldMu] at hd_cs
  have hx : HasDerivAt (fun m ↦ (pEq m).1) (deriv pEq 0).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hp_diff.hasDerivAt
  have hy : HasDerivAt (fun m ↦ (pEq m).2) (deriv pEq 0).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hp_diff.hasDerivAt
  have htr0 : (jacobian α β (pEq 0).1 (pEq 0).2).trace = 0 := by
    rw [hp0]; exact (isEquilibrium_traceZeroEq hab gam).2.2
  have hd_tr := hasDerivAt_trace_along_branch hab hx hy heq_ev htr0 (hp0.symm ▸ hdet_ne)
  rw [hp0, hdet_eq] at hd_tr
  have heq_d := hd_cs.unique hd_tr
  have hval : ODE.hopfCrossSpeed (fun mu ↦ vectorFieldMu α β mu gam) 0 p₀ =
      -2 * (α + β) / ω ^ 2 := by
    linear_combination (1 / 2) * heq_d
  have hω2_pos : 0 < ω ^ 2 := sq_pos_of_pos hhopf.1
  refine ⟨hval, ?_, fun hadd ↦ ?_⟩
  · rw [hval]; exact div_ne_zero (mul_ne_zero (by norm_num) hab) hω2_pos.ne'
  · rw [hval, div_neg_iff]; exact Or.inr ⟨by linarith, hω2_pos⟩

end FirstLyapunovAndCrossingSpeed

/-! ### 4. Bautin Point (`γ = 0, μ = 0`) and Exact Second Lyapunov Coefficient -/

section BautinPointAndSecondLyapunov

private lemma div_mul_I_ofReal (z : ℂ) (k : ℝ) {ω : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0) :
    z / ((k : ℂ) * (Complex.I * (ω : ℂ))) =
      -z * Complex.I * ((k⁻¹ : ℝ) : ℂ) * ((ω⁻¹ : ℝ) : ℂ) := by
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [Complex.ofReal_inv, Complex.ofReal_inv]
  field_simp [hk_c, hω_c, Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

private lemma div_I_ofReal (z : ℂ) {ω : ℝ} (hω : ω ≠ 0) :
    z / (Complex.I * (ω : ℂ)) = -z * Complex.I * ((ω⁻¹ : ℝ) : ℂ) := by
  have h := div_mul_I_ofReal z 1 one_ne_zero hω
  simpa only [inv_one, Complex.ofReal_one, mul_one, one_mul] using h

private lemma div_neg_I_ofReal (z : ℂ) {ω : ℝ} (hω : ω ≠ 0) :
    z / -(Complex.I * (ω : ℂ)) = z * Complex.I * ((ω⁻¹ : ℝ) : ℂ) := by
  have h := div_mul_I_ofReal z (-1) (by norm_num) hω
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h
  rw [h, inv_neg, inv_one, Complex.ofReal_neg, Complex.ofReal_one]
  ring

private lemma complex_taylor_20_eval (r : ℝ) :
    (1 / 8 : ℂ) * (⟨2, 0⟩ - ⟨0, 4 * r⟩) - (Complex.I / 4) * ⟨0, 0⟩ = ⟨1 / 4, -(r / 2)⟩ := by
  apply Complex.ext <;> (simp; ring)

private lemma complex_taylor_11_eval (r : ℝ) :
    (1 / 4 : ℂ) * (⟨2, 0⟩ + ⟨0, 4 * r⟩) = ⟨1 / 2, r⟩ := by
  (apply Complex.ext <;> simp); ring

private lemma complex_taylor_02_eval (r : ℝ) :
    (1 / 8 : ℂ) * (⟨2, 0⟩ - ⟨0, 4 * r⟩) + (Complex.I / 4) * ⟨0, 0⟩ = ⟨1 / 4, -(r / 2)⟩ := by
  apply Complex.ext <;> (simp; ring)

private lemma bautin_quadratic_re_eval (r s : ℝ) :
    let a₂₀ : ℂ := ⟨1 / 4, -(r / 2)⟩
    let a₁₁ : ℂ := ⟨1 / 2, r⟩
    let a₀₂ : ℂ := ⟨1 / 4, -(r / 2)⟩
    let p₂₀ : ℂ := -a₂₀ * Complex.I * (s : ℂ)
    let p₁₁ : ℂ := a₁₁ * Complex.I * (s : ℂ)
    let p₀₂ : ℂ := a₀₂ * Complex.I * ((1 / 3 : ℝ) : ℂ) * (s : ℂ)
    let p₂₀b := starRingEnd ℂ p₂₀
    let p₁₁b := starRingEnd ℂ p₁₁
    let p₀₂b := starRingEnd ℂ p₀₂
    let c₁ := 2 * a₂₀ * p₁₁ + a₁₁ * (p₂₀ + p₁₁b) + 2 * a₀₂ * p₀₂b
    let p₃₀ := -(2 * a₂₀ * p₂₀ + a₁₁ * p₀₂b) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (s : ℂ)
    let p₁₂ := (2 * a₂₀ * p₀₂ + a₁₁ * (p₁₁ + p₂₀b) + 2 * a₀₂ * p₁₁b) *
      Complex.I * ((1 / 2 : ℝ) : ℂ) * (s : ℂ)
    let p₀₃ := (a₁₁ * p₀₂ + 2 * a₀₂ * p₂₀b) * Complex.I * ((1 / 4 : ℝ) : ℂ) * (s : ℂ)
    let p₃₀b := starRingEnd ℂ p₃₀
    let p₁₂b := starRingEnd ℂ p₁₂
    let p₀₃b := starRingEnd ℂ p₀₃
    let c₁b := starRingEnd ℂ c₁
    let p₃₁ := -(a₂₀ * (2 * p₂₀ * p₁₁) + a₁₁ * (p₁₂b + p₃₀ + p₂₀ * p₁₁b + p₁₁ * p₀₂b) +
      a₀₂ * (2 * p₀₃b + 2 * p₀₂b * p₁₁b) - 2 * p₂₀ * c₁) * Complex.I * (s : ℂ)
    let p₂₂ := (a₂₀ * (2 * p₁₂ + 2 * p₂₀ * p₀₂ + p₁₁ ^ 2) +
      a₁₁ * (p₂₀ * p₂₀b + p₁₁ * p₁₁b + p₀₂ * p₀₂b) +
      a₀₂ * (2 * p₁₂b + 2 * p₀₂b * p₂₀b + p₁₁b ^ 2) - p₁₁ * (c₁ + c₁b)) *
      Complex.I * (s : ℂ)
    let p₁₃ := (a₂₀ * (2 * p₀₃ + 2 * p₁₁ * p₀₂) +
      a₁₁ * (p₃₀b + p₁₂ + p₁₁ * p₂₀b + p₀₂ * p₁₁b) +
      a₀₂ * (2 * p₁₁b * p₂₀b) - 2 * p₀₂ * c₁b) * Complex.I * ((1 / 3 : ℝ) : ℂ) * (s : ℂ)
    let p₂₂b := starRingEnd ℂ p₂₂
    let p₁₃b := starRingEnd ℂ p₁₃
    (2 * a₂₀ * (p₂₂ + p₂₀ * p₁₂ + p₀₂ * p₃₀) +
      a₁₁ * (p₂₂b + p₃₁ + p₁₁ * p₁₂b + p₀₂ * p₀₃b + p₃₀ * p₂₀b + p₁₂ * p₀₂b) +
      2 * a₀₂ * (p₁₃b + p₁₁b * p₁₂b + p₂₀b * p₀₃b)).re =
      r * (r ^ 2 - 1 / 4) * s ^ 3 := by
  intro a₂₀ a₁₁ a₀₂ p₂₀ p₁₁ p₀₂ p₂₀b p₁₁b p₀₂b c₁ p₃₀ p₁₂ p₀₃ p₃₀b p₁₂b p₀₃b c₁b
    p₃₁ p₂₂ p₁₃ p₂₂b p₁₃b
  have hp20 : p₂₀ = ⟨-(r * s / 2), -(s / 4)⟩ := by
    apply Complex.ext <;> (simp [p₂₀, a₂₀]; ring)
  have hp11 : p₁₁ = ⟨-(r * s), s / 2⟩ := by
    (apply Complex.ext <;> simp [p₁₁, a₁₁]); ring
  have hp02 : p₀₂ = ⟨r * s / 6, s / 12⟩ := by
    apply Complex.ext <;> (simp [p₀₂, a₀₂]; ring)
  have hc1 : c₁ = ⟨0, -(s * (4 * r ^ 2 + 1) / 6)⟩ := by
    apply Complex.ext <;> (simp [c₁, p₁₁b, p₀₂b, hp20, hp11, hp02, a₂₀, a₁₁, a₀₂]; ring)
  have hp30 : p₃₀ = ⟨s ^ 2 * (4 * r ^ 2 - 1) / 12, r * s ^ 2 / 6⟩ := by
    apply Complex.ext <;> (simp [p₃₀, p₀₂b, hp20, hp02, a₂₀, a₁₁]; ring)
  have hp12 : p₁₂ = ⟨s ^ 2 * (4 * r ^ 2 - 1) / 12, -(7 * r * s ^ 2 / 6)⟩ := by
    apply Complex.ext <;> (simp [p₁₂, p₂₀b, p₁₁b, hp20, hp11, hp02, a₂₀, a₁₁, a₀₂]; ring)
  have hp03 : p₀₃ = ⟨-(s ^ 2 * (4 * r ^ 2 + 1) / 24), 0⟩ := by
    apply Complex.ext
    · simp [p₀₃, p₂₀b, hp20, hp02, a₁₁, a₀₂]; ring
    · simp only [p₀₃, p₂₀b, hp20, hp02, a₁₁, a₀₂, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hp31 : p₃₁ = ⟨r * s ^ 3 * (4 * r ^ 2 + 13) / 24, s ^ 3 * (52 * r ^ 2 + 1) / 48⟩ := by
    apply Complex.ext <;>
      (simp [p₃₁, p₁₂b, p₀₃b, p₁₁b, p₀₂b, hp30, hp12, hp03, hc1, hp20, hp11, hp02,
        a₂₀, a₁₁, a₀₂]; ring)
  have hp22 : p₂₂ = ⟨r * s ^ 3 * (8 * r ^ 2 - 25) / 36, s ^ 3 * (50 * r ^ 2 - 1) / 36⟩ := by
    apply Complex.ext <;>
      (simp [p₂₂, sq, p₁₂b, p₂₀b, p₁₁b, p₀₂b, c₁b, hp12, hc1, hp20, hp11, hp02,
        a₂₀, a₁₁, a₀₂]; ring)
  have hp13 : p₁₃ =
      ⟨-(r * s ^ 3 * (44 * r ^ 2 - 97) / 216), s ^ 3 * (388 * r ^ 2 - 11) / 432⟩ := by
    apply Complex.ext <;>
      (simp [p₁₃, p₃₀b, p₂₀b, p₁₁b, c₁b, hp30, hp12, hp03, hc1, hp20, hp11, hp02,
        a₂₀, a₁₁, a₀₂]; ring)
  simp [p₂₂b, p₁₃b, p₁₂b, p₀₃b, p₂₀b, p₀₂b, p₁₁b,
    hp31, hp22, hp13, hp30, hp12, hp03, hp20, hp11, hp02, a₂₀, a₁₁, a₀₂]
  ring

private lemma bautin_rat_simplify {α β w : ℝ} (hw : w ≠ 0) (hsq : w ^ 2 = -4 * α * β) :
    (β * w⁻¹) * ((β * w⁻¹) ^ 2 - 1 / 4) * (w⁻¹) ^ 3 = β ^ 2 * (α + β) / w ^ 6 := by
  have h1 : (β * w⁻¹) * ((β * w⁻¹) ^ 2 - 1 / 4) * (w⁻¹) ^ 3 =
      β * (4 * β ^ 2 - w ^ 2) / (4 * w ^ 6) := by
    field_simp [hw]
  rw [h1, hsq]
  field_simp [hw]
  ring

/-- Bautin degeneration of the first Lyapunov coefficient at `gam = 0, lam = 0` (`Section 2.3`,
line 263): for `IsMixed α β`, `(0, 0)` is a Hopf equilibrium of the division-free Eq. (4) system
`vectorField α β 0 0` with frequency `ω₀ = 2 * √(-α * β)` and vanishing first Lyapunov
coefficients `firstLyapunovGH = 0` and `firstLyapunovKuznetsov = 0`. Whenever `α + β ≠ 0`, this
coincides with `traceZeroEq α β 0 = (0, 0)`, `lambdaTr0 0 α β = 0`, `hopfOmega α β 0 = ω₀`, and
`vectorFieldMu α β 0 0`. -/
theorem bautin_at_zero {α β : ℝ} (hmix : IsMixed α β) :
    let ω₀ := 2 * Real.sqrt (-α * β)
    let J := jacobian α β 0 0
    IsEquilibrium α β 0 0 (0, 0) ∧
      0 < ω₀ ∧
      ODE.IsHopfLinear J ω₀ ∧
      ODE.firstLyapunovGH (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ = 0 ∧
      ODE.firstLyapunovKuznetsov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ = 0 ∧
      (α + β ≠ 0 →
        traceZeroEq α β 0 = (0, 0) ∧
        lambdaTr0 0 α β = 0 ∧
        hopfOmega α β 0 = ω₀ ∧
        ODE.firstLyapunovGH (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω₀ = 0 ∧
        ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω₀ = 0) := by
  intro ω₀ J
  have hpos : 0 < -α * β := by linarith [isMixed_iff.mp hmix]
  have hω₀_pos : 0 < ω₀ := by dsimp [ω₀]; positivity
  have heq0 : IsEquilibrium α β 0 0 (0, 0) := by
    rw [isEquilibrium_iff]; norm_num
  have hJ : ODE.IsHopfLinear J ω₀ := by
    refine ⟨hω₀_pos, by dsimp [J]; rw [jacobian_trace]; ring, ?_⟩
    dsimp [J, ω₀]; rw [jacobian_det, mul_pow, Real.sq_sqrt hpos.le]; ring
  have he₂ : ODE.hopfBasisSecond J ω₀ (1, 0) = (0, 2 * β / ω₀) := by
    dsimp only [J]; rw [ODE.hopfBasisSecond_apply]; ext <;> simp [div_eq_inv_mul]
  have hzero3 :
      ODE.hopfJetFst (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 3 0 = 0 ∧
      ODE.hopfJetFst (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 1 2 = 0 ∧
      ODE.hopfJetSnd (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 2 1 = 0 ∧
      ODE.hopfJetSnd (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 0 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_ge_three _ _ _ _ _ _ _ 3 0 (by omega),
        ODE.hopfCoordFst_def]
      simp only [Prod.fst_zero, Prod.snd_zero]; ring
    · rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_ge_three _ _ _ _ _ _ _ 1 2 (by omega),
        ODE.hopfCoordFst_def]
      simp only [Prod.fst_zero, Prod.snd_zero]; ring
    · rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_ge_three _ _ _ _ _ _ _ 2 1 (by omega),
        ODE.hopfCoordSnd_def]
      simp only [Prod.fst_zero, Prod.snd_zero]; ring
    · rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_ge_three _ _ _ _ _ _ _ 0 3 (by omega),
        ODE.hopfCoordSnd_def]
      simp only [Prod.fst_zero, Prod.snd_zero]; ring
  have hF11 : ODE.hopfJetFst (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 1 1 = 0 := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 1 1 rfl,
      ODE.hopfCoordFst_def, he₂]
    simp only [Nat.reduceEqDiff, ↓reduceIte]; ring
  have hF02 : ODE.hopfJetFst (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 0 2 = 0 := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 0 2 rfl,
      ODE.hopfCoordFst_def, he₂]
    simp only [Nat.reduceEqDiff, ↓reduceIte]; ring
  have hG20 : ODE.hopfJetSnd (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 2 0 = 0 := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 2 0 rfl,
      ODE.hopfCoordSnd_def]
    simp only [↓reduceIte]; ring
  have hG11 : ODE.hopfJetSnd (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 1 1 = 0 := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 1 1 rfl,
      ODE.hopfCoordSnd_def, he₂]
    simp only [Nat.reduceEqDiff, ↓reduceIte]; ring
  have hGH0 : ODE.firstLyapunovGH (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ = 0 := by
    rw [ODE.firstLyapunovGH_def, hzero3.1, hzero3.2.1, hzero3.2.2.1, hzero3.2.2.2,
      hF11, hF02, hG20, hG11]
    ring
  have hKuz0 : ODE.firstLyapunovKuznetsov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ = 0 := by
    rw [ODE.firstLyapunovKuznetsov_def, hGH0, mul_zero]
  refine ⟨heq0, hω₀_pos, hJ, hGH0, hKuz0, fun hab ↦ ?_⟩
  have hlam : lambdaTr0 0 α β = 0 := lambdaTr0_zero hab
  have hvf : vectorFieldMu α β 0 0 = vectorField α β 0 0 := by
    rw [vectorFieldMu_def, hlam, add_zero]
  have hom_eq : hopfOmega α β 0 = ω₀ := by
    rw [hopfOmega_apply]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_sub]
    have h1 : -(α * β * (α + β) ^ 2) = (α + β) ^ 2 * (-α * β) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    dsimp [ω₀]; field_simp [abs_ne_zero.mpr hab]
  have htr : traceZeroEq α β 0 = (0, 0) := by
    rw [traceZeroEq_apply]; ext <;> simp only [neg_zero, zero_div]
  exact ⟨htr, hlam, hom_eq, hvf ▸ hGH0, hvf ▸ hKuz0⟩

/-- Guarded trace-zero-coordinate corollary of `bautin_at_zero` at `gam = 0, mu = 0` when
`α + β ≠ 0`. -/
theorem bautin_traceZeroEq_at_zero {α β : ℝ} (hmix : IsMixed α β) (hab : α + β ≠ 0) :
    let ω₀ := 2 * Real.sqrt (-α * β)
    let J := jacobian α β 0 0
    traceZeroEq α β 0 = (0, 0) ∧
      lambdaTr0 0 α β = 0 ∧
      0 < ω₀ ∧
      ODE.IsHopfLinear J ω₀ ∧
      hopfOmega α β 0 = ω₀ ∧
      ODE.firstLyapunovGH (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω₀ = 0 ∧
      ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω₀ = 0 := by
  intro ω₀ J
  obtain ⟨_, hω₀_pos, hJ, _, _, hguard⟩ := bautin_at_zero hmix
  obtain ⟨htr, hlam, hom_eq, hGH0, hKuz0⟩ := hguard hab
  exact ⟨htr, hlam, hω₀_pos, hJ, hom_eq, hGH0, hKuz0⟩

/-- Exact closed-form evaluation of `ODE.bautinSecondLyapunov` at the Bautin point `(0, 0)` for
the division-free Eq. (4) system `gam = 0, lam = 0` (`Section 2.3`, line 263):
`ODE.bautinSecondLyapunov (vectorField α β 0 0) (0, 0) (1, 0) (jacobian α β 0 0) ω₀ =
β ^ 2 * (α + β) / ω₀ ^ 6 = -(α + β) / (64 * α ^ 3 * β)`, and when `α + β ≠ 0` the same
formulas hold for `vectorFieldMu α β 0 0` and `hopfOmega α β 0`. -/
theorem bautinSecondLyapunov_vectorField_zero {α β : ℝ} (hmix : IsMixed α β) :
    let ω₀ := 2 * Real.sqrt (-α * β)
    let J := jacobian α β 0 0
    ODE.bautinSecondLyapunov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ =
        β ^ 2 * (α + β) / ω₀ ^ 6 ∧
      ODE.bautinSecondLyapunov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ =
        -(α + β) / (64 * α ^ 3 * β) ∧
      (α + β ≠ 0 →
        ODE.bautinSecondLyapunov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J (hopfOmega α β 0) =
          β ^ 2 * (α + β) / (hopfOmega α β 0) ^ 6 ∧
        ODE.bautinSecondLyapunov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J (hopfOmega α β 0) =
          -(α + β) / (64 * α ^ 3 * β)) := by
  intro ω₀ J
  have hab_neg : α * β < 0 := isMixed_iff.mp hmix
  have hα : α ≠ 0 := left_ne_zero_of_mul hab_neg.ne
  have hβ : β ≠ 0 := right_ne_zero_of_mul hab_neg.ne
  obtain ⟨_, hω₀_pos, hJ, _, _, hguard⟩ := bautin_at_zero hmix
  have hω : ω₀ ≠ 0 := hω₀_pos.ne'
  have hω_sq : ω₀ ^ 2 = -4 * α * β := by
    have hd := hJ.2.2; rw [jacobian_det] at hd; change ω₀ ^ 2 = -4 * α * β; linarith
  have hf_cd : ContDiffAt ℝ ⊤ (vectorField α β 0 0) (0, 0) :=
    (contDiff_vectorField α β 0 0).contDiffAt
  have hhot : ∀ p r : ℕ, 3 ≤ p + r → p + r ≤ 5 →
      ODE.hopfComplexTaylorCoeff (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ p r = 0 := by
    intro p r hlo _
    refine ODE.hopfComplexTaylorCoeff_eq_zero_of_jets_zero (hf_cd.of_le le_top) fun j k hjk ↦ ?_
    have hz := iteratedFDeriv_vectorField_ge_three α β 0 0 (0, 0) (1, 0)
      (ODE.hopfBasisSecond J ω₀ (1, 0)) j k (by omega)
    rw [ODE.hopfJetFst_def, ODE.hopfJetSnd_def, hz, ODE.hopfCoordFst_def, ODE.hopfCoordSnd_def]
    simp only [Prod.fst_zero, Prod.snd_zero]
    constructor <;> ring
  have he₂ : ODE.hopfBasisSecond J ω₀ (1, 0) = (0, 2 * β / ω₀) := by
    dsimp only [J]; rw [ODE.hopfBasisSecond_apply]; ext <;> simp [div_eq_inv_mul]
  have hbdet : ODE.hopfBasisDet J ω₀ (1, 0) = 2 * β / ω₀ := by
    rw [ODE.hopfBasisDet_def, he₂]; ring
  have hF20 : ODE.hopfJetFst (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 2 0 = 2 := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 2 0 rfl,
      ODE.hopfCoordFst_def, he₂, hbdet]
    simp only [↓reduceIte]; field_simp [hω, hβ]; ring
  have hF11 : ODE.hopfJetFst (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 1 1 = 0 := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 1 1 rfl,
      ODE.hopfCoordFst_def, he₂]
    simp only [Nat.reduceEqDiff, ↓reduceIte]; ring
  have hF02 : ODE.hopfJetFst (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 0 2 = 0 := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 0 2 rfl,
      ODE.hopfCoordFst_def, he₂]
    simp only [Nat.reduceEqDiff, ↓reduceIte]; ring
  have hG20 : ODE.hopfJetSnd (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 2 0 = 0 := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 2 0 rfl,
      ODE.hopfCoordSnd_def]
    simp only [↓reduceIte]; ring
  have hG11 : ODE.hopfJetSnd (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 1 1 = 0 := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 1 1 rfl,
      ODE.hopfCoordSnd_def, he₂]
    simp only [Nat.reduceEqDiff, ↓reduceIte]; ring
  have hG02 : ODE.hopfJetSnd (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 0 2 = 4 * (β * ω₀⁻¹) := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 0 2 rfl,
      ODE.hopfCoordSnd_def, he₂, hbdet]
    simp only [Nat.reduceEqDiff, ↓reduceIte]; field_simp [hω, hβ]; ring
  have ha20 : ODE.hopfComplexTaylorCoeff (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 2 0 =
      ⟨1 / 4, -(β * ω₀⁻¹ / 2)⟩ := by
    rw [ODE.hopfComplexTaylorCoeff_two_zero (hf_cd.of_le le_top), hF20, hG20, hF02, hG02, hF11,
      hG11]
    exact complex_taylor_20_eval (β * ω₀⁻¹)
  have ha11 : ODE.hopfComplexTaylorCoeff (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 1 1 =
      ⟨1 / 2, β * ω₀⁻¹⟩ := by
    rw [ODE.hopfComplexTaylorCoeff_one_one (hf_cd.of_le le_top), hF20, hG20, hF02, hG02]
    exact complex_taylor_11_eval (β * ω₀⁻¹)
  have ha02 : ODE.hopfComplexTaylorCoeff (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ 0 2 =
      ⟨1 / 4, -(β * ω₀⁻¹ / 2)⟩ := by
    rw [ODE.hopfComplexTaylorCoeff_zero_two (hf_cd.of_le le_top), hF20, hG20, hF02, hG02, hF11,
      hG11]
    exact complex_taylor_02_eval (β * ω₀⁻¹)
  have hd2 : ∀ z : ℂ, z / ((2 : ℂ) * (Complex.I * (ω₀ : ℂ))) =
      -z * Complex.I * ((1 / 2 : ℝ) : ℂ) * ((ω₀⁻¹ : ℝ) : ℂ) := fun z ↦ by
    have h := div_mul_I_ofReal z 2 (by norm_num) hω
    simpa only [Complex.ofReal_ofNat, one_div] using h
  have hdn2 : ∀ z : ℂ, z / (-2 * (Complex.I * (ω₀ : ℂ))) =
      z * Complex.I * ((1 / 2 : ℝ) : ℂ) * ((ω₀⁻¹ : ℝ) : ℂ) := fun z ↦ by
    have h := div_mul_I_ofReal z (-2) (by norm_num) hω
    rw [Complex.ofReal_neg, Complex.ofReal_ofNat] at h
    rw [h, show ((-2 : ℝ)⁻¹ : ℝ) = -(1 / 2 : ℝ) by norm_num, Complex.ofReal_neg]; ring
  have hdn3 : ∀ z : ℂ, z / (-(3 : ℂ) * (Complex.I * (ω₀ : ℂ))) =
      z * Complex.I * ((1 / 3 : ℝ) : ℂ) * ((ω₀⁻¹ : ℝ) : ℂ) := fun z ↦ by
    have h := div_mul_I_ofReal z (-3) (by norm_num) hω
    rw [Complex.ofReal_neg, Complex.ofReal_ofNat] at h
    rw [h, show ((-3 : ℝ)⁻¹ : ℝ) = -(1 / 3 : ℝ) by norm_num, Complex.ofReal_neg]; ring
  have hdn4 : ∀ z : ℂ, z / (-4 * (Complex.I * (ω₀ : ℂ))) =
      z * Complex.I * ((1 / 4 : ℝ) : ℂ) * ((ω₀⁻¹ : ℝ) : ℂ) := fun z ↦ by
    have h := div_mul_I_ofReal z (-4) (by norm_num) hω
    rw [Complex.ofReal_neg, Complex.ofReal_ofNat] at h
    rw [h, show ((-4 : ℝ)⁻¹ : ℝ) = -(1 / 4 : ℝ) by norm_num, Complex.ofReal_neg]; ring
  have hmain : ODE.bautinSecondLyapunov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ =
      (β * ω₀⁻¹) * ((β * ω₀⁻¹) ^ 2 - 1 / 4) * (ω₀⁻¹) ^ 3 := by
    rw [ODE.bautinSecondLyapunov_quadratic _ _ _ _ _ hhot, ha20, ha11, ha02]
    simp only [div_I_ofReal _ hω, div_neg_I_ofReal _ hω, hd2, hdn2, hdn3, hdn4]
    exact bautin_quadratic_re_eval (β * ω₀⁻¹) ω₀⁻¹
  have h1 : ODE.bautinSecondLyapunov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ =
      β ^ 2 * (α + β) / ω₀ ^ 6 := by
    rw [hmain]; exact bautin_rat_simplify hω hω_sq
  have h2 : β ^ 2 * (α + β) / ω₀ ^ 6 = -(α + β) / (64 * α ^ 3 * β) := by
    have hω6 : ω₀ ^ 6 = -64 * α ^ 3 * β ^ 3 := by
      calc ω₀ ^ 6 = (ω₀ ^ 2) ^ 3 := by ring
        _ = (-4 * α * β) ^ 3 := by rw [hω_sq]
        _ = -64 * α ^ 3 * β ^ 3 := by ring
    rw [hω6]; field_simp [hα, hβ]
  refine ⟨h1, h1.trans h2, fun hab ↦ ?_⟩
  obtain ⟨_, hlam, hom_eq, _, _⟩ := hguard hab
  have hvf : vectorFieldMu α β 0 0 = vectorField α β 0 0 := by
    rw [vectorFieldMu_def, hlam, add_zero]
  rw [hvf, hom_eq]
  exact ⟨h1, h1.trans h2⟩

/-- Guarded `vectorFieldMu α β 0 0` corollary of `bautinSecondLyapunov_vectorField_zero` when
`α + β ≠ 0`. -/
theorem bautinSecondLyapunov_vectorFieldMu_zero {α β : ℝ} (hmix : IsMixed α β)
    (hab : α + β ≠ 0) :
    let ω₀ := 2 * Real.sqrt (-α * β)
    let J := jacobian α β 0 0
    ODE.bautinSecondLyapunov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω₀ =
        β ^ 2 * (α + β) / ω₀ ^ 6 ∧
      ODE.bautinSecondLyapunov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω₀ =
        -(α + β) / (64 * α ^ 3 * β) ∧
      ODE.bautinSecondLyapunov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J (hopfOmega α β 0) =
        β ^ 2 * (α + β) / (hopfOmega α β 0) ^ 6 := by
  intro ω₀ J
  obtain ⟨h1, h2, hguard⟩ := bautinSecondLyapunov_vectorField_zero hmix
  have hvf : vectorFieldMu α β 0 0 = vectorField α β 0 0 := by
    rw [vectorFieldMu_def, lambdaTr0_zero hab, add_zero]
  exact ⟨hvf ▸ h1, hvf ▸ h2, (hguard hab).1⟩

/-- Nonvanishing characterization of the Bautin second Lyapunov coefficient (`Section 2.3`, line
263): for `IsMixed α β`, `ODE.bautinSecondLyapunov` of the division-free Eq. (4) system
`vectorField α β 0 0` is nonzero iff `α + β ≠ 0`, equivalently iff `β ≠ α ∧ β ≠ -α`, and is
strictly positive in the canonical mixed half-plane `0 < α + β` (where `vectorFieldMu α β 0 0`
and `hopfOmega α β 0` are well-defined and agree). -/
theorem bautinSecondLyapunov_ne_zero_iff {α β : ℝ} (hmix : IsMixed α β) :
    let ω₀ := 2 * Real.sqrt (-α * β)
    let J := jacobian α β 0 0
    (ODE.bautinSecondLyapunov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ ≠ 0 ↔ α + β ≠ 0) ∧
    (ODE.bautinSecondLyapunov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ ≠ 0 ↔
      β ≠ α ∧ β ≠ -α) ∧
    (0 < α + β →
      0 < ODE.bautinSecondLyapunov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ ∧
      0 < ODE.bautinSecondLyapunov (vectorFieldMu α β 0 0) (0, 0) (1, 0)
        J (hopfOmega α β 0)) := by
  intro ω₀ J
  have hab_neg : α * β < 0 := isMixed_iff.mp hmix
  have hβ : β ≠ 0 := right_ne_zero_of_mul hab_neg.ne
  obtain ⟨_, hω₀_pos, _, _, _, hguard⟩ := bautin_at_zero hmix
  obtain ⟨h1, _, h3⟩ := bautinSecondLyapunov_vectorField_zero hmix
  have hiff1 : ODE.bautinSecondLyapunov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ ≠ 0 ↔
      α + β ≠ 0 := by
    rw [h1, ne_eq, div_eq_zero_iff, or_iff_left (pow_ne_zero 6 hω₀_pos.ne'), mul_eq_zero,
      or_iff_right (pow_ne_zero 2 hβ)]
  have hne_same : β ≠ α := fun h ↦ by rw [h] at hab_neg; nlinarith [sq_nonneg α]
  have hiff2 : α + β ≠ 0 ↔ β ≠ α ∧ β ≠ -α :=
    ⟨fun h ↦ ⟨hne_same, fun hneg ↦ h (by linarith)⟩, fun ⟨_, hneg⟩ h0 ↦ hneg (by linarith)⟩
  refine ⟨hiff1, hiff1.trans hiff2, fun hadd ↦ ?_⟩
  have hpos_vf : 0 < ODE.bautinSecondLyapunov (vectorField α β 0 0) (0, 0) (1, 0) J ω₀ := by
    rw [h1]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hβ) hadd) (pow_pos hω₀_pos 6)
  have hpos_mu :
      0 < ODE.bautinSecondLyapunov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J (hopfOmega α β 0) := by
    rw [(h3 hadd.ne').1]
    have hom_pos : 0 < hopfOmega α β 0 := by
      rw [(hguard hadd.ne').2.2.1]; exact hω₀_pos
    exact div_pos (mul_pos (sq_pos_of_ne_zero hβ) hadd) (pow_pos hom_pos 6)
  exact ⟨hpos_vf, hpos_mu⟩

/-- Concrete Figure 2 Bautin benchmark witness at `(α, β) = (31 / 10, -13 / 10)`: at
`gam = 0, lam = 0` (equivalently `gam = 0, mu = 0`), `firstLyapunovGH = 0`,
`firstLyapunovKuznetsov = 0`, and strictly positive second Lyapunov coefficient
`ODE.bautinSecondLyapunov = 1125 / 1549132 > 0`. -/
theorem mixed_bautin_benchmark_witness :
    let α : ℝ := 31 / 10
    let β : ℝ := -13 / 10
    let ω := hopfOmega α β 0
    let J := jacobian α β 0 0
    IsMixed α β ∧
      ODE.IsHopfLinear J ω ∧
      ODE.firstLyapunovGH (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω = 0 ∧
      ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω = 0 ∧
      ODE.bautinSecondLyapunov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω = 1125 / 1549132 ∧
      0 < ODE.bautinSecondLyapunov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω := by
  intro α β ω J
  have hmix : IsMixed α β := by rw [isMixed_iff]; norm_num [α, β]
  have hab : α + β ≠ 0 := by norm_num [α, β]
  obtain ⟨_, _, _, hJ0, hom_eq, hGH0, hKuz0⟩ := bautin_traceZeroEq_at_zero hmix hab
  obtain ⟨_, hrat, _⟩ := bautinSecondLyapunov_vectorFieldMu_zero hmix hab
  have hω_eq : ω = 2 * Real.sqrt (-α * β) := hom_eq
  have hval : ODE.bautinSecondLyapunov (vectorFieldMu α β 0 0) (0, 0) (1, 0) J ω =
      1125 / 1549132 := by
    rw [hω_eq, hrat]; norm_num [α, β]
  exact ⟨hmix, hω_eq ▸ hJ0, hω_eq ▸ hGH0, hω_eq ▸ hKuz0, hval, by rw [hval]; norm_num⟩

end BautinPointAndSecondLyapunov

end Papers.arxiv_2605_03557

end
