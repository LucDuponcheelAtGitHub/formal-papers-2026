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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_03557.Equilibria

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Mutualistic Neutral-Saddle Obstruction, Takens–Bogdanov Locus, Saddle-Node Curves, and Cusp

Formalization under standard Lean axioms of the neutral-saddle obstruction in the mutualistic
regime, the Takens–Bogdanov codimension-two locus and nilpotent Jordan block, the rational
saddle-node parametrization and branch disjointness, saddle-node tangency to the Hopf line at
Takens–Bogdanov points, and the real cube-root cusp locus from Sections 1, 2.3, 2.4, and 4.3 of
`arXiv:2605.03557v1` (`main-new.tex` in `arXiv:2605.03557`):

1. **Mutualistic no-Hopf and no-Takens–Bogdanov obstruction (Section 2.3, line 245; Section 3)**:
   `jacobian_det_neg_of_trace_zero_mutualistic` and `mutualistic_no_hopf_or_takensBogdanov` show
   that when `IsMutualistic α β`, every trace-zero point satisfies
   `det J = -4 * (x ^ 2 + α * β) < 0`, ruling out Hopf (`det > 0`) and Takens–Bogdanov (`det = 0`)
   equilibria in both `vectorField` and `vectorFieldMu`.
2. **Takens–Bogdanov locus Eq. (10) and nilpotent Jordan block (Section 1, line 112;
   Section 2.3, lines 247–253)**: `gammaTBPos`, `gammaTBNeg`, sign/interval dichotomies across
   `0 < α + β` vs. `α + β < 0`, exact characterizations `isTakensBogdanov_iff` and
   `isTakensBogdanov_mu_iff`, and rank-1 nilpotent Jordan structure
   `takensBogdanov_nilpotent_jordan`.
3. **Saddle-node locus parametrization and branch disjointness (Section 2.4, lines 276–282)**:
   `snLambda`, `snGamma`, `snY`, `snMu`, soundness and completeness on `x ≠ 0`
   (`snParam_isEquilibrium_and_det_zero`, `isEquilibrium_and_det_zero_iff_snParam`), global
   injectivity `snParam_injective_of_mul_ne_zero`, and disjointness `disjoint_snParam_pos_neg` of
   the `x > 0` and `x < 0` curves in `(lam, gam)`- and `(mu, gam)`-spaces.
4. **Saddle-node derivatives, Takens–Bogdanov tangency, and cusp locus Eq. (13)
   (Section 2.4, lines 284–288; Section 4, lines 393, 475, 487)**: derivatives
   `hasDerivAt_snLambda` and `hasDerivAt_snGamma`, horizontal `μ = 0` tangency
   `snCurve_tangent_to_hopf_at_TB`, real cube-root cusp definitions `cuspX`, `cuspLambda`,
   `cuspGamma`, non-degenerate triple-root characterization `eqQuarticX_triple_root_iff_cusp`,
   distinctness `cusp_ne_takensBogdanov`, and concrete Figure 1 / Figure 2 benchmark witnesses.

## Main declarations

- `Papers.arxiv_2605_03557.jacobian_det_neg_of_trace_zero_mutualistic`,
  `Papers.arxiv_2605_03557.mutualistic_no_hopf_or_takensBogdanov`.
- `Papers.arxiv_2605_03557.gammaTBPos`, `Papers.arxiv_2605_03557.gammaTBNeg`,
  `Papers.arxiv_2605_03557.gammaTB_ordering_of_add_pos`,
  `Papers.arxiv_2605_03557.gammaTB_ordering_of_add_neg`,
  `Papers.arxiv_2605_03557.abs_lt_gammaTB_iff_sq_lt`,
  `Papers.arxiv_2605_03557.isTakensBogdanov_iff`,
  `Papers.arxiv_2605_03557.isTakensBogdanov_mu_iff`,
  `Papers.arxiv_2605_03557.takensBogdanov_nilpotent_jordan`.
- `Papers.arxiv_2605_03557.snLambda`, `Papers.arxiv_2605_03557.snGamma`,
  `Papers.arxiv_2605_03557.snY`, `Papers.arxiv_2605_03557.snMu`,
  `Papers.arxiv_2605_03557.snParam_isEquilibrium_and_det_zero`,
  `Papers.arxiv_2605_03557.isEquilibrium_and_det_zero_iff_snParam`,
  `Papers.arxiv_2605_03557.snParam_injective_of_mul_ne_zero`,
  `Papers.arxiv_2605_03557.disjoint_snParam_pos_neg`.
- `Papers.arxiv_2605_03557.hasDerivAt_snLambda`,
  `Papers.arxiv_2605_03557.hasDerivAt_snGamma`,
  `Papers.arxiv_2605_03557.snCurve_tangent_to_hopf_at_TB`,
  `Papers.arxiv_2605_03557.cuspX`, `Papers.arxiv_2605_03557.cuspLambda`,
  `Papers.arxiv_2605_03557.cuspGamma`,
  `Papers.arxiv_2605_03557.deriv_snParam_eq_zero_iff_cuspX`,
  `Papers.arxiv_2605_03557.eqQuarticX_triple_root_iff_cusp`,
  `Papers.arxiv_2605_03557.cusp_ne_takensBogdanov`,
  `Papers.arxiv_2605_03557.mutualistic_cusp_witness`,
  `Papers.arxiv_2605_03557.mixed_cusp_and_tb_witness`.

## Source correspondence

- Section 1 (`main-new.tex`, line 112) & Section 2.3 (Eq. (10),
  lines 245–253): mutualistic neutral-saddle bound, Takens–Bogdanov locus, and rank-1 Jordan
  block.
- Section 2.4 (Eq. (13), `main-new.tex`, lines 276–288): saddle-node rational
  parametrization, disjoint `x > 0` and `x < 0` curves, and cusp bifurcation locus.
- Section 4 & Section 4.3 (`main-new.tex`, lines 390–393, 475, 487): tangency of the saddle-node
  curve to the Hopf line `μ = 0` at Takens–Bogdanov points and codimension-two loci.

## Formalization Notes

- Section 2.3, lines 250–253 & 272 (Eq. (10)): when `α * β < 0` and `α + β < 0`,
  `gammaTBPos α β < 0 < gammaTBNeg α β`, making `(gammaTBNeg α β, gammaTBPos α β)` empty; the
  sign-invariant Hopf locus is `|γ| < √(-α * β) * |α + β|` (`gammaTB_ordering_of_add_neg`,
  `abs_lt_gammaTB_iff_sq_lt`; see `README.md#formalization-notes`, Item 4).
- Section 2.4, lines 285–286 (Eq. (13)): `cuspLambda` and `cuspGamma` formalize the real
  cube-root-squared powers `α ^ (2 / 3)` and `β ^ (2 / 3)` as `|α| ^ (2 / 3 : ℝ)` and
  `|β| ^ (2 / 3 : ℝ)` so that negative `β` in the mixed regime evaluates to `(∛β)^2 > 0` rather
  than Lean's complex-branch `Real.rpow` value (coinciding verbatim with `α ^ (2 / 3 : ℝ)` and
  `β ^ (2 / 3 : ℝ)` on `0 ≤ α, 0 ≤ β` via `cuspLambda_of_nonneg` and `cuspGamma_of_nonneg`; see
  `README.md#formalization-notes`, Item 9).
-/

public section

open Filter Matrix Polynomial Set Topology

namespace Papers.arxiv_2605_03557

/-! ### 1. Mutualistic No-Hopf and No-Takens–Bogdanov Obstruction -/

section MutualisticObstruction

/-- In the mutualistic regime `IsMutualistic α β`, any point `p` with zero Jacobian trace has
`(jacobian α β p.1 p.2).det = -4 * (p.1 ^ 2 + α * β) < 0`. -/
theorem jacobian_det_neg_of_trace_zero_mutualistic {α β : ℝ} (hm : IsMutualistic α β)
    {p : ℝ × ℝ} (htr : (jacobian α β p.1 p.2).trace = 0) :
    (jacobian α β p.1 p.2).det = -4 * (p.1 ^ 2 + α * β) ∧
      (jacobian α β p.1 p.2).det < 0 := by
  have hy : p.2 = -p.1 := by rw [jacobian_trace] at htr; linarith
  have hdet : (jacobian α β p.1 p.2).det = -4 * (p.1 ^ 2 + α * β) := by
    rw [jacobian_det, hy]; ring
  have hab : 0 < α * β := isMutualistic_iff.mp hm
  exact ⟨hdet, by rw [hdet]; nlinarith [sq_nonneg p.1]⟩

/-- Mutualistic neutral-saddle theorem: when `IsMutualistic α β`, every trace-zero equilibrium of
`vectorField` is a Lyapunov-unstable hyperbolic neutral saddle (`det J < 0`), and neither Hopf
(`trace = 0 ∧ 0 < det`) nor Takens–Bogdanov (`trace = 0 ∧ det = 0`) equilibria exist in
`vectorField` or `vectorFieldMu`. -/
theorem mutualistic_no_hopf_or_takensBogdanov {α β : ℝ} (hm : IsMutualistic α β) :
    (∀ (lam gam : ℝ) (p : ℝ × ℝ),
      IsEquilibrium α β lam gam p → (jacobian α β p.1 p.2).trace = 0 →
        (jacobian α β p.1 p.2).det < 0 ∧ ¬ ODE.IsLyapunovStable (vectorField α β lam gam) p) ∧
    (∀ (lam gam : ℝ) (p : ℝ × ℝ),
      ¬ (IsEquilibrium α β lam gam p ∧ (jacobian α β p.1 p.2).trace = 0 ∧
        0 ≤ (jacobian α β p.1 p.2).det)) ∧
    (∀ (mu gam : ℝ) (p : ℝ × ℝ),
      ¬ (vectorFieldMu α β mu gam p = 0 ∧ (jacobian α β p.1 p.2).trace = 0 ∧
        0 ≤ (jacobian α β p.1 p.2).det)) := by
  refine ⟨fun lam gam p heq htr ↦ ?_, fun _ _ p ⟨_, htr, hdet⟩ ↦ ?_,
    fun _ _ p ⟨_, htr, hdet⟩ ↦ ?_⟩
  · have hneg := (jacobian_det_neg_of_trace_zero_mutualistic hm htr).2
    exact ⟨hneg, not_isLyapunovStable_of_det_neg heq hneg⟩
  · linarith [(jacobian_det_neg_of_trace_zero_mutualistic hm htr).2]
  · linarith [(jacobian_det_neg_of_trace_zero_mutualistic hm htr).2]

end MutualisticObstruction

/-! ### 2. Takens–Bogdanov Locus and Nilpotent Jordan Block -/

section TakensBogdanov

/-- Upper/positive-branch Takens–Bogdanov parameter `γ_{TB+} = √(-α * β) * (α + β)`. -/
noncomputable def gammaTBPos (α β : ℝ) : ℝ := Real.sqrt (-α * β) * (α + β)

/-- Function-level defining equality for `gammaTBPos`. -/
theorem gammaTBPos_def (α : ℝ) :
    gammaTBPos α = fun β : ℝ ↦ Real.sqrt (-α * β) * (α + β) := by rfl

/-- Pointwise evaluation of `gammaTBPos`. -/
@[simp, grind =] theorem gammaTBPos_apply (α β : ℝ) :
    gammaTBPos α β = Real.sqrt (-α * β) * (α + β) := by rfl

/-- Lower/negative-branch Takens–Bogdanov parameter `γ_{TB-} = -√(-α * β) * (α + β)`. -/
noncomputable def gammaTBNeg (α β : ℝ) : ℝ := -Real.sqrt (-α * β) * (α + β)

/-- Function-level defining equality for `gammaTBNeg`. -/
theorem gammaTBNeg_def (α : ℝ) :
    gammaTBNeg α = fun β : ℝ ↦ -Real.sqrt (-α * β) * (α + β) := by rfl

/-- Pointwise evaluation of `gammaTBNeg`. -/
@[simp, grind =] theorem gammaTBNeg_apply (α β : ℝ) :
    gammaTBNeg α β = -Real.sqrt (-α * β) * (α + β) := by rfl

/-- Sign relation `gammaTBNeg α β = -gammaTBPos α β`. -/
theorem gammaTBNeg_eq_neg_gammaTBPos (α β : ℝ) :
    gammaTBNeg α β = -gammaTBPos α β := by
  simp only [gammaTBNeg_apply, gammaTBPos_apply, neg_mul]

/-- Ordering of `gammaTBNeg` and `gammaTBPos` in the canonical mixed half-plane `0 < α + β`. -/
theorem gammaTB_ordering_of_add_pos {α β : ℝ} (hmix : IsMixed α β) (hadd : 0 < α + β) :
    gammaTBNeg α β < 0 ∧ 0 < gammaTBPos α β ∧ gammaTBNeg α β < gammaTBPos α β := by
  have hs : 0 < Real.sqrt (-α * β) :=
    Real.sqrt_pos.mpr (by linarith [isMixed_iff.mp hmix])
  have hpos : 0 < gammaTBPos α β := by rw [gammaTBPos_apply]; exact mul_pos hs hadd
  have hneg : gammaTBNeg α β < 0 := by rw [gammaTBNeg_eq_neg_gammaTBPos]; linarith
  exact ⟨hneg, hpos, hneg.trans hpos⟩

/-- Reversed ordering of `gammaTBPos` and `gammaTBNeg` when `IsMixed α β` and `α + β < 0`. -/
theorem gammaTB_ordering_of_add_neg {α β : ℝ} (hmix : IsMixed α β) (hadd : α + β < 0) :
    0 < gammaTBNeg α β ∧ gammaTBPos α β < 0 ∧ gammaTBPos α β < gammaTBNeg α β := by
  have hs : 0 < Real.sqrt (-α * β) :=
    Real.sqrt_pos.mpr (by linarith [isMixed_iff.mp hmix])
  have hneg : gammaTBPos α β < 0 := by
    rw [gammaTBPos_apply]; exact mul_neg_of_pos_of_neg hs hadd
  have hpos : 0 < gammaTBNeg α β := by rw [gammaTBNeg_eq_neg_gammaTBPos]; linarith
  exact ⟨hpos, hneg, hneg.trans hpos⟩

/-- Equivalence between `|gam| < √(-α * β) * |α + β|`, `gam ^ 2 < -α * β * (α + β) ^ 2`, and (when
`0 < α + β`) `gammaTBNeg α β < gam < gammaTBPos α β`. -/
theorem abs_lt_gammaTB_iff_sq_lt {α β : ℝ} (hmix : IsMixed α β) (gam : ℝ) :
    (|gam| < Real.sqrt (-α * β) * |α + β| ↔ gam ^ 2 < -α * β * (α + β) ^ 2) ∧
    (0 < α + β →
      (gam ^ 2 < -α * β * (α + β) ^ 2 ↔ gammaTBNeg α β < gam ∧ gam < gammaTBPos α β)) := by
  have hnn : 0 ≤ -α * β := by linarith [isMixed_iff.mp hmix]
  have hrhs_nn : 0 ≤ Real.sqrt (-α * β) * |α + β| := by positivity
  have hsq_eq : (Real.sqrt (-α * β) * |α + β|) ^ 2 = -α * β * (α + β) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), sq_abs]
  have hiff1 : |gam| < Real.sqrt (-α * β) * |α + β| ↔ gam ^ 2 < -α * β * (α + β) ^ 2 := by
    rw [← hsq_eq, ← sq_abs gam]
    exact ⟨fun h ↦ by nlinarith [abs_nonneg gam], fun h ↦ by nlinarith [abs_nonneg gam, hrhs_nn]⟩
  refine ⟨hiff1, fun hadd ↦ ?_⟩
  rw [← hiff1, abs_of_pos hadd, abs_lt, ← gammaTBPos_apply, ← gammaTBNeg_eq_neg_gammaTBPos]

/-- Exact Takens–Bogdanov equilibrium characterization (Eq. (10)): when `IsMixed α β` and
`α + β ≠ 0`, `p` is an equilibrium of `vectorField α β lam gam` with `trace = 0` and `det = 0` iff
`lam = lambdaTr0 gam α β` and `(gam, p)` is one of the two Takens–Bogdanov pairs. -/
theorem isTakensBogdanov_iff {α β : ℝ} (hmix : IsMixed α β) (hab : α + β ≠ 0)
    (lam gam : ℝ) (p : ℝ × ℝ) :
    (IsEquilibrium α β lam gam p ∧ (jacobian α β p.1 p.2).trace = 0 ∧
        (jacobian α β p.1 p.2).det = 0) ↔
      lam = lambdaTr0 gam α β ∧
        ((gam = gammaTBPos α β ∧ p = (-Real.sqrt (-α * β), Real.sqrt (-α * β))) ∨
         (gam = gammaTBNeg α β ∧ p = (Real.sqrt (-α * β), -Real.sqrt (-α * β)))) := by
  have hnn : 0 ≤ -α * β := by linarith [isMixed_iff.mp hmix]
  rw [← and_assoc, isEquilibrium_and_trace_zero_iff hab lam gam p]
  constructor
  · rintro ⟨⟨hp, hlam⟩, hdet⟩
    rw [hp, jacobian_det] at hdet
    have hsq : gam ^ 2 = (Real.sqrt (-α * β) * (α + β)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn]
      have hclear : 4 * ((-gam / (α + β)) * (gam / (α + β)) - α * β) * (α + β) ^ 2 =
          -4 * (gam ^ 2 + α * β * (α + β) ^ 2) := by field_simp [hab]; ring
      rw [hdet, zero_mul] at hclear
      linarith
    refine ⟨hlam, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      refine ⟨hpos, ?_⟩
      rw [hp, hpos]; ext <;> dsimp <;> field_simp [hab]
    · right
      refine ⟨by rw [gammaTBNeg_apply]; linarith, ?_⟩
      rw [hp, hneg]; ext <;> dsimp <;> field_simp [hab]
  · rintro ⟨hlam, ⟨hgam, hp⟩ | ⟨hgam, hp⟩⟩
    · have hp' : p = (-gam / (α + β), gam / (α + β)) := by
        rw [hp, hgam, gammaTBPos_apply]; ext <;> dsimp <;> field_simp [hab]
      refine ⟨⟨hp', hlam⟩, ?_⟩
      rw [hp, jacobian_det]; dsimp
      have hsq : Real.sqrt (-α * β) * Real.sqrt (-α * β) = -α * β := Real.mul_self_sqrt hnn
      linear_combination -4 * hsq
    · have hp' : p = (-gam / (α + β), gam / (α + β)) := by
        rw [hp, hgam, gammaTBNeg_apply]; ext <;> dsimp <;> field_simp [hab]
      refine ⟨⟨hp', hlam⟩, ?_⟩
      rw [hp, jacobian_det]; dsimp
      have hsq : Real.sqrt (-α * β) * Real.sqrt (-α * β) = -α * β := Real.mul_self_sqrt hnn
      linear_combination -4 * hsq

/-- Shifted-parameter Takens–Bogdanov characterization: when `IsMixed α β` and `α + β ≠ 0`, `p` is
an equilibrium of `vectorFieldMu α β mu gam` with `trace = 0` and `det = 0` iff `mu = 0` and
`(gam, p)` is one of the two Takens–Bogdanov pairs. -/
theorem isTakensBogdanov_mu_iff {α β : ℝ} (hmix : IsMixed α β) (hab : α + β ≠ 0)
    (mu gam : ℝ) (p : ℝ × ℝ) :
    (vectorFieldMu α β mu gam p = 0 ∧ (jacobian α β p.1 p.2).trace = 0 ∧
        (jacobian α β p.1 p.2).det = 0) ↔
      mu = 0 ∧
        ((gam = gammaTBPos α β ∧ p = (-Real.sqrt (-α * β), Real.sqrt (-α * β))) ∨
         (gam = gammaTBNeg α β ∧ p = (Real.sqrt (-α * β), -Real.sqrt (-α * β)))) := by
  rw [vectorFieldMu_def, ← isEquilibrium_def,
    isTakensBogdanov_iff hmix hab (mu + lambdaTr0 gam α β) gam p]
  exact ⟨fun ⟨hm, h⟩ ↦ ⟨by linarith, h⟩, fun ⟨hm, h⟩ ↦ ⟨by linarith, h⟩⟩

/-- Rank-1 nilpotent Jordan structure at Takens–Bogdanov points vs. geometric-multiplicity-two
uncoupled interaction (`Section 1`, line 112): for `IsMixed α β` and
`p = (∓√(-α * β), ±√(-α * β))`, `J := jacobian α β p.1 p.2` satisfies `J ≠ 0` and `J * J = 0`
(geometric multiplicity `1`), whereas `(α, β, x, y) = (0, 0, 0, 0)` has `jacobian 0 0 0 0 = 0`
(geometric multiplicity `2`). -/
theorem takensBogdanov_nilpotent_jordan {α β : ℝ} (hmix : IsMixed α β) {p : ℝ × ℝ}
    (hp : p = (-Real.sqrt (-α * β), Real.sqrt (-α * β)) ∨
          p = (Real.sqrt (-α * β), -Real.sqrt (-α * β))) :
    let J := jacobian α β p.1 p.2
    J ≠ 0 ∧ J * J = 0 ∧ J ^ 2 = 0 ∧
      (∃ w : Fin 2 → ℝ, J *ᵥ w ≠ 0) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J *ᵥ v = 0) ∧
      jacobian 0 0 0 0 = 0 := by
  intro J
  have hab_neg : α * β < 0 := isMixed_iff.mp hmix
  have hα : α ≠ 0 := left_ne_zero_of_mul hab_neg.ne
  have hJ_ne : J ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    dsimp [J] at h01
    rw [jacobian_zero_one] at h01
    exact mul_ne_zero two_ne_zero hα h01
  have hsq_s : Real.sqrt (-α * β) * Real.sqrt (-α * β) = -α * β :=
    Real.mul_self_sqrt (by linarith)
  have htd : J.trace = 0 ∧ J.det = 0 := by
    rcases hp with rfl | rfl <;>
      exact ⟨by dsimp [J]; rw [jacobian_trace]; ring,
        by dsimp [J]; rw [jacobian_det]; linear_combination -4 * hsq_s⟩
  obtain ⟨hnil, _, hdich⟩ := double_zero_eigenvalue_dichotomy J
  have hJ2 : J ^ 2 = 0 := hnil.mp htd
  rcases hdich htd with ⟨h0, _⟩ | ⟨_, _, hw, hv⟩
  · exact (hJ_ne h0).elim
  · refine ⟨hJ_ne, by rwa [← sq], hJ2, hw, hv, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp

end TakensBogdanov

/-! ### 3. Saddle-Node Locus Parametrization and Branch Disjointness -/

section SaddleNodeParametrization

/-- Rational `λ`-component of the saddle-node bifurcation curve parametrized by `x ≠ 0`. -/
noncomputable def snLambda (α β x : ℝ) : ℝ :=
  x ^ 2 / 2 + β * x + α ^ 2 * β / x + α ^ 2 * β ^ 2 / (2 * x ^ 2)

/-- Function-level defining equality for `snLambda`. -/
theorem snLambda_def (α β : ℝ) :
    snLambda α β = fun x : ℝ ↦
      x ^ 2 / 2 + β * x + α ^ 2 * β / x + α ^ 2 * β ^ 2 / (2 * x ^ 2) := by rfl

/-- Pointwise evaluation of `snLambda`. -/
@[simp, grind =] theorem snLambda_apply (α β x : ℝ) :
    snLambda α β x = x ^ 2 / 2 + β * x + α ^ 2 * β / x + α ^ 2 * β ^ 2 / (2 * x ^ 2) := by rfl

/-- Rational `γ`-component of the saddle-node bifurcation curve parametrized by `x ≠ 0`. -/
noncomputable def snGamma (α β x : ℝ) : ℝ :=
  x ^ 2 / 2 - β * x + α ^ 2 * β / x - α ^ 2 * β ^ 2 / (2 * x ^ 2)

/-- Function-level defining equality for `snGamma`. -/
theorem snGamma_def (α β : ℝ) :
    snGamma α β = fun x : ℝ ↦
      x ^ 2 / 2 - β * x + α ^ 2 * β / x - α ^ 2 * β ^ 2 / (2 * x ^ 2) := by rfl

/-- Pointwise evaluation of `snGamma`. -/
@[simp, grind =] theorem snGamma_apply (α β x : ℝ) :
    snGamma α β x = x ^ 2 / 2 - β * x + α ^ 2 * β / x - α ^ 2 * β ^ 2 / (2 * x ^ 2) := by rfl

/-- Rational `y`-coordinate `α * β / x` of the saddle-node equilibrium at `x ≠ 0`. -/
noncomputable def snY (α β x : ℝ) : ℝ := α * β / x

/-- Function-level defining equality for `snY`. -/
theorem snY_def (α β : ℝ) : snY α β = fun x : ℝ ↦ α * β / x := by rfl

/-- Pointwise evaluation of `snY`. -/
@[simp, grind =] theorem snY_apply (α β x : ℝ) : snY α β x = α * β / x := by rfl

/-- Shifted `μ`-component `muParam α β (snLambda α β x) (snGamma α β x)` of the saddle-node curve.
-/
noncomputable def snMu (α β x : ℝ) : ℝ :=
  muParam α β (snLambda α β x) (snGamma α β x)

/-- Function-level defining equality for `snMu`. -/
theorem snMu_def (α β : ℝ) :
    snMu α β = fun x : ℝ ↦ muParam α β (snLambda α β x) (snGamma α β x) := by rfl

/-- Pointwise evaluation of `snMu` in terms of `muParam`, `snLambda`, and `snGamma`. -/
@[simp, grind =] theorem snMu_apply (α β x : ℝ) :
    snMu α β x = muParam α β (snLambda α β x) (snGamma α β x) := by rfl

private lemma snLambda_add_snGamma (α β x : ℝ) :
    snLambda α β x + snGamma α β x = x ^ 2 + 2 * (α ^ 2 * β / x) := by
  rw [snLambda_apply, snGamma_apply]; ring

private lemma snLambda_sub_snGamma (α β x : ℝ) :
    snLambda α β x - snGamma α β x = 2 * β * x + 2 * (α ^ 2 * β ^ 2 / (2 * x ^ 2)) := by
  rw [snLambda_apply, snGamma_apply]; ring

/-- Soundness of the saddle-node parametrization on `x ≠ 0`: `(x, snY α β x)` is a degenerate
equilibrium (`det J = 0`) of `vectorField α β (snLambda α β x) (snGamma α β x)` and `x` is a
multiple root of `eqQuarticX`. -/
theorem snParam_isEquilibrium_and_det_zero (α β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    let lam := snLambda α β x
    let gam := snGamma α β x
    IsEquilibrium α β lam gam (x, snY α β x) ∧
      (jacobian α β x (snY α β x)).det = 0 ∧
      (eqQuarticX α β lam gam).eval x = 0 ∧
      (Polynomial.derivative (eqQuarticX α β lam gam)).eval x = 0 := by
  intro lam gam
  have hsum : lam + gam = x ^ 2 + 2 * α * snY α β x := by
    dsimp [lam, gam]; rw [snLambda_add_snGamma, snY_apply]; ring
  have hdiff : lam - gam = (snY α β x) ^ 2 + 2 * β * x := by
    dsimp [lam, gam]; rw [snLambda_sub_snGamma, snY_apply]; field_simp [hx]; ring
  have heq : IsEquilibrium α β lam gam (x, snY α β x) := by
    rw [isEquilibrium_iff]; dsimp
    exact ⟨by linarith, by linarith⟩
  have hdet : (jacobian α β x (snY α β x)).det = 0 := by
    rw [jacobian_det, snY_apply, mul_div_cancel₀ _ hx, sub_self, mul_zero]
  refine ⟨heq, hdet, ?_, ?_⟩
  · rw [eqQuarticX_eval, hsum, hdiff]; ring
  · rw [derivative_eqQuarticX_eval heq, hdet, mul_zero]

/-- Exact saddle-node equilibrium characterization: when `α * β ≠ 0`, `p` is an equilibrium of
`vectorField α β lam gam` with `(jacobian α β p.1 p.2).det = 0` iff `p.1 ≠ 0`,
`lam = snLambda α β p.1`, `gam = snGamma α β p.1`, and `p.2 = snY α β p.1`. -/
theorem isEquilibrium_and_det_zero_iff_snParam {α β : ℝ} (hab : α * β ≠ 0)
    (lam gam : ℝ) (p : ℝ × ℝ) :
    IsEquilibrium α β lam gam p ∧ (jacobian α β p.1 p.2).det = 0 ↔
      p.1 ≠ 0 ∧ lam = snLambda α β p.1 ∧ gam = snGamma α β p.1 ∧ p.2 = snY α β p.1 := by
  constructor
  · rintro ⟨heq, hdet⟩
    rw [jacobian_det] at hdet
    have hxy : p.1 * p.2 = α * β := by linarith
    have hx : p.1 ≠ 0 := fun h0 ↦ hab (by rw [h0, zero_mul] at hxy; exact hxy.symm)
    have hy : p.2 = snY α β p.1 := by
      rw [snY_apply, eq_div_iff hx]; linarith
    rw [isEquilibrium_iff] at heq
    have h1 := heq.1; rw [hy, snY_apply] at h1
    have h2 := heq.2; rw [hy, snY_apply] at h2
    have hlam_eq : lam = (p.1 ^ 2 + 2 * α * (α * β / p.1) +
        ((α * β / p.1) ^ 2 + 2 * β * p.1)) / 2 := by linarith
    have hgam_eq : gam = (p.1 ^ 2 + 2 * α * (α * β / p.1) -
        ((α * β / p.1) ^ 2 + 2 * β * p.1)) / 2 := by linarith
    refine ⟨hx, ?_, ?_, hy⟩
    · rw [hlam_eq, snLambda_apply]; field_simp [hx]; ring
    · rw [hgam_eq, snGamma_apply]; field_simp [hx]; ring
  · rintro ⟨hx, rfl, rfl, hy⟩
    have hp : p = (p.1, snY α β p.1) := Prod.ext rfl hy
    rw [hp]
    have h := snParam_isEquilibrium_and_det_zero α β hx
    exact ⟨h.1, h.2.1⟩

/-- Global injectivity of `x ↦ (snLambda α β x, snGamma α β x)` on `{x | x ≠ 0}` when `α * β ≠ 0`.
-/
theorem snParam_injective_of_mul_ne_zero {α β x₁ x₂ : ℝ} (hab : α * β ≠ 0)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hlam : snLambda α β x₁ = snLambda α β x₂)
    (hgam : snGamma α β x₁ = snGamma α β x₂) : x₁ = x₂ := by
  by_contra hne
  have hβ : β ≠ 0 := right_ne_zero_of_mul hab
  have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsum : x₁ ^ 2 + 2 * (α ^ 2 * β / x₁) = x₂ ^ 2 + 2 * (α ^ 2 * β / x₂) := by
    rw [← snLambda_add_snGamma, ← snLambda_add_snGamma, hlam, hgam]
  have hdiff :
      2 * β * x₁ + 2 * (α ^ 2 * β ^ 2 / (2 * x₁ ^ 2)) =
        2 * β * x₂ + 2 * (α ^ 2 * β ^ 2 / (2 * x₂ ^ 2)) := by
    rw [← snLambda_sub_snGamma, ← snLambda_sub_snGamma, hlam, hgam]
  have hfacA : (x₁ - x₂) * (x₁ * x₂ * (x₁ + x₂) - 2 * α ^ 2 * β) = 0 := by
    field_simp [hx₁, hx₂] at hsum
    linear_combination hsum
  have hfacB : (x₁ - x₂) * (2 * x₁ ^ 2 * x₂ ^ 2 - α ^ 2 * β * (x₁ + x₂)) = 0 := by
    field_simp [hx₁, hx₂, hβ] at hdiff
    linear_combination hdiff
  have hA : x₁ * x₂ * (x₁ + x₂) - 2 * α ^ 2 * β = 0 :=
    (mul_eq_zero.mp hfacA).resolve_left hsub_ne
  have hB : 2 * x₁ ^ 2 * x₂ ^ 2 - α ^ 2 * β * (x₁ + x₂) = 0 :=
    (mul_eq_zero.mp hfacB).resolve_left hsub_ne
  have hcomb : x₁ * x₂ * (x₁ - x₂) ^ 2 = 0 := by
    linear_combination (x₁ + x₂) * hA - 2 * hB
  exact mul_ne_zero (mul_ne_zero hx₁ hx₂) (pow_ne_zero 2 hsub_ne) hcomb

/-- Disjointness of the `x > 0` and `x < 0` saddle-node curves in both `(lam, gam)`-space and
shifted `(mu, gam)`-space (`Section 2.4`, line 281). -/
theorem disjoint_snParam_pos_neg {α β : ℝ} (hab : α * β ≠ 0) :
    Disjoint ((fun x : ℝ ↦ (snLambda α β x, snGamma α β x)) '' Ioi 0)
      ((fun x : ℝ ↦ (snLambda α β x, snGamma α β x)) '' Iio 0) ∧
    (α + β ≠ 0 →
      Disjoint ((fun x : ℝ ↦ (snMu α β x, snGamma α β x)) '' Ioi 0)
        ((fun x : ℝ ↦ (snMu α β x, snGamma α β x)) '' Iio 0)) := by
  refine ⟨Set.disjoint_left.mpr ?_, fun _ ↦ Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    rw [Prod.mk.injEq] at heq
    linarith [snParam_injective_of_mul_ne_zero hab hx₁.ne' hx₂.ne heq.1.symm heq.2.symm,
      mem_Ioi.mp hx₁, mem_Iio.mp hx₂]
  · rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    rw [Prod.mk.injEq] at heq
    have hmu := heq.1; have hgam := heq.2
    rw [snMu_apply, snMu_apply, muParam_def, muParam_def, hgam] at hmu
    have hlam : snLambda α β x₂ = snLambda α β x₁ := by linarith
    have hx_eq := snParam_injective_of_mul_ne_zero hab hx₂.ne hx₁.ne' hlam hgam
    linarith [mem_Ioi.mp hx₁, mem_Iio.mp hx₂]

end SaddleNodeParametrization

/-! ### 4. Saddle-Node Derivatives, Takens–Bogdanov Tangency, and Cusp Locus -/

section TangencyAndCusp

/-- Derivative of `snLambda α β` at `x ≠ 0`: `(x + β) * (x ^ 3 - α ^ 2 * β) / x ^ 3`. -/
theorem hasDerivAt_snLambda (α β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (snLambda α β) ((x + β) * (x ^ 3 - α ^ 2 * β) / x ^ 3) x := by
  rw [snLambda_def]
  have hx2 : 2 * x ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (2 * x / 2) x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ β * t) (β * 1) x := (hasDerivAt_id' x).const_mul β
  have h3 : HasDerivAt (fun t : ℝ ↦ α ^ 2 * β / t) (α ^ 2 * β * (-(x ^ 2)⁻¹)) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx).const_mul (α ^ 2 * β)
  have h4d : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul 2
  have h4 : HasDerivAt (fun t : ℝ ↦ α ^ 2 * β ^ 2 / (2 * t ^ 2))
      (α ^ 2 * β ^ 2 * (-(2 * (2 * x)) / (2 * x ^ 2) ^ 2)) x := by
    simpa [div_eq_mul_inv] using (h4d.inv hx2).const_mul (α ^ 2 * β ^ 2)
  refine (((h1.add h2).add h3).add h4).congr_deriv ?_
  field_simp [hx]; ring

/-- Pointwise `deriv` formula for `snLambda α β` at `x ≠ 0`. -/
theorem deriv_snLambda (α β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (snLambda α β) x = (x + β) * (x ^ 3 - α ^ 2 * β) / x ^ 3 :=
  (hasDerivAt_snLambda α β hx).deriv

/-- Derivative of `snGamma α β` at `x ≠ 0`: `(x - β) * (x ^ 3 - α ^ 2 * β) / x ^ 3`. -/
theorem hasDerivAt_snGamma (α β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (snGamma α β) ((x - β) * (x ^ 3 - α ^ 2 * β) / x ^ 3) x := by
  rw [snGamma_def]
  have hx2 : 2 * x ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (2 * x / 2) x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  have h2 : HasDerivAt (fun t : ℝ ↦ β * t) (β * 1) x := (hasDerivAt_id' x).const_mul β
  have h3 : HasDerivAt (fun t : ℝ ↦ α ^ 2 * β / t) (α ^ 2 * β * (-(x ^ 2)⁻¹)) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx).const_mul (α ^ 2 * β)
  have h4d : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul 2
  have h4 : HasDerivAt (fun t : ℝ ↦ α ^ 2 * β ^ 2 / (2 * t ^ 2))
      (α ^ 2 * β ^ 2 * (-(2 * (2 * x)) / (2 * x ^ 2) ^ 2)) x := by
    simpa [div_eq_mul_inv] using (h4d.inv hx2).const_mul (α ^ 2 * β ^ 2)
  refine (((h1.sub h2).add h3).sub h4).congr_deriv ?_
  field_simp [hx]; ring

/-- Pointwise `deriv` formula for `snGamma α β` at `x ≠ 0`. -/
theorem deriv_snGamma (α β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (snGamma α β) x = (x - β) * (x ^ 3 - α ^ 2 * β) / x ^ 3 :=
  (hasDerivAt_snGamma α β hx).deriv

private lemma hasDerivAt_lambdaTr0 (α β gam : ℝ) :
    HasDerivAt (fun g : ℝ ↦ lambdaTr0 g α β) ((2 * gam + α ^ 2 - β ^ 2) / (α + β) ^ 2) gam := by
  have hnum : HasDerivAt (fun g : ℝ ↦ g * (g + α ^ 2 - β ^ 2)) (2 * gam + α ^ 2 - β ^ 2) gam := by
    have hlin : HasDerivAt (fun g : ℝ ↦ g + α ^ 2 - β ^ 2) 1 gam :=
      ((hasDerivAt_id' gam).add_const (α ^ 2)).sub_const (β ^ 2)
    exact ((hasDerivAt_id' gam).mul hlin).congr_deriv (by ring)
  simpa only [lambdaTr0_def] using hnum.div_const ((α + β) ^ 2)

/-- Tangency of the saddle-node curve to the Hopf line `μ = 0` at both Takens–Bogdanov points
(`Section 4`, lines 393 & 487): for `IsMixed α β`, `α + β ≠ 0`, and `x_TB = ∓√(-α * β)`, the
saddle-node curve `(snMu α β, snGamma α β)` passes through `(0, gammaTB±)` with tangent vector
`(0, 2 * x_TB + α - β)` and `2 * x_TB + α - β ≠ 0`. -/
theorem snCurve_tangent_to_hopf_at_TB {α β : ℝ} (hmix : IsMixed α β) (hab : α + β ≠ 0)
    {x_TB : ℝ} (hx_TB : x_TB = -Real.sqrt (-α * β) ∨ x_TB = Real.sqrt (-α * β)) :
    (x_TB = -Real.sqrt (-α * β) → snGamma α β x_TB = gammaTBPos α β) ∧
    (x_TB = Real.sqrt (-α * β) → snGamma α β x_TB = gammaTBNeg α β) ∧
    snMu α β x_TB = 0 ∧
    HasDerivAt (snMu α β) 0 x_TB ∧
    deriv (snMu α β) x_TB = 0 ∧
    HasDerivAt (snGamma α β) (2 * x_TB + α - β) x_TB ∧
    deriv (snGamma α β) x_TB = 2 * x_TB + α - β ∧
    2 * x_TB + α - β ≠ 0 := by
  have hpos : 0 < -α * β := by linarith [isMixed_iff.mp hmix]
  have hs_pos : 0 < Real.sqrt (-α * β) := Real.sqrt_pos.mpr hpos
  have hs_sq : Real.sqrt (-α * β) ^ 2 = -α * β := Real.sq_sqrt hpos.le
  have hx_sq : x_TB ^ 2 + α * β = 0 := by
    rcases hx_TB with rfl | rfl
    · rw [neg_sq, hs_sq]; ring
    · rw [hs_sq]; ring
  have hx_ne : x_TB ≠ 0 := fun h0 ↦ by rw [h0] at hx_sq; linarith
  have hy_eq : snY α β x_TB = -x_TB := by
    rw [snY_apply, div_eq_iff hx_ne]; linear_combination hx_sq
  have hsn := snParam_isEquilibrium_and_det_zero α β hx_ne
  have htr0 : (jacobian α β x_TB (snY α β x_TB)).trace = 0 := by
    rw [jacobian_trace, hy_eq]; ring
  obtain ⟨hp_eq, hlam_eq⟩ := (isEquilibrium_and_trace_zero_iff hab (snLambda α β x_TB)
    (snGamma α β x_TB) (x_TB, snY α β x_TB)).mp ⟨hsn.1, htr0⟩
  have hgam_eq : snGamma α β x_TB = -x_TB * (α + β) := by
    have h1 := congrArg Prod.fst hp_eq
    dsimp at h1; field_simp [hab] at h1; linarith
  have hmu0 : snMu α β x_TB = 0 := by
    rw [snMu_apply, muParam_def, hlam_eq, sub_self]
  have hd_lam : HasDerivAt (snLambda α β) (α + β) x_TB := by
    refine (hasDerivAt_snLambda α β hx_ne).congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 3 hx_ne)]
    linear_combination (x_TB ^ 2 - α * x_TB - α * β) * hx_sq
  have hd_gam : HasDerivAt (snGamma α β) (2 * x_TB + α - β) x_TB := by
    refine (hasDerivAt_snGamma α β hx_ne).congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 3 hx_ne)]
    linear_combination -(x_TB ^ 2 + α * x_TB - α * β) * hx_sq
  have hd_tr0 : HasDerivAt (fun x : ℝ ↦ lambdaTr0 (snGamma α β x) α β) (α + β) x_TB := by
    refine ((hasDerivAt_lambdaTr0 α β (snGamma α β x_TB)).comp x_TB hd_gam).congr_deriv ?_
    rw [hgam_eq, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hab)]
    linear_combination -4 * (α + β) * hx_sq
  have hd_mu : HasDerivAt (snMu α β) 0 x_TB := by
    have hfun : snMu α β = fun x : ℝ ↦ snLambda α β x - lambdaTr0 (snGamma α β x) α β := by
      funext x; rw [snMu_apply, muParam_def]
    rw [hfun]
    exact (hd_lam.sub hd_tr0).congr_deriv (sub_self _)
  have htan_ne : 2 * x_TB + α - β ≠ 0 := fun h0 ↦ by
    have hprod : (2 * x_TB + α - β) * (-2 * x_TB + α - β) = (α + β) ^ 2 := by
      linear_combination -4 * hx_sq
    rw [h0, zero_mul] at hprod
    exact pow_ne_zero 2 hab hprod.symm
  refine ⟨fun h ↦ by rw [hgam_eq, h, neg_neg, gammaTBPos_apply],
    fun h ↦ by rw [hgam_eq, h, gammaTBNeg_apply],
    hmu0, hd_mu, hd_mu.deriv, hd_gam, hd_gam.deriv, htan_ne⟩

/-- Real cube-root `x`-coordinate `(sgn β) * |α| ^ (2 / 3) * |β| ^ (1 / 3)` of the cusp point. -/
noncomputable def cuspX (α β : ℝ) : ℝ :=
  (if 0 ≤ β then 1 else -1) * |α| ^ (2 / 3 : ℝ) * |β| ^ (1 / 3 : ℝ)

/-- Function-level defining equality for `cuspX`. -/
theorem cuspX_def (α : ℝ) :
    cuspX α = fun β : ℝ ↦ (if 0 ≤ β then 1 else -1) * |α| ^ (2 / 3 : ℝ) * |β| ^ (1 / 3 : ℝ) := by
  rfl

/-- Pointwise evaluation of `cuspX`. -/
@[simp, grind =] theorem cuspX_apply (α β : ℝ) :
    cuspX α β = (if 0 ≤ β then 1 else -1) * |α| ^ (2 / 3 : ℝ) * |β| ^ (1 / 3 : ℝ) := by rfl

/-- Real cube-root cusp parameter `λ_C = (3 / 2) * |α| ^ (2 / 3) * |β| ^ (2 / 3) *
(|α| ^ (2 / 3) + |β| ^ (2 / 3))` (Eq. (13)). -/
noncomputable def cuspLambda (α β : ℝ) : ℝ :=
  (3 / 2 : ℝ) * |α| ^ (2 / 3 : ℝ) * |β| ^ (2 / 3 : ℝ) *
    (|α| ^ (2 / 3 : ℝ) + |β| ^ (2 / 3 : ℝ))

/-- Function-level defining equality for `cuspLambda`. -/
theorem cuspLambda_def (α : ℝ) :
    cuspLambda α = fun β : ℝ ↦
      (3 / 2 : ℝ) * |α| ^ (2 / 3 : ℝ) * |β| ^ (2 / 3 : ℝ) *
        (|α| ^ (2 / 3 : ℝ) + |β| ^ (2 / 3 : ℝ)) := by rfl

/-- Pointwise evaluation of `cuspLambda`. -/
@[simp, grind =] theorem cuspLambda_apply (α β : ℝ) :
    cuspLambda α β =
      (3 / 2 : ℝ) * |α| ^ (2 / 3 : ℝ) * |β| ^ (2 / 3 : ℝ) *
        (|α| ^ (2 / 3 : ℝ) + |β| ^ (2 / 3 : ℝ)) := by rfl

/-- Real cube-root cusp parameter `γ_C = (3 / 2) * |α| ^ (2 / 3) * |β| ^ (2 / 3) *
(|α| ^ (2 / 3) - |β| ^ (2 / 3))` (Eq. (13)). -/
noncomputable def cuspGamma (α β : ℝ) : ℝ :=
  (3 / 2 : ℝ) * |α| ^ (2 / 3 : ℝ) * |β| ^ (2 / 3 : ℝ) *
    (|α| ^ (2 / 3 : ℝ) - |β| ^ (2 / 3 : ℝ))

/-- Function-level defining equality for `cuspGamma`. -/
theorem cuspGamma_def (α : ℝ) :
    cuspGamma α = fun β : ℝ ↦
      (3 / 2 : ℝ) * |α| ^ (2 / 3 : ℝ) * |β| ^ (2 / 3 : ℝ) *
        (|α| ^ (2 / 3 : ℝ) - |β| ^ (2 / 3 : ℝ)) := by rfl

/-- Pointwise evaluation of `cuspGamma`. -/
@[simp, grind =] theorem cuspGamma_apply (α β : ℝ) :
    cuspGamma α β =
      (3 / 2 : ℝ) * |α| ^ (2 / 3 : ℝ) * |β| ^ (2 / 3 : ℝ) *
        (|α| ^ (2 / 3 : ℝ) - |β| ^ (2 / 3 : ℝ)) := by rfl

/-- On `0 ≤ α` and `0 ≤ β`, `cuspLambda α β` coincides verbatim with Eq. (13). -/
theorem cuspLambda_of_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    cuspLambda α β =
      (3 / 2 : ℝ) * α ^ (2 / 3 : ℝ) * β ^ (2 / 3 : ℝ) *
        (α ^ (2 / 3 : ℝ) + β ^ (2 / 3 : ℝ)) := by
  rw [cuspLambda_apply, abs_of_nonneg hα, abs_of_nonneg hβ]

/-- On `0 ≤ α` and `0 ≤ β`, `cuspGamma α β` coincides verbatim with Eq. (13). -/
theorem cuspGamma_of_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    cuspGamma α β =
      (3 / 2 : ℝ) * α ^ (2 / 3 : ℝ) * β ^ (2 / 3 : ℝ) *
        (α ^ (2 / 3 : ℝ) - β ^ (2 / 3 : ℝ)) := by
  rw [cuspGamma_apply, abs_of_nonneg hα, abs_of_nonneg hβ]

private lemma abs_rpow_two_thirds_eq_sq (r : ℝ) :
    |r| ^ (2 / 3 : ℝ) = (|r| ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast (|r| ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg r)]
  norm_num

private lemma abs_rpow_one_third_cubed (r : ℝ) :
    (|r| ^ (1 / 3 : ℝ)) ^ 3 = |r| := by
  rw [← Real.rpow_natCast (|r| ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (abs_nonneg r)]
  norm_num

/-- `cuspX α β` is the unique real cube root of `α ^ 2 * β`. -/
theorem cuspX_pow_three (α β : ℝ) :
    (cuspX α β) ^ 3 = α ^ 2 * β ∧ ∀ x : ℝ, x ^ 3 = α ^ 2 * β ↔ x = cuspX α β := by
  have hcube : (cuspX α β) ^ 3 = α ^ 2 * β := by
    rw [cuspX_apply, abs_rpow_two_thirds_eq_sq α]
    let u := |α| ^ (1 / 3 : ℝ)
    let v := |β| ^ (1 / 3 : ℝ)
    let s : ℝ := if 0 ≤ β then 1 else -1
    change (s * u ^ 2 * v) ^ 3 = α ^ 2 * β
    have hu6 : u ^ 6 = α ^ 2 := by
      calc u ^ 6 = (u ^ 3) ^ 2 := by ring
        _ = |α| ^ 2 := by rw [abs_rpow_one_third_cubed]
        _ = α ^ 2 := sq_abs α
    have hv3 : v ^ 3 = |β| := abs_rpow_one_third_cubed β
    have hs3 : s ^ 3 * |β| = β := by
      dsimp [s]; split_ifs with hβ
      · simp [abs_of_nonneg hβ]
      · push Not at hβ; rw [abs_of_neg hβ]; ring
    calc (s * u ^ 2 * v) ^ 3 = u ^ 6 * (s ^ 3 * v ^ 3) := by ring
      _ = α ^ 2 * β := by rw [hu6, hv3, hs3]
  refine ⟨hcube, fun x ↦ ?_⟩
  rw [← hcube]
  exact ⟨fun h ↦ (by decide : Odd 3).strictMono_pow.injective h, fun h ↦ h ▸ rfl⟩

/-- When `α * β ≠ 0`, `cuspX α β ≠ 0` and `(snLambda α β (cuspX α β), snGamma α β (cuspX α β)) =
(cuspLambda α β, cuspGamma α β)`. -/
theorem snParam_cuspX {α β : ℝ} (hab : α * β ≠ 0) :
    cuspX α β ≠ 0 ∧
      snLambda α β (cuspX α β) = cuspLambda α β ∧
      snGamma α β (cuspX α β) = cuspGamma α β := by
  have hα : α ≠ 0 := left_ne_zero_of_mul hab
  have hβ : β ≠ 0 := right_ne_zero_of_mul hab
  have hc3 : (cuspX α β) ^ 3 = α ^ 2 * β := (cuspX_pow_three α β).1
  have hcx_ne : cuspX α β ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by norm_num)] at hc3
    exact mul_ne_zero (pow_ne_zero 2 hα) hβ hc3.symm
  let u := |α| ^ (1 / 3 : ℝ)
  let v := |β| ^ (1 / 3 : ℝ)
  let s : ℝ := if 0 ≤ β then 1 else -1
  have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hv3 : v ^ 3 = |β| := abs_rpow_one_third_cubed β
  have hβ_eq : β = s * v ^ 3 := by
    rw [hv3]; dsimp [s]; split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; rw [abs_of_neg h]; ring
  have hcx_eq : cuspX α β = s * u ^ 2 * v := by
    rw [cuspX_apply, abs_rpow_two_thirds_eq_sq α]
  have hsum0 : snLambda α β (cuspX α β) + snGamma α β (cuspX α β) = 3 * (cuspX α β) ^ 2 := by
    rw [snLambda_add_snGamma, ← hc3]; field_simp [hcx_ne]; ring
  have hdiff0 : snLambda α β (cuspX α β) - snGamma α β (cuspX α β) = 3 * β * cuspX α β := by
    rw [snLambda_sub_snGamma]
    have : α ^ 2 * β ^ 2 = (cuspX α β) ^ 3 * β := by rw [hc3]; ring
    rw [this]; field_simp [hcx_ne]; ring
  have hsum : snLambda α β (cuspX α β) + snGamma α β (cuspX α β) = 3 * u ^ 4 * v ^ 2 := by
    rw [hsum0, hcx_eq]; linear_combination 3 * u ^ 4 * v ^ 2 * hs2
  have hdiff : snLambda α β (cuspX α β) - snGamma α β (cuspX α β) = 3 * u ^ 2 * v ^ 4 := by
    rw [hdiff0, hcx_eq, hβ_eq]; linear_combination 3 * u ^ 2 * v ^ 4 * hs2
  have hlam_c : cuspLambda α β = (3 / 2 : ℝ) * u ^ 2 * v ^ 2 * (u ^ 2 + v ^ 2) := by
    rw [cuspLambda_apply, abs_rpow_two_thirds_eq_sq α, abs_rpow_two_thirds_eq_sq β]
  have hgam_c : cuspGamma α β = (3 / 2 : ℝ) * u ^ 2 * v ^ 2 * (u ^ 2 - v ^ 2) := by
    rw [cuspGamma_apply, abs_rpow_two_thirds_eq_sq α, abs_rpow_two_thirds_eq_sq β]
  exact ⟨hcx_ne, by rw [hlam_c]; linarith, by rw [hgam_c]; linarith⟩

/-- Singular-point characterization along the saddle-node curve: for `α * β ≠ 0` and `x ≠ 0`,
`deriv (snLambda α β) x = 0 ∧ deriv (snGamma α β) x = 0` holds iff `x = cuspX α β`. -/
theorem deriv_snParam_eq_zero_iff_cuspX {α β x : ℝ} (hab : α * β ≠ 0) (hx : x ≠ 0) :
    deriv (snLambda α β) x = 0 ∧ deriv (snGamma α β) x = 0 ↔ x = cuspX α β := by
  rw [deriv_snLambda α β hx, deriv_snGamma α β hx, div_eq_zero_iff, div_eq_zero_iff]
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hβ : β ≠ 0 := right_ne_zero_of_mul hab
  rw [or_iff_left hx3, or_iff_left hx3, ← (cuspX_pow_three α β).2 x]
  constructor
  · rintro ⟨h1, h2⟩
    have hsub : 2 * β * (x ^ 3 - α ^ 2 * β) = 0 := by linear_combination h1 - h2
    have h0 := (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero hβ)
    linarith
  · intro hc; rw [hc, sub_self, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩

/-- Non-degenerate triple-root characterization of the cusp locus (Eq. (13)): for
`α * β ≠ 0` and `P := eqQuarticX α β lam gam`, `P` has a triple root iff
`(lam, gam) = (cuspLambda α β, cuspGamma α β)`, in which case `cuspX α β` is the unique triple
root and has nonzero third derivative `24 * cuspX α β ≠ 0`. -/
theorem eqQuarticX_triple_root_iff_cusp {α β : ℝ} (hab : α * β ≠ 0) (lam gam : ℝ) :
    let P := eqQuarticX α β lam gam
    ((∃ x : ℝ, P.eval x = 0 ∧ (Polynomial.derivative P).eval x = 0 ∧
        (Polynomial.derivative (Polynomial.derivative P)).eval x = 0) ↔
      lam = cuspLambda α β ∧ gam = cuspGamma α β) ∧
    (lam = cuspLambda α β → gam = cuspGamma α β →
      (∀ x : ℝ, (P.eval x = 0 ∧ (Polynomial.derivative P).eval x = 0 ∧
          (Polynomial.derivative (Polynomial.derivative P)).eval x = 0) ↔ x = cuspX α β) ∧
        (Polynomial.derivative (Polynomial.derivative
          (Polynomial.derivative P))).eval (cuspX α β) = 24 * cuspX α β ∧
        24 * cuspX α β ≠ 0) := by
  intro P
  have hα : α ≠ 0 := left_ne_zero_of_mul hab
  obtain ⟨hcx_ne, hlam_c, hgam_c⟩ := snParam_cuspX hab
  have hc3 : (cuspX α β) ^ 3 = α ^ 2 * β := (cuspX_pow_three α β).1
  have hstep : ∀ x : ℝ,
      P.eval x = 0 ∧ (Polynomial.derivative P).eval x = 0 ∧
        (Polynomial.derivative (Polynomial.derivative P)).eval x = 0 →
        x = cuspX α β ∧ lam = cuspLambda α β ∧ gam = cuspGamma α β := by
    rintro x ⟨h0, h1, h2⟩
    dsimp [P] at h0 h1 h2
    rw [eqQuarticX_eval] at h0
    rw [(eval_derivative_eqQuarticX α β lam gam x).1] at h1
    rw [(eval_derivative_eqQuarticX α β lam gam x).2.1] at h2
    have hsum : lam + gam = 3 * x ^ 2 := by linarith
    have hx3 : x ^ 3 = α ^ 2 * β := by rw [hsum] at h1; linarith
    have hx_eq : x = cuspX α β := ((cuspX_pow_three α β).2 x).mp hx3
    have hx4 : x ^ 4 = α ^ 2 * β * x := by rw [show x ^ 4 = x ^ 3 * x by ring, hx3]
    have h4a : 4 * α ^ 2 * (3 * β * x - (lam - gam)) = 0 := by
      rw [hsum] at h0
      linear_combination h0 - 4 * hx4
    have hdiff : lam - gam = 3 * β * x := by
      have h := (mul_eq_zero.mp h4a).resolve_left (by positivity)
      linarith
    have hx_ne : x ≠ 0 := hx_eq ▸ hcx_ne
    have hsn_sum : snLambda α β x + snGamma α β x = 3 * x ^ 2 := by
      rw [snLambda_add_snGamma, ← hx3]; field_simp [hx_ne]; ring
    have hsn_diff : snLambda α β x - snGamma α β x = 3 * β * x := by
      rw [snLambda_sub_snGamma]; have : α ^ 2 * β ^ 2 = x ^ 3 * β := by rw [hx3]; ring
      rw [this]; field_simp [hx_ne]; ring
    exact ⟨hx_eq, by rw [← hlam_c, ← hx_eq]; linarith, by rw [← hgam_c, ← hx_eq]; linarith⟩
  have hconv : lam = cuspLambda α β → gam = cuspGamma α β →
      P.eval (cuspX α β) = 0 ∧ (Polynomial.derivative P).eval (cuspX α β) = 0 ∧
        (Polynomial.derivative (Polynomial.derivative P)).eval (cuspX α β) = 0 := by
    intro rfl rfl
    dsimp [P]
    have hsum : cuspLambda α β + cuspGamma α β = 3 * (cuspX α β) ^ 2 := by
      rw [← hlam_c, ← hgam_c, snLambda_add_snGamma, ← hc3]; field_simp [hcx_ne]; ring
    have hdiff : cuspLambda α β - cuspGamma α β = 3 * β * cuspX α β := by
      rw [← hlam_c, ← hgam_c, snLambda_sub_snGamma]
      have : α ^ 2 * β ^ 2 = (cuspX α β) ^ 3 * β := by rw [hc3]; ring
      rw [this]; field_simp [hcx_ne]; ring
    rw [eqQuarticX_eval, (eval_derivative_eqQuarticX ..).1, (eval_derivative_eqQuarticX ..).2.1,
      hsum, hdiff]
    exact ⟨by linear_combination 4 * cuspX α β * hc3, by linear_combination -8 * hc3, by ring⟩
  refine ⟨⟨fun ⟨x, hx⟩ ↦ ⟨(hstep x hx).2.1, (hstep x hx).2.2⟩,
    fun ⟨hl, hg⟩ ↦ ⟨cuspX α β, hconv hl hg⟩⟩, fun hl hg ↦ ?_⟩
  refine ⟨fun x ↦ ⟨fun hx ↦ (hstep x hx).1, fun h ↦ h ▸ hconv hl hg⟩,
    (eval_derivative_eqQuarticX ..).2.2, mul_ne_zero (by norm_num) hcx_ne⟩

/-- Distinctness of the cusp point and both Takens–Bogdanov points: for `IsMixed α β` and
`α + β ≠ 0`, `cuspX α β ≠ ±√(-α * β)`, and `(cuspLambda α β, cuspGamma α β)` is distinct from
both `(lambdaTr0 (gammaTB± α β) α β, gammaTB± α β)` (and in `(mu, gam)`-space as well). -/
theorem cusp_ne_takensBogdanov {α β : ℝ} (hmix : IsMixed α β) (hab : α + β ≠ 0) :
    cuspX α β ≠ -Real.sqrt (-α * β) ∧
      cuspX α β ≠ Real.sqrt (-α * β) ∧
      (cuspLambda α β, cuspGamma α β) ≠ (lambdaTr0 (gammaTBPos α β) α β, gammaTBPos α β) ∧
      (cuspLambda α β, cuspGamma α β) ≠ (lambdaTr0 (gammaTBNeg α β) α β, gammaTBNeg α β) ∧
      (snMu α β (cuspX α β), cuspGamma α β) ≠ (0, gammaTBPos α β) ∧
      (snMu α β (cuspX α β), cuspGamma α β) ≠ (0, gammaTBNeg α β) := by
  have hab_neg : α * β < 0 := isMixed_iff.mp hmix
  have hα : α ≠ 0 := left_ne_zero_of_mul hab_neg.ne
  have hβ : β ≠ 0 := right_ne_zero_of_mul hab_neg.ne
  have hs_pos : 0 < Real.sqrt (-α * β) := Real.sqrt_pos.mpr (by linarith)
  have hsq_ne : (cuspX α β) ^ 2 ≠ -α * β := fun hsq ↦ by
    have hc3 := (cuspX_pow_three α β).1
    have h6 : α ^ 3 * β ^ 2 * (α + β) = 0 := by
      have h23 : ((cuspX α β) ^ 2) ^ 3 = (-α * β) ^ 3 := by rw [hsq]
      have h32 : ((cuspX α β) ^ 3) ^ 2 = (α ^ 2 * β) ^ 2 := by rw [hc3]
      linear_combination h23 - h32
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hα) (pow_ne_zero 2 hβ)) hab h6
  have hne_neg : cuspX α β ≠ -Real.sqrt (-α * β) := fun h ↦
    hsq_ne (by rw [h, neg_sq, Real.sq_sqrt (by linarith)])
  have hne_pos : cuspX α β ≠ Real.sqrt (-α * β) := fun h ↦
    hsq_ne (by rw [h, Real.sq_sqrt (by linarith)])
  obtain ⟨hcx_ne, hlam_c, hgam_c⟩ := snParam_cuspX hab_neg.ne
  have htb_pos := snCurve_tangent_to_hopf_at_TB hmix hab (Or.inl rfl)
  have htb_neg := snCurve_tangent_to_hopf_at_TB hmix hab (Or.inr rfl)
  have hgp := htb_pos.1 rfl
  have hgn := htb_neg.2.1 rfl
  have hlp : snLambda α β (-Real.sqrt (-α * β)) = lambdaTr0 (gammaTBPos α β) α β := by
    have hm := htb_pos.2.2.1; rw [snMu_apply, muParam_def, hgp] at hm; linarith
  have hln : snLambda α β (Real.sqrt (-α * β)) = lambdaTr0 (gammaTBNeg α β) α β := by
    have hm := htb_neg.2.2.1; rw [snMu_apply, muParam_def, hgn] at hm; linarith
  have hpair_pos : (cuspLambda α β, cuspGamma α β) ≠
      (lambdaTr0 (gammaTBPos α β) α β, gammaTBPos α β) := fun h ↦ by
    rw [Prod.mk.injEq, ← hlam_c, ← hgam_c, ← hlp, ← hgp] at h
    exact hne_neg (snParam_injective_of_mul_ne_zero hab_neg.ne hcx_ne (neg_ne_zero.mpr hs_pos.ne')
      h.1 h.2)
  have hpair_neg : (cuspLambda α β, cuspGamma α β) ≠
      (lambdaTr0 (gammaTBNeg α β) α β, gammaTBNeg α β) := fun h ↦ by
    rw [Prod.mk.injEq, ← hlam_c, ← hgam_c, ← hln, ← hgn] at h
    exact hne_pos (snParam_injective_of_mul_ne_zero hab_neg.ne hcx_ne hs_pos.ne' h.1 h.2)
  refine ⟨hne_neg, hne_pos, hpair_pos, hpair_neg, fun h ↦ hpair_pos ?_, fun h ↦ hpair_neg ?_⟩
  · rw [Prod.mk.injEq, snMu_apply, muParam_def, hlam_c, hgam_c] at h
    exact Prod.ext (by rw [h.2] at h; linarith [h.1]) h.2
  · rw [Prod.mk.injEq, snMu_apply, muParam_def, hlam_c, hgam_c] at h
    exact Prod.ext (by rw [h.2] at h; linarith [h.1]) h.2

/-- Concrete Figure 1 mutualistic cusp witness at `(α, β) = (31 / 10, 13 / 10)`: the cusp lies on
the `x > 0` saddle-node branch with `0 < cuspLambda` and `0 < cuspGamma`, carries a genuine
non-degenerate triple root of `eqQuarticX`, and coexists with zero Hopf or Takens–Bogdanov points.
-/
theorem mutualistic_cusp_witness :
    let α : ℝ := 31 / 10
    let β : ℝ := 13 / 10
    let x_C := cuspX α β
    let lam_C := cuspLambda α β
    let gam_C := cuspGamma α β
    let P := eqQuarticX α β lam_C gam_C
    IsExcitatory α β ∧ IsMutualistic α β ∧
      0 < x_C ∧ 0 < lam_C ∧ 0 < gam_C ∧
      IsEquilibrium α β lam_C gam_C (x_C, snY α β x_C) ∧
      (jacobian α β x_C (snY α β x_C)).det = 0 ∧
      P.eval x_C = 0 ∧ (Polynomial.derivative P).eval x_C = 0 ∧
      (Polynomial.derivative (Polynomial.derivative P)).eval x_C = 0 ∧
      (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))).eval x_C ≠ 0 ∧
      ∀ (lam gam : ℝ) (p : ℝ × ℝ),
        ¬ (IsEquilibrium α β lam gam p ∧ (jacobian α β p.1 p.2).trace = 0 ∧
          0 ≤ (jacobian α β p.1 p.2).det) := by
  intro α β x_C lam_C gam_C P
  have hexc : IsExcitatory α β := by rw [isExcitatory_iff]; norm_num [α, β]
  have hmut : IsMutualistic α β := by rw [isMutualistic_iff]; norm_num [α, β]
  have hab : α * β ≠ 0 := (isMutualistic_iff.mp hmut).ne'
  have ha_pos : 0 < |α| ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num [α]) _
  have hb_pos : 0 < |β| ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num [β]) _
  have hb1_pos : 0 < |β| ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num [β]) _
  have hgt : |β| ^ (2 / 3 : ℝ) < |α| ^ (2 / 3 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num [β]) (by norm_num [α, β]) (by norm_num)
  have hβ_nn : (0 : ℝ) ≤ β := by norm_num [β]
  have hx_pos : 0 < x_C := by
    dsimp [x_C]; rw [cuspX_apply]; simp only [hβ_nn, ↓reduceIte]; positivity
  have hlam_pos : 0 < lam_C := by dsimp [lam_C]; rw [cuspLambda_apply]; positivity
  have hgam_pos : 0 < gam_C := by
    dsimp [gam_C]; rw [cuspGamma_apply]
    exact mul_pos (mul_pos (mul_pos (by norm_num) ha_pos) hb_pos) (sub_pos.mpr hgt)
  obtain ⟨_, hlam_eq, hgam_eq⟩ := snParam_cuspX hab
  have hsn := snParam_isEquilibrium_and_det_zero α β hx_pos.ne'
  rw [hlam_eq, hgam_eq] at hsn
  have htr := (eqQuarticX_triple_root_iff_cusp hab lam_C gam_C)
  obtain ⟨htriple, hd3, hd3_ne⟩ := htr.2 rfl rfl
  obtain ⟨h0, h1, h2⟩ := (htriple x_C).mpr rfl
  exact ⟨hexc, hmut, hx_pos, hlam_pos, hgam_pos, hsn.1, hsn.2.1, h0, h1, h2,
    by rw [hd3]; exact hd3_ne, (mutualistic_no_hopf_or_takensBogdanov hmut).2.1⟩

/-- Concrete Figure 2 mixed cusp and Takens–Bogdanov witness at `(α, β) = (31 / 10, -13 / 10)`:
`gammaTBNeg < 0 < gammaTBPos`, the cusp lies on the `x < 0` branch with `0 < cuspGamma`, both
Takens–Bogdanov points have rank-1 nilpotent Jacobians and horizontal `μ = 0` saddle-node
tangency, and `(cuspLambda, cuspGamma)` is distinct from both Takens–Bogdanov points. -/
theorem mixed_cusp_and_tb_witness :
    let α : ℝ := 31 / 10
    let β : ℝ := -13 / 10
    let x_C := cuspX α β
    let lam_C := cuspLambda α β
    let gam_C := cuspGamma α β
    let P := eqQuarticX α β lam_C gam_C
    let p_pos : ℝ × ℝ := (-Real.sqrt (-α * β), Real.sqrt (-α * β))
    let p_neg : ℝ × ℝ := (Real.sqrt (-α * β), -Real.sqrt (-α * β))
    IsMixed α β ∧ 0 < α + β ∧
      gammaTBNeg α β < 0 ∧ 0 < gammaTBPos α β ∧
      x_C < 0 ∧ 0 < lam_C ∧ 0 < gam_C ∧
      (vectorFieldMu α β 0 (gammaTBPos α β) p_pos = 0 ∧
        jacobian α β p_pos.1 p_pos.2 ≠ 0 ∧ jacobian α β p_pos.1 p_pos.2 ^ 2 = 0 ∧
        deriv (snMu α β) (-Real.sqrt (-α * β)) = 0 ∧
        deriv (snGamma α β) (-Real.sqrt (-α * β)) ≠ 0) ∧
      (vectorFieldMu α β 0 (gammaTBNeg α β) p_neg = 0 ∧
        jacobian α β p_neg.1 p_neg.2 ≠ 0 ∧ jacobian α β p_neg.1 p_neg.2 ^ 2 = 0 ∧
        deriv (snMu α β) (Real.sqrt (-α * β)) = 0 ∧
        deriv (snGamma α β) (Real.sqrt (-α * β)) ≠ 0) ∧
      (P.eval x_C = 0 ∧ (Polynomial.derivative P).eval x_C = 0 ∧
        (Polynomial.derivative (Polynomial.derivative P)).eval x_C = 0 ∧
        (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative P))).eval x_C ≠ 0) ∧
      (lam_C, gam_C) ≠ (lambdaTr0 (gammaTBPos α β) α β, gammaTBPos α β) ∧
      (lam_C, gam_C) ≠ (lambdaTr0 (gammaTBNeg α β) α β, gammaTBNeg α β) := by
  intro α β x_C lam_C gam_C P p_pos p_neg
  have hmix : IsMixed α β := by rw [isMixed_iff]; norm_num [α, β]
  have hab : α * β ≠ 0 := (isMixed_iff.mp hmix).ne
  have hadd : 0 < α + β := by norm_num [α, β]
  obtain ⟨htb_lt, htb_gt, _⟩ := gammaTB_ordering_of_add_pos hmix hadd
  have ha_pos : 0 < |α| ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num [α]) _
  have hb_pos : 0 < |β| ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num [β]) _
  have hb1_pos : 0 < |β| ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num [β]) _
  have hgt : |β| ^ (2 / 3 : ℝ) < |α| ^ (2 / 3 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num [β]) (by norm_num [α, β]) (by norm_num)
  have hβ_neg : ¬ (0 : ℝ) ≤ β := by norm_num [β]
  have hx_neg : x_C < 0 := by
    dsimp [x_C]; rw [cuspX_apply]; simp only [hβ_neg, ↓reduceIte]
    have hp : 0 < |α| ^ (2 / 3 : ℝ) * |β| ^ (1 / 3 : ℝ) := mul_pos ha_pos hb1_pos
    linarith
  have hlam_pos : 0 < lam_C := by dsimp [lam_C]; rw [cuspLambda_apply]; positivity
  have hgam_pos : 0 < gam_C := by
    dsimp [gam_C]; rw [cuspGamma_apply]
    exact mul_pos (mul_pos (mul_pos (by norm_num) ha_pos) hb_pos) (sub_pos.mpr hgt)
  have htb_p := (isTakensBogdanov_mu_iff hmix hadd.ne' 0 (gammaTBPos α β) p_pos).mpr
    ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have htb_n := (isTakensBogdanov_mu_iff hmix hadd.ne' 0 (gammaTBNeg α β) p_neg).mpr
    ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hj_p := takensBogdanov_nilpotent_jordan hmix (p := p_pos) (Or.inl rfl)
  have hj_n := takensBogdanov_nilpotent_jordan hmix (p := p_neg) (Or.inr rfl)
  have htan_p := snCurve_tangent_to_hopf_at_TB hmix hadd.ne' (Or.inl rfl)
  have htan_n := snCurve_tangent_to_hopf_at_TB hmix hadd.ne' (Or.inr rfl)
  obtain ⟨htriple, hd3, hd3_ne⟩ := (eqQuarticX_triple_root_iff_cusp hab lam_C gam_C).2 rfl rfl
  obtain ⟨h0, h1, h2⟩ := (htriple x_C).mpr rfl
  obtain ⟨_, _, hne_p, hne_n, _, _⟩ := cusp_ne_takensBogdanov hmix hadd.ne'
  exact ⟨hmix, hadd, htb_lt, htb_gt, hx_neg, hlam_pos, hgam_pos,
    ⟨htb_p.1, hj_p.1, hj_p.2.2.1, htan_p.2.2.2.2.1,
      htan_p.2.2.2.2.2.2.1 ▸ htan_p.2.2.2.2.2.2.2⟩,
    ⟨htb_n.1, hj_n.1, hj_n.2.2.1, htan_n.2.2.2.2.1,
      htan_n.2.2.2.2.2.2.1 ▸ htan_n.2.2.2.2.2.2.2⟩,
    ⟨h0, h1, h2, by rw [hd3]; exact hd3_ne⟩, hne_p, hne_n⟩

end TangencyAndCusp

end Papers.arxiv_2605_03557

end
