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
public import Papers.arxiv_2605_03557.DefiningBVP
public import Papers.arxiv_2605_03557.HopfAndBautin
public import Papers.arxiv_2605_03557.PhasePlaneDynamics
public import Papers.arxiv_2605_03557.SymmetryAndDegeneracy

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source Discrepancy Witnesses for `arXiv:2605.03557v1`

Concrete mathematical counterexamples and boundary witnesses for the eight source discrepancies
documented in `README.md#formalization-notes` for `arXiv:2605.03557v1`, proved under standard
Lean axioms:

1. **Trace-zero locus Eq. (5) along `α + β = 0` (Section 2, lines 158–162 &
   Section 2.3, lines 241–245)**: at `(α, β) = (1, -1)` (`IsMixed 1 (-1)`, `α + β = 0`), no
   trace-zero equilibrium exists for any `lam : ℝ` at `gam = 1`, whereas every `lam ≥ -1` admits a
   trace-zero equilibrium at `gam = 0`.
2. **Boundary `|α| = |β|` in canonical parameter wedges (Section 2.1, line 195)**:
   `paramSymmetryOrbit 1 1` preserves `q.1 = q.2` and `paramSymmetryOrbit 1 (-1)` preserves
   `|q.1| = |q.2|`, excluding strict inequalities unless `|α| ≠ |β|`.
3. **Missing `/ |α + β|` factor in Hopf frequency `ω` and `ℓ₁` (Section 2.3, Eq. (11),
   line 257)**: at `(α, β, gam) = (31/10, -13/10, 1)`, `ω_true = ω_paper / |α + β| ≠ ω_paper` and
   `4 * β * gam / ω_paper ^ 3` differs from `ODE.firstLyapunovKuznetsov`.
4. **Reversed Takens–Bogdanov interval when `α + β < 0` and Bautin point `γ = 0` (Section 2.3,
   line 272)**: at `(α, β) = (1, -2)` (`IsMixed 1 (-2)`, `α + β < 0`),
   `gammaTBPos 1 (-2) < gammaTBNeg 1 (-2)` so `(gammaTBNeg, gammaTBPos)` is empty despite a Hopf
   linearization at `(mu, gam) = (0, 0)`; at `(31/10, -13/10, 0)`, `ℓ₁ = 0` vanishes inside
   `(gammaTBNeg, gammaTBPos)`.
5. **Typographical slip `μ > 0` for `γ > 0` in supercritical Hopf prose (Section 4.2, line 442)**:
   for `α + β ≠ 0` and `0 < mu`, `vectorFieldMu α β mu gam` has no trace-zero or Hopf equilibrium.
6. **Reversed sign in `4 * ψ / π - 1` departure angle (Section 5, line 528)**: `4 * ψ / π - 1`
   maps `(-10, 10) ↦ +1` and `(10, -10) ↦ -1` and decreases along the top edge.
7. **Omitted overdot `\dot u_r(t)` in integral phase conditions Eq. (21) and
   Eq. (29) (Appendix A, lines 759 & 806)**: on the smooth unit-circle periodic
   loop `u_ref`, undotted self-evaluation equals `1 ≠ 0`, whereas `phaseConditionRef u_ref u_ref`
   vanishes with shift derivative `(2 * π) ^ 2 > 0`.
8. **Reversed Hopf existence inequality `x² > -αβ`, `γ² > -αβ(α + β)²` (Section 2.3,
   line 245)**: at `(α, β, gam) = (31/10, -13/10, 4)` inside the canonical mixed wedge, the
   trace-zero equilibrium `p₀ = traceZeroEq α β gam` satisfies both `p₀.1 ^ 2 > -α * β` and
   `gam ^ 2 > -α * β * (α + β) ^ 2`, yet `J.det < 0` (neutral saddle, not Hopf) and `p₀` is
   Lyapunov-unstable.

## Main declarations

- `Papers.arxiv_2605_03557.erratum_lambdaTr0_none_at_gam_one`,
  `Papers.arxiv_2605_03557.erratum_lambdaTr0_continuum_at_gam_zero`.
- `Papers.arxiv_2605_03557.erratum_mutualistic_strict_wedge_counterexample`,
  `Papers.arxiv_2605_03557.erratum_mixed_strict_wedge_counterexample`.
- `Papers.arxiv_2605_03557.erratum_hopf_frequency_and_l1_counterexample`.
- `Papers.arxiv_2605_03557.erratum_gammaTB_interval_empty_of_add_neg`.
- `Papers.arxiv_2605_03557.erratum_no_hopf_for_mu_pos`.
- `Papers.arxiv_2605_03557.erratum_departureAngle_paper_sign_reversed`.
- `Papers.arxiv_2605_03557.erratum_phaseConditionPrinted_periodic_self_nonzero`.
- `Papers.arxiv_2605_03557.erratum_hopf_inequality_reversed_counterexample`.

## Source correspondence

- Section 2 (Eq. (5), lines 158–162) & Section 2.3 (lines 241–272): Items 1, 3, 4,
  8.
- Section 2.1 (line 195): Item 2.
- Section 4.2 (line 442) & Section 5 (line 528):
  Items 5 and 6.
- Appendix A (lines 759–761, 780, 806): Item 7.

## Formalization Notes

See `README.md#formalization-notes` for full source quotes, mathematical explanations, and
repaired theorem references across `Papers/arxiv_2605_03557/`.
-/

public section

open Filter Matrix MeasureTheory Polynomial Set Topology
open scoped Interval

namespace Papers.arxiv_2605_03557

/-! ### 1. Trace-Zero Locus Eq. (5) Along `α + β = 0` -/

/-- **Item 1a (empty trace-zero locus at `(α, β, gam) = (1, -1, 1)`)**: in the mixed regime at
`(α, β) = (1, -1)` (`α + β = 0`) and `gam = 1`, `vectorField 1 (-1) lam 1` has no trace-zero
equilibrium for any `lam : ℝ`, so no single threshold `L : ℝ` can characterize trace-zero
existence via `lam = L`. -/
theorem erratum_lambdaTr0_none_at_gam_one :
    IsMixed 1 (-1) ∧ (1 : ℝ) + (-1) = 0 ∧
    (∀ lam : ℝ, ¬ ∃ p : ℝ × ℝ, IsEquilibrium 1 (-1) lam 1 p ∧
      (jacobian 1 (-1) p.1 p.2).trace = 0) ∧
    ¬ ∃ L : ℝ, ∀ lam : ℝ,
      (∃ p : ℝ × ℝ, IsEquilibrium 1 (-1) lam 1 p ∧
        (jacobian 1 (-1) p.1 p.2).trace = 0) ↔ lam = L := by
  have hnone : ∀ lam : ℝ, ¬ ∃ p : ℝ × ℝ, IsEquilibrium 1 (-1) lam 1 p ∧
      (jacobian 1 (-1) p.1 p.2).trace = 0 := by
    intro lam ⟨p, hp⟩
    rw [isEquilibrium_and_trace_zero_algebraic_iff] at hp
    linarith [hp.2.1]
  refine ⟨by rw [isMixed_iff]; norm_num, by norm_num, hnone, ?_⟩
  rintro ⟨L, hL⟩
  exact hnone L ((hL L).mpr rfl)

/-- **Item 1b (half-line continuum of trace-zero equilibria at `(α, β, gam) = (1, -1, 0)`)**: at
`(α, β) = (1, -1)` (`α + β = 0`) and `gam = 0`, trace-zero equilibria exist precisely for
`lam ∈ Ici (-1)` (witnessed by `(1 + √(lam + 1), -(1 + √(lam + 1)))`), so again no single value
`L : ℝ` satisfies `(∃ p, ...) ↔ lam = L`. -/
theorem erratum_lambdaTr0_continuum_at_gam_zero :
    IsMixed 1 (-1) ∧ (1 : ℝ) + (-1) = 0 ∧
    (∀ lam : ℝ, -1 ≤ lam →
      let x : ℝ := 1 + Real.sqrt (lam + 1)
      IsEquilibrium 1 (-1) lam 0 (x, -x) ∧ (jacobian 1 (-1) x (-x)).trace = 0) ∧
    {lam : ℝ | ∃ p : ℝ × ℝ, IsEquilibrium 1 (-1) lam 0 p ∧
      (jacobian 1 (-1) p.1 p.2).trace = 0} = Ici (-1) ∧
    ¬ ∃ L : ℝ, ∀ lam : ℝ,
      (∃ p : ℝ × ℝ, IsEquilibrium 1 (-1) lam 0 p ∧
        (jacobian 1 (-1) p.1 p.2).trace = 0) ↔ lam = L := by
  have hwit : ∀ lam : ℝ, -1 ≤ lam →
      let x : ℝ := 1 + Real.sqrt (lam + 1)
      IsEquilibrium 1 (-1) lam 0 (x, -x) ∧ (jacobian 1 (-1) x (-x)).trace = 0 := by
    intro lam hlam x
    rw [isEquilibrium_and_trace_zero_algebraic_iff]
    dsimp only [x]
    have hsq : Real.sqrt (lam + 1) ^ 2 = lam + 1 := Real.sq_sqrt (by linarith)
    exact ⟨rfl, by ring, by linear_combination hsq⟩
  have hset : {lam : ℝ | ∃ p : ℝ × ℝ, IsEquilibrium 1 (-1) lam 0 p ∧
      (jacobian 1 (-1) p.1 p.2).trace = 0} = Ici (-1) := by
    ext lam; simp only [mem_ofPred_eq, mem_Ici]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hlam ↦ ⟨_, hwit lam hlam⟩⟩
    rw [isEquilibrium_and_trace_zero_algebraic_iff] at hp
    nlinarith [sq_nonneg (p.1 - 1), hp.2.2]
  refine ⟨by rw [isMixed_iff]; norm_num, by norm_num, hwit, hset, ?_⟩
  rintro ⟨L, hL⟩
  have hm1 : -1 = L := (hL (-1)).mp ⟨_, hwit (-1) le_rfl⟩
  have h0 : 0 = L := (hL 0).mp ⟨_, hwit 0 (by norm_num)⟩
  linarith

/-! ### 2. Boundary `|α| = |β|` in Canonical Parameter Wedges -/

/-- **Item 2a (mutualistic diagonal `(1, 1)` under `paramSymmetryOrbit`)**: `(1, 1)` satisfies
`IsMutualistic 1 1`, yet every `q ∈ paramSymmetryOrbit 1 1` satisfies `q.1 = q.2` and hence fails
the strict inequality `0 < q.2 < q.1`. -/
theorem erratum_mutualistic_strict_wedge_counterexample :
    IsMutualistic 1 1 ∧
    (∀ q ∈ paramSymmetryOrbit 1 1, q.1 = q.2 ∧ ¬ (0 < q.2 ∧ q.2 < q.1)) ∧
    ¬ ∃ q ∈ paramSymmetryOrbit 1 1, 0 < q.2 ∧ q.2 < q.1 := by
  have hmut : IsMutualistic 1 1 := by rw [isMutualistic_iff]; norm_num
  refine ⟨hmut, fun q hq ↦ ?_,
    (exists_mem_paramSymmetryOrbit_mutualistic_lt_iff hmut).not.mpr (by norm_num)⟩
  obtain ⟨ρ, _, p, hp, rfl⟩ := mem_paramSymmetryOrbit_iff.mp hq
  have heq : (ρ • p).1 = (ρ • p).2 := by
    rcases mem_kleinOrbit_iff.mp hp with rfl | rfl | rfl | rfl <;> simp
  exact ⟨heq, fun ⟨_, hlt⟩ ↦ lt_irrefl _ (heq ▸ hlt)⟩

/-- **Item 2b (mixed anti-diagonal `(1, -1)` under `paramSymmetryOrbit`)**: `(1, -1)` satisfies
`IsMixed 1 (-1)`, yet every `q ∈ paramSymmetryOrbit 1 (-1)` satisfies `|q.1| = |q.2|` and hence
fails `q.2 < 0 ∧ 0 < q.1 ∧ |q.2| < q.1`. -/
theorem erratum_mixed_strict_wedge_counterexample :
    IsMixed 1 (-1) ∧
    (∀ q ∈ paramSymmetryOrbit 1 (-1),
      |q.1| = |q.2| ∧ ¬ (q.2 < 0 ∧ 0 < q.1 ∧ |q.2| < q.1)) ∧
    ¬ ∃ q ∈ paramSymmetryOrbit 1 (-1), q.2 < 0 ∧ 0 < q.1 ∧ |q.2| < q.1 := by
  have hmix : IsMixed 1 (-1) := by rw [isMixed_iff]; norm_num
  refine ⟨hmix, fun q hq ↦ ?_,
    (exists_mem_paramSymmetryOrbit_mixed_lt_iff hmix).not.mpr (by norm_num)⟩
  obtain ⟨ρ, hρ, p, hp, rfl⟩ := mem_paramSymmetryOrbit_iff.mp hq
  have habs : |(ρ • p).1| = |(ρ • p).2| := by
    rcases mem_kleinOrbit_iff.mp hp with rfl | rfl | rfl | rfl <;>
      simp [abs_of_pos hρ]
  refine ⟨habs, fun ⟨_, hq1, hlt⟩ ↦ ?_⟩
  rw [← habs, abs_of_pos hq1] at hlt
  exact lt_irrefl _ hlt

/-! ### 3. Missing `/ |α + β|` Factor in Hopf Frequency `ω` and `ℓ₁` (Eq. (11)) -/

private lemma deriv_vectorField_line (α β lam gam : ℝ) (q v : ℝ × ℝ) :
    deriv (fun t : ℝ ↦ vectorField α β lam gam (q + t • v)) =
      fun t : ℝ ↦
        (2 * (q.1 + t * v.1) * v.1 + 2 * α * v.2, 2 * β * v.1 + 2 * (q.2 + t * v.2) * v.2) := by
  funext t
  have hline : HasDerivAt (fun r : ℝ ↦ q + r • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add q
  have hd := ((hasFDerivAt_vectorField α β lam gam (q + t • v)).comp_hasDerivAt t hline).deriv
  change deriv (vectorField α β lam gam ∘ fun r ↦ q + r • v) t = _
  rw [hd]; simp [ODE.prodMatrixCLM_apply]

private lemma deriv_affine_prod (a₀ a₁ b₀ b₁ : ℝ) :
    deriv (fun t : ℝ ↦ (a₀ + t * a₁, b₀ + t * b₁)) = fun _ : ℝ ↦ (a₁, b₁) := by
  funext t
  have h1 : HasDerivAt (fun r : ℝ ↦ a₀ + r * a₁) a₁ t := by
    simpa using ((hasDerivAt_id t).mul_const a₁).const_add a₀
  have h2 : HasDerivAt (fun r : ℝ ↦ b₀ + r * b₁) b₁ t := by
    simpa using ((hasDerivAt_id t).mul_const b₁).const_add b₀
  exact ((h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt.congr_deriv (by simp)).deriv

private lemma deriv_deriv_vectorField_line (α β lam gam : ℝ) (q v : ℝ × ℝ) :
    deriv (deriv fun t : ℝ ↦ vectorField α β lam gam (q + t • v)) =
      fun _ : ℝ ↦ (2 * v.1 ^ 2, 2 * v.2 ^ 2) := by
  rw [deriv_vectorField_line]
  have haff : (fun t : ℝ ↦
      (2 * (q.1 + t * v.1) * v.1 + 2 * α * v.2, 2 * β * v.1 + 2 * (q.2 + t * v.2) * v.2)) =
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
        add_zero] <;> ring
  rw [h1, deriv_affine_prod]

private lemma iteratedFDeriv_vectorField_two (α β lam gam : ℝ) (p₀ u v : ℝ × ℝ) (j k : ℕ)
    (hjk : j + k = 2) :
    iteratedFDeriv ℝ (j + k) (vectorField α β lam gam) p₀
        (fun i : Fin (j + k) ↦ if (i : ℕ) < j then u else v) =
      if j = 2 then (2 * u.1 ^ 2, 2 * u.2 ^ 2)
      else if j = 1 then (2 * u.1 * v.1, 2 * u.2 * v.2)
      else (2 * v.1 ^ 2, 2 * v.2 ^ 2) := by
  rw [ODE.iteratedFDeriv_add_smul_eq_iteratedDeriv
    ((contDiff_vectorField α β lam gam).of_le le_top) p₀ u v]
  rcases (by omega : j = 2 ∨ j = 1 ∨ j = 0) with rfl | rfl | rfl
  · obtain rfl : k = 0 := by omega
    simp only [iteratedDeriv_zero, zero_smul, add_zero, ↓reduceIte, iteratedDeriv_succ,
      deriv_deriv_vectorField_line]
  · obtain rfl : k = 1 := by omega
    simp only [Nat.reduceEqDiff, ↓reduceIte, iteratedDeriv_succ, iteratedDeriv_zero,
      deriv_mixed_vectorField_line]
  · obtain rfl : k = 2 := by omega
    simp only [Nat.reduceEqDiff, ↓reduceIte, iteratedDeriv_zero, iteratedDeriv_succ,
      deriv_deriv_vectorField_line]

private lemma iteratedFDeriv_vectorField_three (α β lam gam : ℝ) (p₀ u v : ℝ × ℝ) (j k : ℕ)
    (hjk : j + k = 3) :
    iteratedFDeriv ℝ (j + k) (vectorField α β lam gam) p₀
        (fun i : Fin (j + k) ↦ if (i : ℕ) < j then u else v) = 0 := by
  rw [ODE.iteratedFDeriv_add_smul_eq_iteratedDeriv
    ((contDiff_vectorField α β lam gam).of_le le_top) p₀ u v]
  rcases (by omega : j = 3 ∨ j = 2 ∨ j = 1 ∨ j = 0) with rfl | rfl | rfl | rfl
  · obtain rfl : k = 0 := by omega
    simp only [iteratedDeriv_zero, zero_smul, add_zero, iteratedDeriv_succ,
      deriv_deriv_vectorField_line, deriv_const]
  · obtain rfl : k = 1 := by omega
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_mixed_vectorField_line, deriv_const]
  · obtain rfl : k = 2 := by omega
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    have h2 : (fun s : ℝ ↦
        deriv (deriv fun t : ℝ ↦ vectorField α β lam gam (p₀ + s • u + t • v)) 0) =
        fun _ : ℝ ↦ (2 * v.1 ^ 2, 2 * v.2 ^ 2) := by
      funext s; rw [deriv_deriv_vectorField_line]
    rw [h2, deriv_const]
  · obtain rfl : k = 3 := by omega
    simp only [iteratedDeriv_zero, iteratedDeriv_succ, deriv_deriv_vectorField_line, deriv_const]

private lemma firstLyapunovKuznetsov_vectorField_unit {α β lam gam ω : ℝ}
    (hab : α + β ≠ 0) (hβ : β ≠ 0) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ = (-gam / (α + β), gam / (α + β)))
    (hJ : ODE.IsHopfLinear (jacobian α β p₀.1 p₀.2) ω) :
    ODE.firstLyapunovGH (vectorField α β lam gam) p₀ (1, 0) (jacobian α β p₀.1 p₀.2) ω =
        2 * β * gam / ω ^ 4 ∧
      ODE.firstLyapunovKuznetsov (vectorField α β lam gam) p₀ (1, 0) (jacobian α β p₀.1 p₀.2) ω =
        4 * β * gam / ω ^ 3 := by
  have hω : ω ≠ 0 := hJ.1.ne'
  have hy₀ : p₀.2 = -p₀.1 := by rw [hp₀]; ring
  have hx₀ : (α + β) * p₀.1 = -gam := by rw [hp₀]; field_simp [hab]
  have hdet : -4 * (p₀.1 ^ 2 + α * β) = ω ^ 2 := by
    have hd := hJ.2.2; rw [jacobian_det, hy₀] at hd; linarith
  let J := jacobian α β p₀.1 p₀.2
  have he₂ : ODE.hopfBasisSecond J ω (1, 0) = (2 * p₀.1 / ω, 2 * β / ω) := by
    dsimp only [J]; rw [ODE.hopfBasisSecond_apply]; ext <;> simp [div_eq_inv_mul]
  have hbdet : ODE.hopfBasisDet J ω (1, 0) = 2 * β / ω := by
    rw [ODE.hopfBasisDet_def, he₂]; ring
  have hF20 : ODE.hopfJetFst (vectorField α β lam gam) p₀ (1, 0) J ω 2 0 = 2 := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 2 0 rfl]
    simp only [↓reduceIte, ODE.hopfCoordFst_def, he₂, hbdet]; field_simp [hω, hβ]; ring
  have hF11 : ODE.hopfJetFst (vectorField α β lam gam) p₀ (1, 0) J ω 1 1 = 4 * p₀.1 / ω := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 1 1 rfl]
    simp only [Nat.reduceEqDiff, ↓reduceIte, ODE.hopfCoordFst_def, he₂, hbdet]
    field_simp [hω, hβ]; ring
  have hF02 : ODE.hopfJetFst (vectorField α β lam gam) p₀ (1, 0) J ω 0 2 =
      8 * p₀.1 * (p₀.1 - β) / ω ^ 2 := by
    rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 0 2 rfl]
    simp only [Nat.reduceEqDiff, ↓reduceIte, ODE.hopfCoordFst_def, he₂, hbdet]
    field_simp [hω, hβ]; ring
  have hG20 : ODE.hopfJetSnd (vectorField α β lam gam) p₀ (1, 0) J ω 2 0 = 0 := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 2 0 rfl]
    simp only [↓reduceIte, ODE.hopfCoordSnd_def, hbdet]; ring
  have hG11 : ODE.hopfJetSnd (vectorField α β lam gam) p₀ (1, 0) J ω 1 1 = 0 := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 1 1 rfl]
    simp only [Nat.reduceEqDiff, ↓reduceIte, ODE.hopfCoordSnd_def, he₂, hbdet]; ring
  have hG02 : ODE.hopfJetSnd (vectorField α β lam gam) p₀ (1, 0) J ω 0 2 = 4 * β / ω := by
    rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_two _ _ _ _ _ _ _ 0 2 rfl]
    simp only [Nat.reduceEqDiff, ↓reduceIte, ODE.hopfCoordSnd_def, he₂, hbdet]
    field_simp [hω, hβ]; ring
  have hGH : ODE.firstLyapunovGH (vectorField α β lam gam) p₀ (1, 0) J ω =
      2 * β * gam / ω ^ 4 := by
    rw [ODE.firstLyapunovGH_def,
      show ODE.hopfJetFst (vectorField α β lam gam) p₀ (1, 0) J ω 3 0 = 0 by
        rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_three _ _ _ _ _ _ _ 3 0 rfl]
        simp [ODE.hopfCoordFst_def],
      show ODE.hopfJetFst (vectorField α β lam gam) p₀ (1, 0) J ω 1 2 = 0 by
        rw [ODE.hopfJetFst_def, iteratedFDeriv_vectorField_three _ _ _ _ _ _ _ 1 2 rfl]
        simp [ODE.hopfCoordFst_def],
      show ODE.hopfJetSnd (vectorField α β lam gam) p₀ (1, 0) J ω 2 1 = 0 by
        rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_three _ _ _ _ _ _ _ 2 1 rfl]
        simp [ODE.hopfCoordSnd_def],
      show ODE.hopfJetSnd (vectorField α β lam gam) p₀ (1, 0) J ω 0 3 = 0 by
        rw [ODE.hopfJetSnd_def, iteratedFDeriv_vectorField_three _ _ _ _ _ _ _ 0 3 rfl]
        simp [ODE.hopfCoordSnd_def],
      hF20, hF11, hF02, hG20, hG11, hG02]
    field_simp [hω]
    linear_combination -8 * p₀.1 * hdet - 32 * β * hx₀
  exact ⟨hGH, by rw [ODE.firstLyapunovKuznetsov_def, hGH]; field_simp [hω]; ring⟩

/-- **Item 3 (missing `/ |α + β|` in Eq. (11) at `(31/10, -13/10, 1)`)**: inside the
canonical mixed wedge `α > |β| > 0 > β` (`α + β = 9/5 ≠ 1`) with
`lam = lambdaTr0 1 (31/10) (-13/10)` and trace-zero equilibrium `p₀ = (-5/9, 5/9)`,
`ω_true = √(det J)` equals `ω_paper / |α + β| ≠ ω_paper`, and `4 * β * gam / ω_paper ^ 3`
disagrees with `ODE.firstLyapunovKuznetsov` (`= 4 * β * gam / ω_true ^ 3`). -/
theorem erratum_hopf_frequency_and_l1_counterexample :
    let α : ℝ := 31 / 10; let β : ℝ := -13 / 10; let gam : ℝ := 1
    let lam : ℝ := lambdaTr0 gam α β
    let p₀ : ℝ × ℝ := (-5 / 9, 5 / 9)
    let J := jacobian α β p₀.1 p₀.2
    let ω_paper : ℝ := 2 * Real.sqrt (-gam ^ 2 - α * β * (α + β) ^ 2)
    let ω_true : ℝ := Real.sqrt J.det
    (β < 0 ∧ 0 < |β| ∧ |β| < α) ∧
    (IsEquilibrium α β lam gam p₀ ∧ J.trace = 0 ∧ ODE.IsHopfLinear J ω_true ∧
      ¬ ODE.IsHopfLinear J ω_paper) ∧
    (ω_true = ω_paper / |α + β| ∧ ω_true ≠ ω_paper) ∧
    (ODE.firstLyapunovKuznetsov (vectorField α β lam gam) p₀ (1, 0) J ω_true =
        4 * β * gam / ω_true ^ 3 ∧
      2 * ω_true⁻¹ * ODE.firstLyapunovGH (vectorField α β lam gam) p₀ (ω_true, 0) J ω_true =
        4 * β * gam / ω_true ^ 3 ∧
      4 * β * gam / ω_paper ^ 3 ≠
        ODE.firstLyapunovKuznetsov (vectorField α β lam gam) p₀ (1, 0) J ω_true) := by
  intro α β gam lam p₀ J ω_paper ω_true
  have hwedge : β < 0 ∧ 0 < |β| ∧ |β| < α := by norm_num [α, β]
  have hab : α + β ≠ 0 := by norm_num [α, β]
  have hp₀_eq : p₀ = (-gam / (α + β), gam / (α + β)) := by ext <;> norm_num [p₀, gam, α, β]
  have heq_tr : IsEquilibrium α β lam gam p₀ ∧ J.trace = 0 :=
    (isEquilibrium_and_trace_zero_iff hab lam gam p₀).mpr ⟨hp₀_eq, rfl⟩
  have hdet_val : J.det = 30143 / 2025 := by
    dsimp only [J]; rw [jacobian_det]; norm_num [p₀, α, β]
  have hrad_val : -gam ^ 2 - α * β * (α + β) ^ 2 = 30143 / 2500 := by norm_num [gam, α, β]
  have hω_true_pos : 0 < ω_true := by dsimp only [ω_true]; rw [hdet_val]; positivity
  have hhopf_true : ODE.IsHopfLinear J ω_true := by
    rw [ODE.isHopfLinear_iff]
    refine ⟨hω_true_pos, heq_tr.2, ?_⟩
    dsimp only [ω_true]; rw [Real.sq_sqrt (by rw [hdet_val]; positivity)]
  have hω_rel : ω_true = ω_paper / |α + β| := by
    dsimp only [ω_true, ω_paper]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [hdet_val, hrad_val, show |α + β| = 9 / 5 by norm_num [α, β],
      show (30143 : ℝ) / 2025 = (5 / 9 : ℝ) ^ 2 * 4 * (30143 / 2500) by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), hsqrt4]
    ring
  have hω_ne : ω_true ≠ ω_paper := by
    have habs : |α + β| = 9 / 5 := by norm_num [α, β]
    rw [hω_rel, habs] at hω_true_pos ⊢; linarith
  have hnot_hopf_paper : ¬ ODE.IsHopfLinear J ω_paper := by
    rw [ODE.isHopfLinear_iff]; rintro ⟨hpos, _, hsq⟩
    exact hω_ne (by nlinarith [hhopf_true.2.2])
  obtain ⟨hGH, hKuz⟩ :=
    firstLyapunovKuznetsov_vectorField_unit (lam := lam) hab (by norm_num [β]) hp₀_eq hhopf_true
  have hscaled :
      2 * ω_true⁻¹ * ODE.firstLyapunovGH (vectorField α β lam gam) p₀ (ω_true, 0) J ω_true =
        4 * β * gam / ω_true ^ 3 := by
    have hsmul : (ω_true, (0 : ℝ)) = ω_true • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hsmul, ODE.firstLyapunovGH_smul _ _ _ _ _ hω_true_pos.ne', hGH]
    field_simp [hω_true_pos.ne']; ring
  have hl1_ne : 4 * β * gam / ω_paper ^ 3 ≠
      ODE.firstLyapunovKuznetsov (vectorField α β lam gam) p₀ (1, 0) J ω_true := by
    have hpaper : ω_paper = (9 / 5 : ℝ) * ω_true := by
      have habs : |α + β| = 9 / 5 := by norm_num [α, β]
      rw [hω_rel, habs]; ring
    rw [hKuz, hpaper]
    intro heq
    have hω3 : ω_true ^ 3 ≠ 0 := pow_ne_zero 3 hω_true_pos.ne'
    have hnum : 4 * β * gam = -26 / 5 := by norm_num [β, gam]
    rw [hnum] at heq; field_simp [hω3] at heq; linarith
  exact ⟨hwedge, ⟨heq_tr.1, heq_tr.2, hhopf_true, hnot_hopf_paper⟩, ⟨hω_rel, hω_ne⟩,
    ⟨hKuz, hscaled, hl1_ne⟩⟩

/-! ### 4. Sign-Reversed Takens–Bogdanov Interval When `α + β < 0` and Bautin Point `γ = 0` -/

/-- **Item 4 (empty `(gammaTBNeg, gammaTBPos)` interval when `α + β < 0` and Bautin vanishing at
`γ = 0`, Section 2.3 line 272)**:
1. At `(α, β) = (1, -2)` (`IsMixed 1 (-2)`, `α + β = -1 < 0`),
   `gammaTBPos 1 (-2) < gammaTBNeg 1 (-2)` so
   `{gam | gammaTBNeg 1 (-2) < gam < gammaTBPos 1 (-2)} = ∅`, even though
   `vectorFieldMu 1 (-2) 0 0` has a trace-zero Hopf equilibrium at `(0, 0)` with frequency
   `2 * √2`.
2. At `(α, β) = (31/10, -13/10)` (`0 < α + β`), `gam = 0` lies strictly inside
   `Ioo (gammaTBNeg α β) (gammaTBPos α β)` with a Hopf linearization at `(0, 0)`, yet its first
   Lyapunov coefficient `ODE.firstLyapunovKuznetsov` vanishes (`= 0`, Bautin point). -/
theorem erratum_gammaTB_interval_empty_of_add_neg :
    IsMixed 1 (-2) ∧ (1 : ℝ) + (-2) < 0 ∧
    gammaTBPos 1 (-2) < gammaTBNeg 1 (-2) ∧
    {gam : ℝ | gammaTBNeg 1 (-2) < gam ∧ gam < gammaTBPos 1 (-2)} = ∅ ∧
    (vectorFieldMu 1 (-2) 0 0 (0, 0) = (0, 0) ∧
      ODE.IsHopfLinear (jacobian 1 (-2) 0 0) (2 * Real.sqrt 2)) ∧
    (let α : ℝ := 31 / 10; let β : ℝ := -13 / 10
     let ω₀ : ℝ := 2 * Real.sqrt (403 / 100)
     (0 : ℝ) ∈ Ioo (gammaTBNeg α β) (gammaTBPos α β) ∧
     vectorFieldMu α β 0 0 (0, 0) = (0, 0) ∧
     ODE.IsHopfLinear (jacobian α β 0 0) ω₀ ∧
     ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 0) (0, 0) (1, 0)
       (jacobian α β 0 0) ω₀ = 0) := by
  have hmix12 : IsMixed 1 (-2) := by rw [isMixed_iff]; norm_num
  have hadd12 : (1 : ℝ) + (-2) < 0 := by norm_num
  have hord12 := (gammaTB_ordering_of_add_neg hmix12 hadd12).2.2
  have hemp : {gam : ℝ | gammaTBNeg 1 (-2) < gam ∧ gam < gammaTBPos 1 (-2)} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ by linarith
  have heq12 : vectorFieldMu 1 (-2) 0 0 (0, 0) = (0, 0) := by
    rw [vectorFieldMu_apply, lambdaTr0_def]; ext <;> norm_num
  have hhopf12 : ODE.IsHopfLinear (jacobian 1 (-2) 0 0) (2 * Real.sqrt 2) := by
    rw [ODE.isHopfLinear_iff, jacobian_trace, jacobian_det]
    refine ⟨by positivity, by norm_num, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨hmix12, hadd12, hord12, hemp, ⟨heq12, hhopf12⟩, ?_⟩
  dsimp only
  let α : ℝ := 31 / 10
  let β : ℝ := -13 / 10
  let ω₀ : ℝ := 2 * Real.sqrt (403 / 100)
  have ho := gammaTB_ordering_of_add_pos (α := α) (β := β)
    (by rw [isMixed_iff]; norm_num [α, β]) (by norm_num [α, β])
  have hvf0 : vectorFieldMu α β 0 0 = vectorField α β 0 0 := by
    rw [vectorFieldMu_def, zero_add, show lambdaTr0 0 α β = 0 by rw [lambdaTr0_def]; norm_num]
  have heq0 : vectorFieldMu α β 0 0 (0, 0) = (0, 0) := by
    rw [hvf0, vectorField_apply]; ext <;> norm_num
  have hhopf0 : ODE.IsHopfLinear (jacobian α β 0 0) ω₀ := by
    rw [ODE.isHopfLinear_iff, jacobian_trace, jacobian_det]
    refine ⟨by dsimp [ω₀]; positivity, by norm_num, ?_⟩
    dsimp [ω₀]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num [α, β]
  have hl1_0 : ODE.firstLyapunovKuznetsov (vectorFieldMu α β 0 0) (0, 0) (1, 0)
      (jacobian α β 0 0) ω₀ = 0 := by
    rw [hvf0, (firstLyapunovKuznetsov_vectorField_unit (lam := 0) (p₀ := (0, 0))
      (by norm_num [α, β]) (by norm_num [β]) (by ext <;> norm_num) hhopf0).2]
    norm_num
  exact ⟨⟨ho.1, ho.2.1⟩, heq0, hhopf0, hl1_0⟩

/-! ### 5. Typographical Slip `μ > 0` for `γ > 0` in Supercritical Hopf Prose -/

/-- **Item 5 (no trace-zero or Hopf equilibrium for `μ > 0`, Section 4.2 line 442)**: whenever
`α + β ≠ 0` and `0 < mu`, `vectorFieldMu α β mu gam` has no equilibrium with zero Jacobian trace
(and hence no Hopf equilibrium `ODE.IsHopfLinear`). -/
theorem erratum_no_hopf_for_mu_pos {α β mu gam : ℝ} (hab : α + β ≠ 0) (hmu : 0 < mu) :
    (¬ ∃ p : ℝ × ℝ, vectorFieldMu α β mu gam p = 0 ∧ (jacobian α β p.1 p.2).trace = 0) ∧
    (¬ ∃ (p : ℝ × ℝ) (ω : ℝ), vectorFieldMu α β mu gam p = 0 ∧
      ODE.IsHopfLinear (jacobian α β p.1 p.2) ω) := by
  have hno_tr :
      ¬ ∃ p : ℝ × ℝ, vectorFieldMu α β mu gam p = 0 ∧ (jacobian α β p.1 p.2).trace = 0 := by
    rintro ⟨p, hp⟩
    exact hmu.ne' ((isEquilibrium_mu_and_trace_zero_iff hab mu gam p).mp hp).2
  exact ⟨hno_tr, fun ⟨p, _, heq, hhopf⟩ ↦ hno_tr ⟨p, heq, hhopf.2.1⟩⟩

/-! ### 6. Reversed Sign in `4 * ψ / π - 1` Departure Angle -/

/-- **Item 6 (reversed sign in `4 * departurePsi p / π - 1`, Section 5 line 528)**: measuring the
polar angle `departurePsi p` from `(-10, -10)`, `4 * departurePsi p / π - 1` evaluates to `+1` at
`(-10, 10)` and `-1` at `(10, -10)`, is strictly decreasing (`StrictAntiOn`) from left to right
along the top edge `[-10, 10] × {10}`, and decreases from `0` at `y = 10` to `-1` at `y = -10`
along the right edge `{10} × [-10, 10]`. -/
theorem erratum_departureAngle_paper_sign_reversed :
    4 * departurePsi (-10, 10) / Real.pi - 1 = 1 ∧
    4 * departurePsi (-10, 10) / Real.pi - 1 ≠ -1 ∧
    4 * departurePsi (10, -10) / Real.pi - 1 = -1 ∧
    4 * departurePsi (10, -10) / Real.pi - 1 ≠ 1 ∧
    StrictAntiOn (fun x : ℝ ↦ 4 * departurePsi (x, 10) / Real.pi - 1) (Icc (-10 : ℝ) 10) ∧
    ¬ MonotoneOn (fun x : ℝ ↦ 4 * departurePsi (x, 10) / Real.pi - 1) (Icc (-10 : ℝ) 10) ∧
    StrictMonoOn (fun y : ℝ ↦ 4 * departurePsi (10, y) / Real.pi - 1) (Icc (-10 : ℝ) 10) := by
  have htl : 4 * departurePsi (-10, 10) / Real.pi - 1 = 1 := by
    rw [departurePsi_top_left]; field_simp [Real.pi_ne_zero]; ring
  have hbr : 4 * departurePsi (10, -10) / Real.pi - 1 = -1 := by
    rw [departurePsi_bottom_right]; ring
  have hanti :
      StrictAntiOn (fun x : ℝ ↦ 4 * departurePsi (x, 10) / Real.pi - 1) (Icc (-10 : ℝ) 10) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hpsi := strictMonoOn_departureAngle_top_edge.1 hx₁ hx₂ hlt
    dsimp only
    linarith [div_lt_div_of_pos_right
      (by linarith : 4 * departurePsi (x₂, 10) < 4 * departurePsi (x₁, 10)) Real.pi_pos]
  have hnot_mono :
      ¬ MonotoneOn (fun x : ℝ ↦ 4 * departurePsi (x, 10) / Real.pi - 1) (Icc (-10 : ℝ) 10) := by
    intro hmono
    have hle := hmono (by norm_num : (-10 : ℝ) ∈ Icc (-10 : ℝ) 10)
      (by norm_num : (10 : ℝ) ∈ Icc (-10 : ℝ) 10) (by norm_num)
    have hlt := hanti (by norm_num : (-10 : ℝ) ∈ Icc (-10 : ℝ) 10)
      (by norm_num : (10 : ℝ) ∈ Icc (-10 : ℝ) 10) (by norm_num)
    linarith
  have hright :
      StrictMonoOn (fun y : ℝ ↦ 4 * departurePsi (10, y) / Real.pi - 1) (Icc (-10 : ℝ) 10) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    have hpsi := strictAntiOn_departureAngle_right_edge.1 hy₁ hy₂ hlt
    dsimp only
    linarith [div_lt_div_of_pos_right
      (by linarith : 4 * departurePsi (10, y₁) < 4 * departurePsi (10, y₂)) Real.pi_pos]
  exact ⟨htl, by linarith, hbr, by linarith, hanti, hnot_mono, hright⟩

/-! ### 7. Omitted Overdot `\dot u_r(t)` in Integral Phase Conditions (`Appendix A`) -/

/-- **Item 7 (nonzero self-evaluation of undotted printed phase condition on periodic orbits,
Appendix A lines 759–761, 780, 806)**: on the smooth unit-circle periodic loop
`u_ref t = (cos (2πt), sin (2πt))` (`u_ref 0 = u_ref 1`), evaluating the printed undotted
expression `phaseConditionPrinted` at the initial continuation guess `u = u_ref, u_± = u_ref 0/1`
gives `1 > 0` (hence `≠ 0`), whereas the derivative-weighted phase condition
`phaseConditionRef u_ref u_ref` vanishes identically with positive shift derivative `(2π)²`. -/
theorem erratum_phaseConditionPrinted_periodic_self_nonzero :
    let u_ref : ℝ → ℝ × ℝ := fun t ↦ (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))
    ContDiff ℝ ⊤ u_ref ∧ u_ref 0 = u_ref 1 ∧ (∀ t : ℝ, deriv u_ref t ≠ (0, 0)) ∧
    phaseConditionPrinted u_ref (u_ref 0) (u_ref 1) u_ref (u_ref 0) (u_ref 1) = 1 ∧
    0 < phaseConditionPrinted u_ref (u_ref 0) (u_ref 1) u_ref (u_ref 0) (u_ref 1) ∧
    phaseConditionPrinted u_ref (u_ref 0) (u_ref 1) u_ref (u_ref 0) (u_ref 1) ≠ 0 ∧
    phaseConditionRef u_ref u_ref = 0 ∧
    HasDerivAt (fun s ↦ phaseConditionRef u_ref (fun t ↦ u_ref (t + s)))
      ((2 * Real.pi) ^ 2) 0 := by
  intro u_ref
  have hsmooth : ContDiff ℝ ⊤ u_ref :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).prodMk
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hper : u_ref 0 = u_ref 1 := by
    ext <;> simp [u_ref, Real.cos_two_pi, Real.sin_two_pi]
  have hderiv : ∀ t : ℝ, HasDerivAt u_ref
      (-2 * Real.pi * Real.sin (2 * Real.pi * t),
        2 * Real.pi * Real.cos (2 * Real.pi * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t :=
      ((hasDerivAt_id t).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
        (-2 * Real.pi * Real.sin (2 * Real.pi * t)) t :=
      ((Real.hasDerivAt_cos (2 * Real.pi * t)).scomp t hlin).congr_deriv
        (by simp only [smul_eq_mul]; ring)
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
        (2 * Real.pi * Real.cos (2 * Real.pi * t)) t :=
      ((Real.hasDerivAt_sin (2 * Real.pi * t)).scomp t hlin).congr_deriv
        (by simp only [smul_eq_mul])
    exact (hc.hasFDerivAt.prodMk hs.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
  have hdu_ne : ∀ t : ℝ, deriv u_ref t ≠ (0, 0) := fun t h0 ↦ by
    rw [(hderiv t).deriv] at h0
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    dsimp only at h1 h2
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith [sq_pos_of_pos hpi]
  have hprinted_one :
      phaseConditionPrinted u_ref (u_ref 0) (u_ref 1) u_ref (u_ref 0) (u_ref 1) = 1 := by
    rw [phaseConditionPrinted_periodic_self_eq_norm_sq hper]
    have hunit : ∀ t : ℝ, euclidDot (u_ref t) (u_ref t) = 1 := fun t ↦ by
      dsimp only [u_ref]; rw [euclidDot_apply]
      linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    simp [hunit]
  have hprinted_pos :
      0 < phaseConditionPrinted u_ref (u_ref 0) (u_ref 1) u_ref (u_ref 0) (u_ref 1) :=
    phaseConditionPrinted_periodic_self_pos hper hsmooth.continuous.continuousOn
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [u_ref]⟩
  have href_zero : phaseConditionRef u_ref u_ref = 0 :=
    phaseConditionRef_self_eq_zero (fun t _ ↦ (hderiv t).differentiableAt)
      (hsmooth.of_le le_top |>.continuous_deriv le_rfl).continuousOn
  have hshift : HasDerivAt (fun s ↦ phaseConditionRef u_ref (fun t ↦ u_ref (t + s)))
      ((2 * Real.pi) ^ 2) 0 := by
    have hd := hasDerivAt_phaseConditionRef_shift (hsmooth.of_le le_top)
    have hint : (∫ t in (0 : ℝ)..1, euclidDot (deriv u_ref t) (deriv u_ref t)) =
        (2 * Real.pi) ^ 2 := by
      have hnorm : ∀ t : ℝ, euclidDot (deriv u_ref t) (deriv u_ref t) = (2 * Real.pi) ^ 2 :=
        fun t ↦ by
          rw [(hderiv t).deriv, euclidDot_apply]
          linear_combination (2 * Real.pi) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      simp [hnorm]
    rwa [hint] at hd
  exact ⟨hsmooth, hper, hdu_ne, hprinted_one, hprinted_pos, hprinted_pos.ne', href_zero, hshift⟩

/-! ### 8. Reversed Hopf Existence Inequality in Section 2.3 (`line 245`) -/

/-- **Item 8 (reversed `>` vs. `<` inequality for mixed Hopf bifurcations, Section 2.3 line
245)**: at `(α, β, gam) = (31/10, -13/10, 4)` inside the canonical mixed wedge (`α > |β| > 0 > β`),
the trace-zero equilibrium `p₀ = traceZeroEq α β gam = (-20/9, 20/9)` satisfies both printed
inequalities `p₀.1 ^ 2 > -α * β` (`400/81 > 403/100`) and `gam ^ 2 > -α * β * (α + β) ^ 2`
(`16 > 32643/2500`), yet `J.det < 0` (neutral saddle, `¬ ∃ ω, ODE.IsHopfLinear J ω`) and
`p₀` is Lyapunov-unstable for both `vectorField` and `vectorFieldMu`. -/
theorem erratum_hopf_inequality_reversed_counterexample :
    let α : ℝ := 31 / 10; let β : ℝ := -13 / 10; let gam : ℝ := 4
    let lam : ℝ := lambdaTr0 gam α β
    let p₀ : ℝ × ℝ := traceZeroEq α β gam
    let J := jacobian α β p₀.1 p₀.2
    (IsMixed α β ∧ β < 0 ∧ 0 < |β| ∧ |β| < α ∧ α + β ≠ 0) ∧
    (IsEquilibrium α β lam gam p₀ ∧ J.trace = 0) ∧
    (-α * β < p₀.1 ^ 2 ∧ -α * β * (α + β) ^ 2 < gam ^ 2) ∧
    (J.det < 0 ∧ ¬ ∃ ω : ℝ, ODE.IsHopfLinear J ω) ∧
    (¬ ODE.IsLyapunovStable (vectorField α β lam gam) p₀ ∧
      ¬ ODE.IsLyapunovStable (vectorFieldMu α β 0 gam) p₀) := by
  intro α β gam lam p₀ J
  have hmix : IsMixed α β := by rw [isMixed_iff]; norm_num [α, β]
  have hwedge : β < 0 ∧ 0 < |β| ∧ |β| < α := by norm_num [α, β]
  have hab : α + β ≠ 0 := by norm_num [α, β]
  have heq := isEquilibrium_traceZeroEq hab gam
  have hp1 : p₀.1 = -20 / 9 := by dsimp only [p₀]; rw [traceZeroEq_apply]; norm_num [α, β, gam]
  have hx_gt : -α * β < p₀.1 ^ 2 := by rw [hp1]; norm_num [α, β]
  have hgam_gt : -α * β * (α + β) ^ 2 < gam ^ 2 := by norm_num [α, β, gam]
  have hneut := isNeutralSaddle_traceZeroEq_iff hab gam
  have hhopf := isHopfLinear_traceZeroEq_iff hab gam
  have hdet_neg : J.det < 0 := hneut.1.mpr hgam_gt
  have hnot_hopf : ¬ ∃ ω : ℝ, ODE.IsHopfLinear J ω := fun h ↦ by
    have hlt := hhopf.1.mp h; linarith
  have hunst := hneut.2.1 hgam_gt
  exact ⟨⟨hmix, hwedge.1, hwedge.2.1, hwedge.2.2, hab⟩, ⟨heq.1, heq.2.2⟩, ⟨hx_gt, hgam_gt⟩,
    ⟨hdet_neg, hnot_hopf⟩, hunst⟩

end Papers.arxiv_2605_03557

end
