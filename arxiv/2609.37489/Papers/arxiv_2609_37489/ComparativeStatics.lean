module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbod Abtahi, Hamed Rahimian, Amin
   Khademi, "A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning",
   arXiv:2609.37489v1, https://arxiv.org/abs/2609.37489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37489.Subproblem

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparative Statics and Sensitivity Analysis of Optimal Learning Effort

Formalization of Section 4 (`sec: comparativestatics`, `thm:cs_min`, `thm:cs_value`) from Abtahi,
Rahimian, and Khademi, *A Two-Stage Stochastic Facility Location Problem with Endogenous Demand
Learning* (`arXiv:2609.37489v1`). For joint `benchmarkStdDev` non-vacuity witnesses and the
`flatLearningStdDev` non-differentiability counterexample (`thm:cs_min`), see
`Papers.arxiv_2609_37489.ComparativeStaticsWitnesses`.

## Main declarations

- `Papers.arxiv_2609_37489.isLocalRegularAt_abstractObj_deriv_eq_zero`: interior stationarity
  `0 < d_j < d₀` and `φ_j'(n*(θ)_j) = 0` under `IsLocalRegularAt` (Assumption 2).
- `Papers.arxiv_2609_37489.strictAntiOn_nStar_d`,
  `Papers.arxiv_2609_37489.strictMonoOn_value_d`: global strict monotonicity of `n*(d_j)_j` and
  `V*(d_j)` on `T` under `IsLearningStdDev` (Assumption 1) alone.
- `Papers.arxiv_2609_37489.monotoneOn_nStar_sigma`,
  `Papers.arxiv_2609_37489.strictMonoOn_value_sigma`,
  `Papers.arxiv_2609_37489.strictMonoOn_nStar_sigma`: monotonicity and strict monotonicity of
  `n*(σ_j)_j` and `V*(σ_j)` under `IsLearningStdDev` alone via Topkis MVT, Lebesgue FTC, and Fatou.
- `Papers.arxiv_2609_37489.hasDerivAt_nStar_d_and_neg`,
  `Papers.arxiv_2609_37489.hasDerivAt_valueStar_d_and_pos`: Theorems 1 and 2 (`thm:cs_min`,
  `thm:cs_value`) with respect to sampling cost `d_j`.
- `Papers.arxiv_2609_37489.hasDerivAt_nStar_sigma_and_pos`,
  `Papers.arxiv_2609_37489.hasDerivAt_valueStar_sigma_and_pos`: Theorems 1 and 2 (`thm:cs_min`,
  `thm:cs_value`) with respect to demand uncertainty `σ_j`.

## Source correspondence

- `thm:cs_min`: `strictAntiOn_nStar_d`, `monotoneOn_nStar_sigma`, `strictMonoOn_nStar_sigma`,
  `hasDerivAt_nStar_d_and_neg`, `hasDerivAt_nStar_sigma_and_pos` (and counterexample
  `thm_cs_min_flat_nondiff_counterexample` in `ComparativeStaticsWitnesses.lean`).
- `thm:cs_value`: `strictMonoOn_value_d`, `strictMonoOn_value_sigma`,
  `hasDerivAt_valueStar_d_and_pos`, `hasDerivAt_valueStar_sigma_and_pos`.

## Formalization Notes

See `Subproblem.lean` and `README.md#formalization-notes` for repairs in the underlying Lemma 1
(`lem:char-g`),
Corollary 1 (`cor:min-g`), and Lemma 3 (`lem:g-signs`). In `thm:cs_min`, the implicit-function
derivative formulas require `C²` regularity with `φ''(n*(θ₀)) > 0` (`h''(n*) > 0 ∨ ∃ i, g_i ≠ 0`),
failing even for the `C^∞` witness `flatLearningStdDev` (`thm_cs_min_flat_nondiff_counterexample`).
By contrast, global monotonicity (`strictAntiOn_nStar_d`, `strictMonoOn_nStar_sigma`,
`strictMonoOn_value_d`, `strictMonoOn_value_sigma`) and the envelope value derivatives in
`thm:cs_value` (`hasDerivAt_valueStar_d_and_pos`, `hasDerivAt_valueStar_sigma_and_pos`) hold under
`IsLearningStdDev` and `IsLocalRegularAt` alone.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2609_37489

/-! ### Stationarity Under `IsLocalRegularAt` and Monotonicity under Assumption 1 -/

/-- Under `IsLocalRegularAt` for `F(θ) = abstractObj ...`, each interior coordinate `nStar θ j`
is the unique global minimizer of its 1D subproblem `φ_j`, satisfies `φ_j'(nStar θ j) = 0`, and
satisfies `0 < d_j θ < d₀`. -/
theorem isLocalRegularAt_abstractObj_deriv_eq_zero {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ → ℝ} {d : ℝ → Fin k → ℝ} {r : ℝ → EuclideanSpace ℝ (Fin m)}
    {h : ℝ → Fin k → ℝ → ℝ → ℝ} {q : ℝ → Fin k → Fin m → ℝ}
    {g : ℝ → Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ : ℝ → Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)}
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj (e θ) (d θ) (r θ) (h θ) (q θ) (g θ)
      (σ θ) x n) X b T θ₀ x₀ nStar)
    (hh : ∀ θ ∈ T, ∀ j, IsLearningStdDev (h θ j))
    (hσ : ∀ θ ∈ T, ∀ j, 0 < σ θ j) (hq : ∀ θ ∈ T, ∀ j i, 0 < q θ j i)
    {θ : ℝ} (hθ : θ ∈ T) (j : Fin k) :
    0 < d θ j ∧
      d θ j < criticalSamplingCost (h θ j) (q θ j) (fun i ↦ g θ j i x₀) (σ θ j) ∧
      deriv (customerSubproblemObj (d θ j) (h θ j) (q θ j) (fun i ↦ g θ j i x₀) (σ θ j))
        (nStar θ j) = 0 := by
  classical
  obtain ⟨hmin, hint⟩ := hreg.2.2 θ hθ
  obtain ⟨_, hmin_N, _, ε, hε, hball⟩ := hmin
  let φ := customerSubproblemObj (d θ j) (h θ j) (q θ j) (fun i ↦ g θ j i x₀) (σ θ j)
  have hloc_1d : IsLocalMin φ (nStar θ j) := by
    have hn_ioo := hint j
    have hioo : ∀ᶠ t in 𝓝 (nStar θ j), t ∈ Set.Ioo 0 b :=
      Ioo_mem_nhds hn_ioo.1 hn_ioo.2
    have hball_nhds : ∀ᶠ t in 𝓝 (nStar θ j), |t - nStar θ j| < ε :=
      Filter.Eventually.mono (Metric.ball_mem_nhds (nStar θ j) hε) fun t ht ↦ by
        simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hev : ∀ᶠ t in 𝓝 (nStar θ j), t ∈ Set.Ioo 0 b ∧ |t - nStar θ j| < ε :=
      hioo.and hball_nhds
    refine hev.mono fun t ht ↦ ?_
    let n' : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Function.update (nStar θ) j t)
    have hn'_N : n' ∈ learningBox k b := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simp [n', ht.1.1.le, ht.1.2.le]
      · simp only [n', Function.update_of_ne hlj]
        exact hmin_N l
    have hn'_ball : n' ∈ Metric.ball (nStar θ) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖n' - nStar θ‖ ^ 2 = |t - nStar θ j| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_eq_single j (fun l _ hlj ↦ ?_)
          (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
        · simp [n', hlj]
        · simp [n', Real.norm_eq_abs]
      have hnorm : ‖n' - nStar θ‖ = |t - nStar θ j| := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (abs_nonneg _)]
      rw [hnorm]; exact ht.2
    have hle := hball n' ⟨hn'_N, hn'_ball⟩
    simp only [abstractObj_eq_sum_customerSubproblemObj] at hle
    have hsum_le : ∑ l : Fin k, customerSubproblemObj (d θ l) (h θ l) (q θ l)
          (fun i ↦ g θ l i x₀) (σ θ l) (nStar θ l) ≤
        ∑ l : Fin k, customerSubproblemObj (d θ l) (h θ l) (q θ l)
          (fun i ↦ g θ l i x₀) (σ θ l) (n' l) := by linarith
    have hdiff_sum := sub_nonneg.2 hsum_le
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j (fun l _ hlj ↦ by simp [n', hlj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hdiff_sum
    simpa [φ, n'] using sub_nonneg.1 hdiff_sum
  have hn_pos : 0 < nStar θ j := (hint j).1
  have hhd := (hasDerivWithinAt_customerSubproblemObj (d θ j) (q θ j)
    (fun i ↦ g θ j i x₀) (hh θ hθ j) (hσ θ hθ j) hn_pos.le).hasDerivAt (Ici_mem_nhds hn_pos)
  have hroot : deriv φ (nStar θ j) = 0 := by
    rw [hhd.deriv]
    exact hloc_1d.hasDerivAt_eq_zero hhd
  have huniq : ∃! t ∈ Set.Ioi (0 : ℝ), deriv φ t = 0 := by
    refine ⟨nStar θ j, ⟨hn_pos, hroot⟩, fun y ⟨hy, hyr⟩ ↦ ?_⟩
    have hmono := (subproblem_strictConvexOn_and_strictMonoOn_derivWithin (d θ j)
      (fun i ↦ g θ j i x₀) (hh θ hθ j) (hσ θ hθ j) (hq θ hθ j)).2
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hy)] at hyr
    have hwithin : derivWithin φ (Set.Ici 0) (nStar θ j) = 0 := by
      rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hn_pos)]
    rcases lt_trichotomy y (nStar θ j) with h1 | rfl | h2
    · exact False.elim ((hmono hy.le hn_pos.le h1).ne (by rw [hyr, hwithin]))
    · rfl
    · exact False.elim ((hmono hn_pos.le hy.le h2).ne (by rw [hwithin, hyr]))
  have hbounds := (subproblem_existsUnique_root_iff (d θ j) (fun i ↦ g θ j i x₀)
    (hh θ hθ j) (hσ θ hθ j) (hq θ hθ j)).1 huniq
  exact ⟨hbounds.1, hbounds.2, hroot⟩

/-- Theorem 1 (`thm:cs_min`) part (i), global strict monotonicity under Assumption 1 alone:
varying sampling cost `d_j` while holding all other parameters fixed strictly decreases
`n*(d_j)_j`. -/
theorem strictAntiOn_nStar_d {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d₀ : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e (Function.update d₀ j θ) r h q g σ x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ : ∀ l, 0 < σ l) (hq : ∀ l i, 0 < q l i) :
    StrictAntiOn (fun θ ↦ nStar θ j) T := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have h1 := (isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) (fun _ _ ↦ hσ)
    (fun _ _ ↦ hq) hθ₁ j).2.2
  have h2 := (isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) (fun _ _ ↦ hσ)
    (fun _ _ ↦ hq) hθ₂ j).2.2
  have hn1 : 0 < nStar θ₁ j := ((hreg.2.2 θ₁ hθ₁).2 j).1
  have hn2 : 0 < nStar θ₂ j := ((hreg.2.2 θ₂ hθ₂).2 j).1
  rw [deriv_customerSubproblemObj_of_pos _ _ _ (hh j) (hσ j) hn1] at h1
  rw [deriv_customerSubproblemObj_of_pos _ _ _ (hh j) (hσ j) hn2] at h2
  simp only [Function.update_self] at h1 h2
  have h0_lt : derivWithin (customerSubproblemObj 0 (h j) (q j) (fun i ↦ g j i x₀) (σ j))
      (Set.Ici 0) (nStar θ₂ j) <
      derivWithin (customerSubproblemObj 0 (h j) (q j) (fun i ↦ g j i x₀) (σ j))
        (Set.Ici 0) (nStar θ₁ j) := by
    rw [(hasDerivWithinAt_customerSubproblemObj 0 (q j) (fun i ↦ g j i x₀) (hh j) (hσ j)
          hn2.le).derivWithin (uniqueDiffOn_Ici 0 _ hn2.le),
      (hasDerivWithinAt_customerSubproblemObj 0 (q j) (fun i ↦ g j i x₀) (hh j) (hσ j)
        hn1.le).derivWithin (uniqueDiffOn_Ici 0 _ hn1.le)]
    linarith
  have hmono := (subproblem_strictConvexOn_and_strictMonoOn_derivWithin 0 (fun i ↦ g j i x₀)
    (hh j) (hσ j) (hq j)).2
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [heq] at h0_lt; exact lt_irrefl _ h0_lt
  · exact lt_asymm h0_lt (hmono hn1.le hn2.le hgt)

/-- Theorem 2 (`thm:cs_value`) for `d_j`, global strict monotonicity under Assumption 1 alone. -/
theorem strictMonoOn_value_d {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d₀ : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e (Function.update d₀ j θ) r h q g σ x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ : ∀ l, 0 < σ l) (hq : ∀ l i, 0 < q l i) :
    StrictMonoOn (fun θ ↦ customerSubproblemObj θ (h j) (q j) (fun i ↦ g j i x₀) (σ j)
      (nStar θ j)) T := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have h1 := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) (fun _ _ ↦ hσ)
    (fun _ _ ↦ hq) hθ₁ j
  have hn1 : 0 < nStar θ₁ j := ((hreg.2.2 θ₁ hθ₁).2 j).1
  have hn2 : 0 < nStar θ₂ j := ((hreg.2.2 θ₂ hθ₂).2 j).1
  simp only [Function.update_self] at h1
  have hmin1 := (subproblem_root_uniqueMin_iff θ₁ (fun i ↦ g j i x₀) (hh j) (hσ j) (hq j) hn1).2
    ⟨h1.1, h1.2.1, h1.2.2⟩
  have hle1 : customerSubproblemObj θ₁ (h j) (q j) (fun i ↦ g j i x₀) (σ j) (nStar θ₁ j) ≤
      customerSubproblemObj θ₁ (h j) (q j) (fun i ↦ g j i x₀) (σ j) (nStar θ₂ j) :=
    hmin1.1 hn2.le
  have hlt2 : customerSubproblemObj θ₁ (h j) (q j) (fun i ↦ g j i x₀) (σ j) (nStar θ₂ j) <
      customerSubproblemObj θ₂ (h j) (q j) (fun i ↦ g j i x₀) (σ j) (nStar θ₂ j) := by
    simp only [customerSubproblemObj_def]
    nlinarith [hn2]
  exact hle1.trans_lt hlt2

/-- Theorem 1 (`thm:cs_min`) part (ii), weak monotonicity under Assumption 1 alone via Topkis's
increasing-differences argument on `s ↦ φ(n₁; s) - φ(n₂; s)`. -/
theorem monotoneOn_nStar_sigma {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ₀ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e d r h q g (Function.update σ₀ j θ) x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ_pos : ∀ θ ∈ T, ∀ l, 0 < Function.update σ₀ j θ l)
    (hq : ∀ l i, 0 < q l i) :
    MonotoneOn (fun θ ↦ nStar θ j) T := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  by_contra! hgt
  have h1 := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
    (fun _ _ ↦ hq) hθ₁ j
  have h2 := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
    (fun _ _ ↦ hq) hθ₂ j
  simp only [Function.update_self] at h1 h2
  have hn1 : 0 < nStar θ₁ j := ((hreg.2.2 θ₁ hθ₁).2 j).1
  have hn2 : 0 < nStar θ₂ j := ((hreg.2.2 θ₂ hθ₂).2 j).1
  have hσ1 : 0 < θ₁ := by simpa [Function.update_self] using hσ_pos θ₁ hθ₁ j
  have hmin1 := (subproblem_root_uniqueMin_iff (d j) (fun i ↦ g j i x₀) (hh j) hσ1 (hq j) hn1).2
    ⟨h1.1, h1.2.1, h1.2.2⟩
  have hσ2 : 0 < θ₂ := by simpa [Function.update_self] using hσ_pos θ₂ hθ₂ j
  have hmin2 := (subproblem_root_uniqueMin_iff (d j) (fun i ↦ g j i x₀) (hh j) hσ2 (hq j) hn2).2
    ⟨h2.1, h2.2.1, h2.2.2⟩
  let diff : ℝ → ℝ := fun s ↦
    customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) s (nStar θ₁ j) -
      customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) s (nStar θ₂ j)
  have hdiff_s : ∀ s ∈ Set.Icc θ₁ θ₂,
      HasDerivAt diff
        (deriv (fun s' ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) s'
            (nStar θ₁ j)) s -
          deriv (fun s' ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) s'
            (nStar θ₂ j)) s) s := fun s hs ↦ by
    have hd1 := hasDerivAt_customerSubproblemObj_sigma (d j) (q j) (fun i ↦ g j i x₀) (hh j)
      (hσ1.trans_le hs.1) hn1.le
    have hd2 := hasDerivAt_customerSubproblemObj_sigma (d j) (q j) (fun i ↦ g j i x₀) (hh j)
      (hσ1.trans_le hs.1) hn2.le
    rw [hd1.deriv, hd2.deriv]
    exact hd1.fun_sub hd2
  have hcont_diff : ContinuousOn diff (Set.Icc θ₁ θ₂) := fun s hs ↦
    (hdiff_s s hs).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope diff _ hlt hcont_diff
    fun s hs ↦ hdiff_s s (Ioo_subset_Icc_self hs)
  have hξ_pos : 0 < ξ := hσ1.trans hξ.1
  have hanti_n : StrictAntiOn
      (fun t ↦ deriv (fun s' ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) s' t)
        ξ)
      (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · exact fun t (ht : 0 < t) ↦
        ((hasDerivWithinAt_derivSigma_n (d j) (q j) (fun i ↦ g j i x₀) (hh j) hξ_pos
          ht.le).hasDerivAt (Ici_mem_nhds ht)).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      have hne := derivWithin_derivSigma_n_neg (d j) (fun i ↦ g j i x₀) (hh j) hξ_pos ht'.le
        (hq j)
      rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht')] at hne
  have hderiv_neg : deriv (fun s' ↦ customerSubproblemObj (d j) (h j) (q j)
        (fun i ↦ g j i x₀) s' (nStar θ₁ j)) ξ -
      deriv (fun s' ↦ customerSubproblemObj (d j) (h j) (q j)
        (fun i ↦ g j i x₀) s' (nStar θ₂ j)) ξ < 0 :=
    sub_neg.2 (hanti_n hn2 hn1 hgt)
  have hdiff_lt : diff θ₂ < diff θ₁ := by
    have hdiv : (diff θ₂ - diff θ₁) / (θ₂ - θ₁) < 0 := hslope ▸ hderiv_neg
    rcases div_neg_iff.1 hdiv with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  have hle_θ₁ : diff θ₁ ≤ 0 := sub_nonpos.2 (hmin1.1 hn2.le)
  have hge_θ₂ : 0 ≤ diff θ₂ := sub_nonneg.2 (hmin2.1 hn1.le)
  linarith

/-- Theorem 2 (`thm:cs_value`) for `σ_j`, global strict monotonicity under Assumption 1 alone. -/
theorem strictMonoOn_value_sigma {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ₀ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e d r h q g (Function.update σ₀ j θ) x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ_pos : ∀ θ ∈ T, ∀ l, 0 < Function.update σ₀ j θ l)
    (hq : ∀ l i, 0 < q l i) :
    StrictMonoOn (fun θ ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) θ
      (nStar θ j)) T := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have h1 := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
    (fun _ _ ↦ hq) hθ₁ j
  simp only [Function.update_self] at h1
  have hn1 : 0 < nStar θ₁ j := ((hreg.2.2 θ₁ hθ₁).2 j).1
  have hn2 : 0 < nStar θ₂ j := ((hreg.2.2 θ₂ hθ₂).2 j).1
  have hσ1 : 0 < θ₁ := by simpa [Function.update_self] using hσ_pos θ₁ hθ₁ j
  have hmin1 := (subproblem_root_uniqueMin_iff (d j) (fun i ↦ g j i x₀) (hh j) hσ1 (hq j) hn1).2
    ⟨h1.1, h1.2.1, h1.2.2⟩
  have hle1 : customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) θ₁ (nStar θ₁ j) ≤
      customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) θ₁ (nStar θ₂ j) :=
    hmin1.1 hn2.le
  have hsmono : StrictMonoOn
      (fun s ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) s (nStar θ₂ j))
      (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · exact fun s (hs : 0 < s) ↦
        (hasDerivAt_customerSubproblemObj_sigma (d j) (q j) (fun i ↦ g j i x₀) (hh j) hs
          hn2.le).continuousAt.continuousWithinAt
    · intro s hs
      have hs' : 0 < s := interior_subset hs
      exact deriv_customerSubproblemObj_sigma_pos (d j) (fun i ↦ g j i x₀) (hh j) hs' hn2.le
        (hq j)
  exact hle1.trans_lt (hsmono hσ1 (hσ1.trans hlt) hlt)

/-! ### Joint `C^2` Mixed-Partial Symmetry Helper -/

private lemma hasDerivAt_fderiv_prod_snd_sigma {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ}
    (q : Fin m → ℝ) (g : Fin m → ℝ) {s₀ n₀ : ℝ} (hh : IsLearningStdDev h)
    (hs₀ : 0 < s₀) (hn₀ : 0 < n₀)
    (hH_c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h p.2 p.1) (s₀, n₀)) :
    HasDerivAt
      (fun s ↦ d + fderiv ℝ (fun p : ℝ × ℝ ↦ h p.2 p.1) (s, n₀) (0, 1) *
        customerSumA h q g s n₀)
      (derivWithin (fun t ↦ deriv (fun s ↦ customerSubproblemObj d h q g s t) s₀)
        (Set.Ici 0) n₀) s₀ := by
  let H : ℝ × ℝ → ℝ := fun p ↦ h p.2 p.1
  let u : ℝ × ℝ := (s₀, n₀)
  have hH_fderiv_c1 : ContDiffAt ℝ 1 (fderiv ℝ H) u := hH_c2.fderiv_right (m := 1) le_rfl
  have hH_diff_u : DifferentiableAt ℝ H u := hH_c2.differentiableAt (by decide)
  have hFDeriv2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) u) u :=
    (hH_fderiv_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : fderiv ℝ (fderiv ℝ H) u (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ H) u (0, 1) (1, 0) :=
    (hH_c2.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hdt_n : HasDerivAt (fun t ↦ fderiv ℝ H (s₀, t) (1, 0))
      (fderiv ℝ (fderiv ℝ H) u (0, 1) (1, 0)) n₀ := by
    have hcomp := (hFDeriv2.comp_hasDerivAt n₀
      (HasDerivAt.prodMk (hasDerivAt_const n₀ s₀) (hasDerivAt_id' n₀))).clm_apply
      (hasDerivAt_const n₀ ((1, 0) : ℝ × ℝ))
    simpa [Function.comp_def, u] using hcomp
  have hev_H_s : ∀ᶠ t in 𝓝 n₀, ContDiffAt ℝ 2 H (s₀, t) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (s₀, t)) n₀ :=
      continuousAt_const.prodMk continuousAt_id
    exact hcont.eventually (hH_c2.eventually (by simp))
  have hev_deriv_s : (fun t ↦ fderiv ℝ H (s₀, t) (1, 0)) =ᶠ[𝓝 n₀]
      fun t ↦ deriv (fun s ↦ h t s) s₀ := by
    refine hev_H_s.mono fun t ht ↦ ?_
    have hd_H := (ht.differentiableAt (by decide)).hasFDerivAt
    have hd_line : HasDerivAt (fun s ↦ h t s) (fderiv ℝ H (s₀, t) (1, 0)) s₀ := by
      simpa [H, Function.comp_def] using
        hd_H.comp_hasDerivAt s₀ (HasDerivAt.prodMk (hasDerivAt_id' s₀) (hasDerivAt_const s₀ t))
    exact hd_line.deriv.symm
  have hmix_eq : fderiv ℝ (fderiv ℝ H) u (1, 0) (0, 1) =
      deriv (fun t ↦ deriv (fun s ↦ h t s) s₀) n₀ := by
    rw [hsymm, ← hdt_n.deriv]
    exact hev_deriv_s.deriv_eq
  have hds_H_n : HasDerivAt (fun s ↦ fderiv ℝ H (s, n₀) (0, 1))
      (deriv (fun t ↦ deriv (fun s ↦ h t s) s₀) n₀) s₀ := by
    have hcomp := (hFDeriv2.comp_hasDerivAt s₀
      (HasDerivAt.prodMk (hasDerivAt_id' s₀) (hasDerivAt_const s₀ n₀))).clm_apply
      (hasDerivAt_const s₀ ((0, 1) : ℝ × ℝ))
    rw [← hmix_eq]
    simpa [Function.comp_def, u] using hcomp
  have hhd_n_eq : fderiv ℝ H u (0, 1) = derivWithin (fun t ↦ h t s₀) (Set.Ici 0) n₀ := by
    have hd_line : HasDerivAt (fun t ↦ h t s₀) (fderiv ℝ H u (0, 1)) n₀ := by
      simpa [H, u, Function.comp_def] using
        hH_diff_u.hasFDerivAt.comp_hasDerivAt n₀
          (HasDerivAt.prodMk (hasDerivAt_const n₀ s₀) (hasDerivAt_id' n₀))
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hn₀), hd_line.deriv]
  have hhd_s := (hh.2.2.2.2.1 n₀ hn₀.le s₀ hs₀).1.hasDerivAt
  have hne : h n₀ s₀ ≠ 0 := (hh.1 s₀ hs₀ n₀ hn₀.le).ne'
  have hA : HasDerivAt (fun s ↦ customerSumA h q g s n₀)
      ((deriv (fun s ↦ h n₀ s) s₀ / h n₀ s₀) * customerSumB h q g s₀ n₀) s₀ := by
    have hterm : ∀ i : Fin m, HasDerivAt (fun s ↦ gaussianPDFReal 0 1 (g i / h n₀ s))
        (gaussianPDFReal 0 1 (g i / h n₀ s₀) * (g i / h n₀ s₀) ^ 2 *
          (deriv (fun s ↦ h n₀ s) s₀ / h n₀ s₀)) s₀ := fun i ↦ by
      have hdiv : HasDerivAt (fun s ↦ g i / h n₀ s)
          (-(g i * deriv (fun s ↦ h n₀ s) s₀) / (h n₀ s₀) ^ 2) s₀ :=
        ((hasDerivAt_const s₀ (g i)).div hhd_s hne).congr_deriv (by ring)
      have hpdf : HasDerivAt (gaussianPDFReal 0 1)
          (-(g i / h n₀ s₀) * gaussianPDFReal 0 1 (g i / h n₀ s₀)) (g i / h n₀ s₀) := by
        simpa [sub_zero, NNReal.coe_one, div_one] using
          TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (g i / h n₀ s₀)
      refine (hpdf.comp s₀ hdiv).congr_deriv ?_
      field_simp [hne]
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
      (hterm i).const_mul (q i)
    change HasDerivAt (fun s ↦ customerSumA h q g s n₀) _ s₀ at hsum
    refine hsum.congr_deriv ?_
    rw [customerSumB_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hprod := (hds_H_n.mul hA).const_add d
  rw [(hasDerivWithinAt_derivSigma_n d q g hh hs₀ hn₀.le).derivWithin
    (uniqueDiffOn_Ici 0 n₀ hn₀.le)]
  refine hprod.congr_deriv ?_
  rw [hhd_n_eq]
  ring

/-- Theorem 1 (`thm:cs_min`) part (ii), global strict monotonicity under Assumption 1 alone:
proved without `C²` via Lebesgue FTC for the everywhere-differentiable monotone curve `s ↦ φ(n; s)`
and Fatou's lemma on difference quotients of `∂_s φ`. -/
theorem strictMonoOn_nStar_sigma {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ₀ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e d r h q g (Function.update σ₀ j θ) x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ_pos : ∀ θ ∈ T, ∀ l, 0 < Function.update σ₀ j θ l)
    (hq : ∀ l i, 0 < q l i) :
    StrictMonoOn (fun θ ↦ nStar θ j) T := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hle := monotoneOn_nStar_sigma j hreg hh hσ_pos hq hθ₁ hθ₂ hlt.le
  rcases lt_or_eq_of_le hle with hlt_n | heq_n
  · exact hlt_n
  exfalso
  dsimp only at heq_n
  set n₀ := nStar θ₁ j
  have hn₀ : 0 < n₀ := ((hreg.2.2 θ₁ hθ₁).2 j).1
  have hσ1 : 0 < θ₁ := by simpa [Function.update_self] using hσ_pos θ₁ hθ₁ j
  have h1 := (isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
    (fun _ _ ↦ hq) hθ₁ j).2.2
  have h2 := (isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
    (fun _ _ ↦ hq) hθ₂ j).2.2
  simp only [Function.update_self] at h1 h2
  rw [← heq_n] at h2
  let φ : ℝ → ℝ → ℝ :=
    fun s t ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) s t
  let ψ : ℝ → ℝ → ℝ := fun t s ↦ deriv (fun s' ↦ φ s' t) s
  have hderiv_s : ∀ t ≥ (0 : ℝ), ∀ s ∈ Set.Icc θ₁ θ₂,
      HasDerivAt (fun s' ↦ φ s' t) (ψ t s) s := fun t ht s hs ↦
    (hasDerivAt_customerSubproblemObj_sigma (d j) (q j) (fun i ↦ g j i x₀) (hh j)
      (hσ1.trans_le hs.1) ht).differentiableAt.hasDerivAt
  have hcont_s : ∀ t ≥ (0 : ℝ), ContinuousOn (fun s' ↦ φ s' t) (Set.Icc θ₁ θ₂) :=
    fun t ht s hs ↦ (hderiv_s t ht s hs).continuousAt.continuousWithinAt
  have hnonneg_s : ∀ t ≥ (0 : ℝ), ∀ s ∈ Set.Ioo θ₁ θ₂, 0 ≤ ψ t s := fun t ht s hs ↦
    (deriv_customerSubproblemObj_sigma_pos (d j) (fun i ↦ g j i x₀) (hh j)
      (hσ1.trans hs.1) ht (hq j)).le
  have hint_eq : ∀ t ≥ (0 : ℝ), ∫ s in θ₁..θ₂, ψ t s = φ θ₂ t - φ θ₁ t := fun t ht ↦
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hlt.le (hcont_s t ht)
      (fun s hs ↦ hderiv_s t ht s (Set.Ioo_subset_Icc_self hs)) (hnonneg_s t ht)
  have hint_on : ∀ t ≥ (0 : ℝ), IntegrableOn (ψ t) (Set.Ioc θ₁ θ₂) := fun t ht ↦
    _root_.intervalIntegral.integrableOn_deriv_of_nonneg (hcont_s t ht)
      (fun s hs ↦ hderiv_s t ht s (Set.Ioo_subset_Icc_self hs)) (hnonneg_s t ht)
  have hanti_n : ∀ s > (0 : ℝ), StrictAntiOn (fun t ↦ ψ t s) (Set.Ioi 0) := fun s hs ↦ by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · exact fun t (ht : 0 < t) ↦
        ((hasDerivWithinAt_derivSigma_n (d j) (q j) (fun i ↦ g j i x₀) (hh j) hs
          ht.le).hasDerivAt (Ici_mem_nhds ht)).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      have hne := derivWithin_derivSigma_n_neg (d j) (fun i ↦ g j i x₀) (hh j) hs ht'.le (hq j)
      rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht')] at hne
  let nseq : ℕ → ℝ := fun p ↦ n₀ + 1 / ((p : ℝ) + 1)
  let f : ℕ → ℝ → ℝ := fun p s ↦ (ψ n₀ s - ψ (nseq p) s) / (nseq p - n₀)
  let u : ℕ → ℝ → ENNReal := fun p s ↦ ENNReal.ofReal (f p s)
  have hstep_pos : ∀ p : ℕ, 0 < nseq p - n₀ := fun p ↦ by
    have : 0 < 1 / ((p : ℝ) + 1) := by positivity
    simpa [nseq] using this
  have hnseq_ge : ∀ p : ℕ, 0 ≤ nseq p := fun p ↦ by
    have := hstep_pos p
    linarith [hn₀]
  have hf_int : ∀ p : ℕ, IntegrableOn (f p) (Set.Ioc θ₁ θ₂) := fun p ↦
    ((hint_on n₀ hn₀.le).sub (hint_on (nseq p) (hnseq_ge p))).div_const (nseq p - n₀)
  have hf_int_val : ∀ p : ℕ,
      ∫ s in Set.Ioc θ₁ θ₂, f p s =
        ((φ θ₁ (nseq p) - φ θ₁ n₀) - (φ θ₂ (nseq p) - φ θ₂ n₀)) / (nseq p - n₀) := fun p ↦ by
    dsimp [f]
    rw [MeasureTheory.integral_div,
      MeasureTheory.integral_sub (hint_on n₀ hn₀.le) (hint_on (nseq p) (hnseq_ge p)),
      ← intervalIntegral.integral_of_le hlt.le, ← intervalIntegral.integral_of_le hlt.le,
      hint_eq n₀ hn₀.le, hint_eq (nseq p) (hnseq_ge p)]
    ring
  have hf_nn : ∀ p : ℕ, ∀ s ∈ Set.Ioc θ₁ θ₂, 0 ≤ f p s := fun p s hs ↦ by
    have hs_pos : 0 < s := hσ1.trans hs.1
    have hlt_n0 : n₀ < nseq p := by linarith [hstep_pos p]
    have hpsi := hanti_n s hs_pos hn₀ (hn₀.trans hlt_n0) hlt_n0
    exact div_nonneg (sub_nonneg.2 hpsi.le) (hstep_pos p).le
  have hf_ae_nn : ∀ p : ℕ, 0 ≤ᵐ[volume.restrict (Set.Ioc θ₁ θ₂)] f p := fun p ↦
    ae_restrict_of_forall_mem measurableSet_Ioc (hf_nn p)
  have hu_meas : ∀ p : ℕ, AEMeasurable (u p) (volume.restrict (Set.Ioc θ₁ θ₂)) := fun p ↦
    (hf_int p).aemeasurable.ennreal_ofReal
  have hu_int : ∀ p : ℕ,
      ∫⁻ s in Set.Ioc θ₁ θ₂, u p s = ENNReal.ofReal (∫ s in Set.Ioc θ₁ θ₂, f p s) := fun p ↦
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hf_int p) (hf_ae_nn p)).symm
  have hnseq_lim : Tendsto nseq atTop (𝓝[≠] n₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun p ↦ (sub_pos.1 (hstep_pos p)).ne'⟩
    have hzero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [nseq] using tendsto_const_nhds.add hzero
  have htend_int : Tendsto (fun p ↦ ∫ s in Set.Ioc θ₁ θ₂, f p s) atTop (𝓝 0) := by
    have hd1 : HasDerivAt (φ θ₁) 0 n₀ := by
      have hd := (hasDerivWithinAt_customerSubproblemObj (d j) (q j) (fun i ↦ g j i x₀) (hh j)
        hσ1 hn₀.le).hasDerivAt (Ici_mem_nhds hn₀)
      have hd' := hd.differentiableAt.hasDerivAt
      rwa [h1] at hd'
    have hd2 : HasDerivAt (φ θ₂) 0 n₀ := by
      have hd := (hasDerivWithinAt_customerSubproblemObj (d j) (q j) (fun i ↦ g j i x₀) (hh j)
        (hσ1.trans hlt) hn₀.le).hasDerivAt (Ici_mem_nhds hn₀)
      have hd' := hd.differentiableAt.hasDerivAt
      rwa [h2] at hd'
    have ht1 : Tendsto (fun p ↦ (φ θ₁ (nseq p) - φ θ₁ n₀) / (nseq p - n₀)) atTop (𝓝 0) :=
      ((hasDerivAt_iff_tendsto_slope.1 hd1).comp hnseq_lim).congr fun p ↦ by
        simp [slope_def_field]
    have ht2 : Tendsto (fun p ↦ (φ θ₂ (nseq p) - φ θ₂ n₀) / (nseq p - n₀)) atTop (𝓝 0) :=
      ((hasDerivAt_iff_tendsto_slope.1 hd2).comp hnseq_lim).congr fun p ↦ by
        simp [slope_def_field]
    have ht12 := ht1.sub ht2
    rw [sub_zero] at ht12
    refine ht12.congr fun p ↦ ?_
    rw [hf_int_val p]
    ring
  have htend_lint : Tendsto (fun p ↦ ∫⁻ s in Set.Ioc θ₁ θ₂, u p s) atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_ofReal htend_int
    simpa [hu_int] using h0
  have hfatou := MeasureTheory.lintegral_liminf_le' (u := atTop)
    (μ := volume.restrict (Set.Ioc θ₁ θ₂)) hu_meas
  rw [htend_lint.liminf_eq] at hfatou
  have hlint_zero : ∫⁻ s in Set.Ioc θ₁ θ₂, liminf (fun p ↦ u p s) atTop = 0 :=
    le_zero_iff.1 hfatou
  have hzero_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc θ₁ θ₂)),
      liminf (fun p ↦ u p s) atTop = 0 :=
    (MeasureTheory.lintegral_eq_zero_iff' (AEMeasurable.liminf hu_meas)).1 hlint_zero
  have : (ae (volume.restrict (Set.Ioc θ₁ θ₂))).NeBot := by
    rw [MeasureTheory.ae_neBot]
    intro hzero
    have hvol := Measure.restrict_apply_univ (Set.Ioc θ₁ θ₂) (μ := volume)
    rw [hzero, FunLike.coe_zero, Pi.zero_apply, Real.volume_Ioc] at hvol
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hlt)).ne' hvol.symm
  obtain ⟨s, hs_mem, hs_zero⟩ := ((ae_restrict_mem measurableSet_Ioc).and hzero_ae).exists
  have hs_pos : 0 < s := hσ1.trans hs_mem.1
  have hderiv_psi : HasDerivAt (fun t ↦ ψ t s)
      (derivWithin (fun t ↦ ψ t s) (Set.Ici 0) n₀) n₀ := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hn₀)]
    exact ((hasDerivWithinAt_derivSigma_n (d j) (q j) (fun i ↦ g j i x₀) (hh j)
      hs_pos hn₀.le).hasDerivAt (Ici_mem_nhds hn₀)).differentiableAt.hasDerivAt
  have hslope_psi : Tendsto (fun p ↦ f p s) atTop
      (𝓝 (-derivWithin (fun t ↦ ψ t s) (Set.Ici 0) n₀)) := by
    have ht_neg := ((hasDerivAt_iff_tendsto_slope.1 hderiv_psi).comp hnseq_lim).neg
    refine ht_neg.congr fun p ↦ ?_
    simp only [Function.comp_def, slope_def_field, f]
    ring
  have hlim_u : Tendsto (fun p ↦ u p s) atTop
      (𝓝 (ENNReal.ofReal (-derivWithin (fun t ↦ ψ t s) (Set.Ici 0) n₀))) :=
    ENNReal.tendsto_ofReal hslope_psi
  rw [hlim_u.liminf_eq] at hs_zero
  have hpos_L : 0 < -derivWithin (fun t ↦ ψ t s) (Set.Ici 0) n₀ :=
    neg_pos.2 (derivWithin_derivSigma_n_neg (d j) (fun i ↦ g j i x₀) (hh j) hs_pos hn₀.le (hq j))
  exact (ENNReal.ofReal_pos.2 hpos_L).ne' hs_zero

/-! ### Exact Implicit-Function Theorems 1 and 2 (`thm:cs_min`, `thm:cs_value`) -/

private lemma continuousAt_nStar_d {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d₀ : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e (Function.update d₀ j θ) r h q g σ x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ : ∀ l, 0 < σ l) (hq : ∀ l i, 0 < q l i) :
    ContinuousAt (fun θ ↦ nStar θ j) θ₀ := by
  have hθ₀ : θ₀ ∈ T := hreg.2.1
  have hn₀ : 0 < nStar θ₀ j := ((hreg.2.2 θ₀ hθ₀).2 j).1
  set ψ₀ := customerSubproblemObj 0 (h j) (q j) (fun i ↦ g j i x₀) (σ j)
  let F_d : ℝ → ℝ := fun n ↦ -deriv ψ₀ n
  have hFd_eq : ∀ θ ∈ T, F_d (nStar θ j) = θ := fun θ hθ ↦ by
    have hroot := (isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) (fun _ _ ↦ hσ)
      (fun _ _ ↦ hq) hθ j).2.2
    have hn_pos : 0 < nStar θ j := ((hreg.2.2 θ hθ).2 j).1
    rw [deriv_customerSubproblemObj_of_pos _ _ _ (hh j) (hσ j) hn_pos] at hroot
    simp only [Function.update_self] at hroot
    dsimp [F_d, ψ₀]
    rw [deriv_customerSubproblemObj_of_pos _ _ _ (hh j) (hσ j) hn_pos]
    linarith
  have hFd_anti : StrictAntiOn F_d (Set.Ioi 0) := by
    have hmono := (subproblem_strictConvexOn_and_strictMonoOn_derivWithin 0 (fun i ↦ g j i x₀)
      (hh j) (hσ j) (hq j)).2
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    dsimp [F_d, ψ₀]
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx),
      ← derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
    exact neg_lt_neg (hmono hx.le hy.le hxy)
  rw [Metric.continuousAt_iff]
  intro ε hε
  set ε' := min (ε / 2) (nStar θ₀ j / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos hn₀)
  have hleft_pos : 0 < nStar θ₀ j - ε' := by linarith [min_le_right (ε / 2) (nStar θ₀ j / 2)]
  have hθ_lo : F_d (nStar θ₀ j + ε') < θ₀ := by
    calc F_d (nStar θ₀ j + ε') < F_d (nStar θ₀ j) :=
          hFd_anti hn₀ (Set.mem_Ioi.2 (by linarith)) (by linarith)
      _ = θ₀ := hFd_eq θ₀ hθ₀
  have hθ_hi : θ₀ < F_d (nStar θ₀ j - ε') := by
    calc θ₀ = F_d (nStar θ₀ j) := (hFd_eq θ₀ hθ₀).symm
      _ < F_d (nStar θ₀ j - ε') :=
          hFd_anti (Set.mem_Ioi.2 hleft_pos) hn₀ (by linarith)
  have hnhds : T ∩ Set.Ioo (F_d (nStar θ₀ j + ε')) (F_d (nStar θ₀ j - ε')) ∈ 𝓝 θ₀ :=
    Filter.inter_mem (hreg.1.mem_nhds hθ₀) (Ioo_mem_nhds hθ_lo hθ_hi)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨δ, hδ, fun {θ} hθ ↦ ?_⟩
  have hmem := hsub hθ
  have hn_pos : 0 < nStar θ j := ((hreg.2.2 θ hmem.1).2 j).1
  have hval := hFd_eq θ hmem.1
  have hlt_lo : nStar θ₀ j - ε' < nStar θ j := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hval; linarith [hmem.2.2]
    · exact (hFd_anti hn_pos (Set.mem_Ioi.2 hleft_pos) hlt).not_ge (by linarith [hmem.2.2])
  have hlt_hi : nStar θ j < nStar θ₀ j + ε' := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hval; linarith [hmem.2.1]
    · exact (hFd_anti (Set.mem_Ioi.2 (by linarith)) hn_pos hlt).not_ge (by linarith [hmem.2.1])
  rw [Real.dist_eq, abs_lt]
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith

/-- Theorem 1 (`thm:cs_min`) part (i), exact implicit derivative formula and sign:
under `IsLocalRegularAt` and `C^2` regularity with `φ''(n*(θ₀)) > 0`, `θ ↦ n*(θ)_j` is
differentiable at `θ₀` with `deriv n* θ₀ = -(φ''(n*(θ₀)))⁻¹ < 0`. -/
theorem hasDerivAt_nStar_d_and_neg {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d₀ : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e (Function.update d₀ j θ) r h q g σ x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ : ∀ l, 0 < σ l) (hq : ∀ l i, 0 < q l i)
    (hh_c2 : ContDiffAt ℝ 2 (fun t ↦ h j t (σ j)) (nStar θ₀ j))
    (hpos2 : 0 < deriv (fun t ↦ deriv (fun s ↦ h j s (σ j)) t) (nStar θ₀ j) ∨
      ∃ i, g j i x₀ ≠ 0) :
    let φ₀ := customerSubproblemObj θ₀ (h j) (q j) (fun i ↦ g j i x₀) (σ j)
    HasDerivAt (fun θ ↦ nStar θ j) (-(deriv (deriv φ₀) (nStar θ₀ j))⁻¹) θ₀ ∧
      deriv (fun θ ↦ nStar θ j) θ₀ < 0 := by
  intro φ₀
  have hθ₀ : θ₀ ∈ T := hreg.2.1
  have hn₀ : 0 < nStar θ₀ j := ((hreg.2.2 θ₀ hθ₀).2 j).1
  have hbase := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) (fun _ _ ↦ hσ)
    (fun _ _ ↦ hq) hθ₀ j
  simp only [Function.update_self] at hbase
  have hqg := subproblem_root_min_quadraticGrowth (d := θ₀) (fun i ↦ g j i x₀) (hh j) (hσ j)
    (hq j) hn₀ hbase.2.2 hh_c2 hpos2
  set ψ₀ := customerSubproblemObj 0 (h j) (q j) (fun i ↦ g j i x₀) (σ j)
  let F_d : ℝ → ℝ := fun n ↦ -deriv ψ₀ n
  have hFd_deriv : HasDerivAt F_d (-deriv (deriv φ₀) (nStar θ₀ j)) (nStar θ₀ j) := by
    have hcd1 : ContDiffAt ℝ 1 (fun t ↦ deriv (fun s ↦ h j s (σ j)) t) (nStar θ₀ j) :=
      hh_c2.derivWithin (m := 1) (n := 2) le_rfl
    have hh2_diff : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ h j s (σ j)) t) (nStar θ₀ j) :=
      hcd1.differentiableAt one_ne_zero
    have hhd_ψ := hasDerivAt_deriv_customerSubproblemObj 0 (q j) (fun i ↦ g j i x₀) (hh j) (hσ j)
      hn₀ hh2_diff
    have hhd_φ := hasDerivAt_deriv_customerSubproblemObj θ₀ (q j) (fun i ↦ g j i x₀) (hh j) (hσ j)
      hn₀ hh2_diff
    have heq_d2 : deriv (deriv ψ₀) (nStar θ₀ j) = deriv (deriv φ₀) (nStar θ₀ j) := by
      rw [hhd_ψ.deriv, hhd_φ.deriv]
    rw [← heq_d2, hhd_ψ.deriv]
    exact hhd_ψ.fun_neg
  have hFd_eq : ∀ θ ∈ T, F_d (nStar θ j) = θ := fun θ hθ ↦ by
    have hroot := (isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) (fun _ _ ↦ hσ)
      (fun _ _ ↦ hq) hθ j).2.2
    have hn_pos : 0 < nStar θ j := ((hreg.2.2 θ hθ).2 j).1
    rw [deriv_customerSubproblemObj_of_pos _ _ _ (hh j) (hσ j) hn_pos] at hroot
    simp only [Function.update_self] at hroot
    dsimp [F_d, ψ₀]
    rw [deriv_customerSubproblemObj_of_pos _ _ _ (hh j) (hσ j) hn_pos]
    linarith
  have hcont_n : ContinuousAt (fun θ ↦ nStar θ j) θ₀ := continuousAt_nStar_d j hreg hh hσ hq
  have hderiv_ne : -deriv (deriv φ₀) (nStar θ₀ j) ≠ 0 := (neg_neg_iff_pos.2 hqg.1).ne
  have hinv := HasDerivAt.of_local_left_inverse hcont_n hFd_deriv hderiv_ne
    (Filter.Eventually.mono (hreg.1.mem_nhds hθ₀) hFd_eq)
  have hinv_eq : (-deriv (deriv φ₀) (nStar θ₀ j))⁻¹ = -(deriv (deriv φ₀) (nStar θ₀ j))⁻¹ := by
    ring
  rw [hinv_eq] at hinv
  refine ⟨hinv, ?_⟩
  rw [hinv.deriv]
  exact neg_neg_iff_pos.2 (inv_pos.2 hqg.1)

/-- Theorem 2 (`thm:cs_value`) for `d_j`, exact derivative formula and strict positivity under
`IsLearningStdDev` alone: `deriv V* θ₀ = nStar θ₀ j > 0` (via the envelope squeeze and
continuity of `d ↦ nStar d j`). -/
theorem hasDerivAt_valueStar_d_and_pos {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d₀ : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e (Function.update d₀ j θ) r h q g σ x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ : ∀ l, 0 < σ l) (hq : ∀ l i, 0 < q l i) :
    HasDerivAt (fun θ ↦ customerSubproblemObj θ (h j) (q j) (fun i ↦ g j i x₀) (σ j)
        (nStar θ j)) (nStar θ₀ j) θ₀ ∧
      0 < deriv (fun θ ↦ customerSubproblemObj θ (h j) (q j) (fun i ↦ g j i x₀) (σ j)
        (nStar θ j)) θ₀ := by
  have hθ₀ : θ₀ ∈ T := hreg.2.1
  have hn₀ : 0 < nStar θ₀ j := ((hreg.2.2 θ₀ hθ₀).2 j).1
  have hcont_n := continuousAt_nStar_d j hreg hh hσ hq
  let φ : ℝ → ℝ → ℝ :=
    fun θ n ↦ customerSubproblemObj θ (h j) (q j) (fun i ↦ g j i x₀) (σ j) n
  let V : ℝ → ℝ := fun θ ↦ φ θ (nStar θ j)
  have hmin_at : ∀ θ ∈ T, IsMinOn (φ θ) (Set.Ici 0) (nStar θ j) := fun θ hθ ↦ by
    have hbase := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) (fun _ _ ↦ hσ)
      (fun _ _ ↦ hq) hθ j
    simp only [Function.update_self] at hbase
    exact ((subproblem_root_uniqueMin_iff θ (fun i ↦ g j i x₀) (hh j) (hσ j) (hq j)
      ((hreg.2.2 θ hθ).2 j).1).2 ⟨hbase.1, hbase.2.1, hbase.2.2⟩).1
  have hsand : ∀ θ ∈ T, θ ≠ θ₀ →
      min (nStar θ j) (nStar θ₀ j) ≤ slope V θ₀ θ ∧
        slope V θ₀ θ ≤ max (nStar θ j) (nStar θ₀ j) := by
    intro θ hθ hne
    have hn_pos : 0 < nStar θ j := ((hreg.2.2 θ hθ).2 j).1
    have hle_θ : φ θ (nStar θ j) ≤ φ θ (nStar θ₀ j) := hmin_at θ hθ hn₀.le
    have hle_0 : φ θ₀ (nStar θ₀ j) ≤ φ θ₀ (nStar θ j) := hmin_at θ₀ hθ₀ hn_pos.le
    have hdiff_0 : φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j) = (θ - θ₀) * nStar θ₀ j := by
      simp only [φ, customerSubproblemObj_def]
      ring
    have hdiff_θ : φ θ (nStar θ j) - φ θ₀ (nStar θ j) = (θ - θ₀) * nStar θ j := by
      simp only [φ, customerSubproblemObj_def]
      ring
    have hlo : (θ - θ₀) * nStar θ j ≤ V θ - V θ₀ := by
      dsimp [V]
      linarith
    have hhi : V θ - V θ₀ ≤ (θ - θ₀) * nStar θ₀ j := by
      dsimp [V]
      linarith
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hden : θ - θ₀ < 0 := sub_neg.2 hlt
      have h1 : nStar θ₀ j ≤ (V θ - V θ₀) / (θ - θ₀) := by
        rw [le_div_iff_of_neg hden]
        linarith
      have h2 : (V θ - V θ₀) / (θ - θ₀) ≤ nStar θ j := by
        rw [div_le_iff_of_neg hden]
        linarith
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
    · have hden : 0 < θ - θ₀ := sub_pos.2 hgt
      have h1 : nStar θ j ≤ (V θ - V θ₀) / (θ - θ₀) := by
        rw [le_div_iff₀ hden]
        linarith
      have h2 : (V θ - V θ₀) / (θ - θ₀) ≤ nStar θ₀ j := by
        rw [div_le_iff₀ hden]
        linarith
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  have hev_lo : ∀ᶠ θ in 𝓝[≠] θ₀, min (nStar θ j) (nStar θ₀ j) ≤ slope V θ₀ θ := by
    have hmem : T \ {θ₀} ∈ 𝓝[≠] θ₀ :=
      Filter.mem_of_superset (inter_mem_nhdsWithin {θ₀}ᶜ (hreg.1.mem_nhds hθ₀)) fun _ h ↦
        ⟨h.2, h.1⟩
    exact Filter.Eventually.mono hmem fun θ ⟨hθ, hne⟩ ↦ (hsand θ hθ hne).1
  have hev_hi : ∀ᶠ θ in 𝓝[≠] θ₀, slope V θ₀ θ ≤ max (nStar θ j) (nStar θ₀ j) := by
    have hmem : T \ {θ₀} ∈ 𝓝[≠] θ₀ :=
      Filter.mem_of_superset (inter_mem_nhdsWithin {θ₀}ᶜ (hreg.1.mem_nhds hθ₀)) fun _ h ↦
        ⟨h.2, h.1⟩
    exact Filter.Eventually.mono hmem fun θ ⟨hθ, hne⟩ ↦ (hsand θ hθ hne).2
  have hmin_t : Tendsto (fun θ ↦ min (nStar θ j) (nStar θ₀ j)) (𝓝[≠] θ₀) (𝓝 (nStar θ₀ j)) := by
    have hc : Tendsto (fun θ ↦ min (nStar θ j) (nStar θ₀ j)) (𝓝 θ₀)
        (𝓝 (min (nStar θ₀ j) (nStar θ₀ j))) := hcont_n.tendsto.min tendsto_const_nhds
    simpa only [min_self] using hc.mono_left nhdsWithin_le_nhds
  have hmax_t : Tendsto (fun θ ↦ max (nStar θ j) (nStar θ₀ j)) (𝓝[≠] θ₀) (𝓝 (nStar θ₀ j)) := by
    have hc : Tendsto (fun θ ↦ max (nStar θ j) (nStar θ₀ j)) (𝓝 θ₀)
        (𝓝 (max (nStar θ₀ j) (nStar θ₀ j))) := hcont_n.tendsto.max tendsto_const_nhds
    simpa only [max_self] using hc.mono_left nhdsWithin_le_nhds
  have hderiv_V : HasDerivAt V (nStar θ₀ j) θ₀ :=
    hasDerivAt_iff_tendsto_slope.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin_t hmax_t
      hev_lo hev_hi)
  exact ⟨hderiv_V, by rw [hderiv_V.deriv]; exact hn₀⟩

private lemma continuousAt_nStar_sigma {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ₀ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e d r h q g (Function.update σ₀ j θ) x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ_pos : ∀ θ ∈ T, ∀ l, 0 < Function.update σ₀ j θ l)
    (hq : ∀ l i, 0 < q l i) :
    ContinuousAt (fun θ ↦ nStar θ j) θ₀ := by
  have hθ₀ : θ₀ ∈ T := hreg.2.1
  have hσ₀ : 0 < θ₀ := by simpa [Function.update_self] using hσ_pos θ₀ hθ₀ j
  have hn₀ : 0 < nStar θ₀ j := ((hreg.2.2 θ₀ hθ₀).2 j).1
  let φ : ℝ → ℝ → ℝ :=
    fun s t ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) s t
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hreg.1.mem_nhds hθ₀) (Ioi_mem_nhds hσ₀))
  have hmono := monotoneOn_nStar_sigma j hreg hh hσ_pos hq
  have hmem_IooL : ∀ θ ∈ Set.Ioo (θ₀ - δ / 2) θ₀, θ ∈ T := fun θ hθ ↦
    (hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2])).1
  have hmem_IooR : ∀ θ ∈ Set.Ioo θ₀ (θ₀ + δ / 2), θ ∈ T := fun θ hθ ↦
    (hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2])).1
  have hmono_IooL : MonotoneOn (fun θ ↦ nStar θ j) (Set.Ioo (θ₀ - δ / 2) θ₀) :=
    hmono.mono hmem_IooL
  have hmono_IooR : MonotoneOn (fun θ ↦ nStar θ j) (Set.Ioo θ₀ (θ₀ + δ / 2)) :=
    hmono.mono hmem_IooR
  have hneL : (Set.Ioo (θ₀ - δ / 2) θ₀).Nonempty := ⟨θ₀ - δ / 4, by linarith, by linarith⟩
  have hneR : (Set.Ioo θ₀ (θ₀ + δ / 2)).Nonempty := ⟨θ₀ + δ / 4, by linarith, by linarith⟩
  have hbddL : BddAbove ((fun θ ↦ nStar θ j) '' Set.Ioo (θ₀ - δ / 2) θ₀) :=
    ⟨b, by
      rintro _ ⟨θ, hθ, rfl⟩
      exact ((hreg.2.2 θ (hmem_IooL θ hθ)).2 j).2.le⟩
  have hbddR : BddBelow ((fun θ ↦ nStar θ j) '' Set.Ioo θ₀ (θ₀ + δ / 2)) :=
    ⟨0, by
      rintro _ ⟨θ, hθ, rfl⟩
      exact ((hreg.2.2 θ (hmem_IooR θ hθ)).2 j).1.le⟩
  set L_minus := sSup ((fun θ ↦ nStar θ j) '' Set.Ioo (θ₀ - δ / 2) θ₀)
  set L_plus := sInf ((fun θ ↦ nStar θ j) '' Set.Ioo θ₀ (θ₀ + δ / 2))
  have htendL : Tendsto (fun θ ↦ nStar θ j) (𝓝[<] θ₀) (𝓝 L_minus) :=
    hmono_IooL.tendsto_nhdsWithin_Ioo_left hneL hbddL
  have htendR : Tendsto (fun θ ↦ nStar θ j) (𝓝[>] θ₀) (𝓝 L_plus) :=
    hmono_IooR.tendsto_nhdsWithin_Ioo_right hneR hbddR
  have hL_pos : 0 < L_minus := by
    have hθ_mem := hmem_IooL (θ₀ - δ / 4) ⟨by linarith, by linarith⟩
    have h1 : 0 < nStar (θ₀ - δ / 4) j := ((hreg.2.2 (θ₀ - δ / 4) hθ_mem).2 j).1
    exact h1.trans_le (le_csSup hbddL ⟨θ₀ - δ / 4, ⟨by linarith, by linarith⟩, rfl⟩)
  have hL_le : L_minus ≤ nStar θ₀ j := csSup_le (hneL.image _) (by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmono (hmem_IooL θ hθ) hθ₀ hθ.2.le)
  have hR_ge : nStar θ₀ j ≤ L_plus := le_csInf (hneR.image _) (by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmono hθ₀ (hmem_IooR θ hθ) hθ.1.le)
  have hbase₀ := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
    (fun _ _ ↦ hq) hθ₀ j
  simp only [Function.update_self] at hbase₀
  have hmin₀ := (subproblem_root_uniqueMin_iff (d j) (fun i ↦ g j i x₀) (hh j) hσ₀ (hq j) hn₀).2
    ⟨hbase₀.1, hbase₀.2.1, hbase₀.2.2⟩
  have hL_eq : L_minus = nStar θ₀ j := by
    have hle_pt : ∀ θ ∈ Set.Ioo (θ₀ - δ / 2) θ₀, φ θ L_minus ≤ φ θ (nStar θ₀ j) := fun θ hθ ↦ by
      have hθT := hmem_IooL θ hθ
      have hθ_pos : 0 < θ := by simpa [Function.update_self] using hσ_pos θ hθT j
      have hnθ_pos : 0 < nStar θ j := ((hreg.2.2 θ hθT).2 j).1
      have hbaseθ := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
        (fun _ _ ↦ hq) hθT j
      simp only [Function.update_self] at hbaseθ
      have hmono_φ := (subproblem_anti_and_mono_at_root (d j) (fun i ↦ g j i x₀) (hh j) hθ_pos
        (hq j) hnθ_pos hbaseθ.2.2).2
      have hn_le_L : nStar θ j ≤ L_minus := le_csSup hbddL ⟨θ, hθ, rfl⟩
      rcases eq_or_lt_of_le hL_le with hEq | hLt
      · rw [hEq]
      · exact (hmono_φ hn_le_L (hn_le_L.trans hLt.le) hLt).le
    have hcL : Tendsto (fun θ ↦ φ θ L_minus) (𝓝[<] θ₀) (𝓝 (φ θ₀ L_minus)) :=
      (hasDerivAt_customerSubproblemObj_sigma (d j) (q j) (fun i ↦ g j i x₀) (hh j) hσ₀
        hL_pos.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hc0 : Tendsto (fun θ ↦ φ θ (nStar θ₀ j)) (𝓝[<] θ₀) (𝓝 (φ θ₀ (nStar θ₀ j))) :=
      (hasDerivAt_customerSubproblemObj_sigma (d j) (q j) (fun i ↦ g j i x₀) (hh j) hσ₀
        hn₀.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle0 : φ θ₀ L_minus ≤ φ θ₀ (nStar θ₀ j) := le_of_tendsto_of_tendsto hcL hc0
      (Filter.Eventually.mono (Ioo_mem_nhdsLT (by linarith : θ₀ - δ / 2 < θ₀)) hle_pt)
    have hge0 : φ θ₀ (nStar θ₀ j) ≤ φ θ₀ L_minus := hmin₀.1 hL_pos.le
    exact hmin₀.2 L_minus hL_pos.le (le_antisymm hge0 hle0)
  have hR_eq : L_plus = nStar θ₀ j := by
    have hle_pt : ∀ θ ∈ Set.Ioo θ₀ (θ₀ + δ / 2), φ θ L_plus ≤ φ θ (nStar θ₀ j) := fun θ hθ ↦ by
      have hθT := hmem_IooR θ hθ
      have hθ_pos : 0 < θ := by simpa [Function.update_self] using hσ_pos θ hθT j
      have hnθ_pos : 0 < nStar θ j := ((hreg.2.2 θ hθT).2 j).1
      have hbaseθ := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
        (fun _ _ ↦ hq) hθT j
      simp only [Function.update_self] at hbaseθ
      have hanti_φ := (subproblem_anti_and_mono_at_root (d j) (fun i ↦ g j i x₀) (hh j) hθ_pos
        (hq j) hnθ_pos hbaseθ.2.2).1
      have hR_le_n : L_plus ≤ nStar θ j := csInf_le hbddR ⟨θ, hθ, rfl⟩
      rcases eq_or_lt_of_le hR_ge with hEq | hLt
      · rw [← hEq]
      · exact (hanti_φ ⟨hn₀.le, hLt.le.trans hR_le_n⟩ ⟨hn₀.le.trans hLt.le, hR_le_n⟩ hLt).le
    have hcR : Tendsto (fun θ ↦ φ θ L_plus) (𝓝[>] θ₀) (𝓝 (φ θ₀ L_plus)) :=
      (hasDerivAt_customerSubproblemObj_sigma (d j) (q j) (fun i ↦ g j i x₀) (hh j) hσ₀
        (hn₀.le.trans hR_ge)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hc0 : Tendsto (fun θ ↦ φ θ (nStar θ₀ j)) (𝓝[>] θ₀) (𝓝 (φ θ₀ (nStar θ₀ j))) :=
      (hasDerivAt_customerSubproblemObj_sigma (d j) (q j) (fun i ↦ g j i x₀) (hh j) hσ₀
        hn₀.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle0 : φ θ₀ L_plus ≤ φ θ₀ (nStar θ₀ j) := le_of_tendsto_of_tendsto hcR hc0
      (Filter.Eventually.mono (Ioo_mem_nhdsGT (by linarith : θ₀ < θ₀ + δ / 2)) hle_pt)
    have hge0 : φ θ₀ (nStar θ₀ j) ≤ φ θ₀ L_plus := hmin₀.1 (hn₀.le.trans hR_ge)
    exact hmin₀.2 L_plus (hn₀.le.trans hR_ge) (le_antisymm hge0 hle0)
  rw [hL_eq] at htendL
  rw [hR_eq] at htendR
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hL_ev : ∀ᶠ θ in 𝓝 θ₀, θ < θ₀ → dist (nStar θ j) (nStar θ₀ j) < ε :=
    eventually_nhdsWithin_iff.1 (htendL (Metric.ball_mem_nhds (nStar θ₀ j) hε))
  have hR_ev : ∀ᶠ θ in 𝓝 θ₀, θ₀ < θ → dist (nStar θ j) (nStar θ₀ j) < ε :=
    eventually_nhdsWithin_iff.1 (htendR (Metric.ball_mem_nhds (nStar θ₀ j) hε))
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.1 (hL_ev.and hR_ev)
  refine ⟨ρ, hρ, fun {θ} hθ ↦ ?_⟩
  rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
  · exact (hρ_sub hθ).1 hlt
  · simp [hε]
  · exact (hρ_sub hθ).2 hgt

/-- Theorem 1 (`thm:cs_min`) part (ii), exact implicit derivative formula and sign:
under `IsLocalRegularAt`, local `C^2` regularity of `h(n, σ)` at `(θ₀, nStar θ₀ j)`, and
`φ''(n*(θ₀)) > 0`, `θ ↦ n*(θ)_j` is differentiable at `θ₀` with
`deriv n* θ₀ = -(∂²φ/(∂n ∂σ)) / φ''(n*) > 0`. -/
theorem hasDerivAt_nStar_sigma_and_pos {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ₀ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e d r h q g (Function.update σ₀ j θ) x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ_pos : ∀ θ ∈ T, ∀ l, 0 < Function.update σ₀ j θ l)
    (hq : ∀ l i, 0 < q l i)
    (hH_c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ h j p.2 p.1) (θ₀, nStar θ₀ j))
    (hpos2 : 0 < deriv (fun t ↦ deriv (fun s ↦ h j s θ₀) t) (nStar θ₀ j) ∨
      ∃ i, g j i x₀ ≠ 0) :
    let φ₀ := customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) θ₀
    HasDerivAt (fun θ ↦ nStar θ j)
        (-(derivWithin (fun t ↦ deriv (fun s ↦ customerSubproblemObj (d j) (h j) (q j)
          (fun i ↦ g j i x₀) s t) θ₀) (Set.Ici 0) (nStar θ₀ j) /
          deriv (deriv φ₀) (nStar θ₀ j))) θ₀ ∧
      0 < deriv (fun θ ↦ nStar θ j) θ₀ := by
  intro φ₀
  have hθ₀ : θ₀ ∈ T := hreg.2.1
  have hσ₀ : 0 < θ₀ := by simpa [Function.update_self] using hσ_pos θ₀ hθ₀ j
  have hn₀_ioo := (hreg.2.2 θ₀ hθ₀).2 j
  have hn₀ : 0 < nStar θ₀ j := hn₀_ioo.1
  have hbase := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
    (fun _ _ ↦ hq) hθ₀ j
  simp only [Function.update_self] at hbase
  have hh_c2_n : ContDiffAt ℝ 2 (fun t ↦ h j t θ₀) (nStar θ₀ j) :=
    hH_c2.comp (nStar θ₀ j) (contDiffAt_const.prodMk contDiffAt_id)
  have hqg := subproblem_root_min_quadraticGrowth (d := d j) (fun i ↦ g j i x₀) (hh j) hσ₀
    (hq j) hn₀ hbase.2.2 hh_c2_n hpos2
  let H : ℝ × ℝ → ℝ := fun p ↦ h j p.2 p.1
  let G : ℝ × ℝ → ℝ := fun p ↦ d j +
    fderiv ℝ H p (0, 1) * customerSumA (h j) (q j) (fun i ↦ g j i x₀) p.1 p.2
  have hG_c1_u : ContDiffAt ℝ 1 G (θ₀, nStar θ₀ j) := by
    have hcd_d1 : ContDiffAt ℝ 1 (fun q' ↦ fderiv ℝ H q' (0, 1)) (θ₀, nStar θ₀ j) :=
      (hH_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
    have hcd_H1 : ContDiffAt ℝ 1 H (θ₀, nStar θ₀ j) := hH_c2.of_le one_le_two
    have hgauss_c1 : ContDiff ℝ 1 (gaussianPDFReal 0 1) := by
      rw [show gaussianPDFReal 0 1 =
          fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) from
            funext TauCeti.Probability.gaussianPDFReal_zero_one]
      fun_prop
    have hA_c1 : ContDiffAt ℝ 1 (fun q' : ℝ × ℝ ↦ customerSumA (h j) (q j)
        (fun i ↦ g j i x₀) q'.1 q'.2) (θ₀, nStar θ₀ j) := by
      change ContDiffAt ℝ 1 (fun q' : ℝ × ℝ ↦ ∑ i : Fin m,
        q j i * gaussianPDFReal 0 1 (g j i x₀ / H q')) (θ₀, nStar θ₀ j)
      refine ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ?_
      refine hgauss_c1.contDiffAt.comp _ ?_
      exact contDiffAt_const.div hcd_H1 (hh j |>.1 θ₀ hσ₀ (nStar θ₀ j) hn₀.le).ne'
    exact contDiffAt_const.add (hcd_d1.mul hA_c1)
  have hG_eq_at : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → ContDiffAt ℝ 2 H p →
      G p = deriv (customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) p.1) p.2 := by
    intro p hp1 hp2 hcd
    have hline : HasDerivAt (fun t ↦ h j t p.1) (fderiv ℝ H p (0, 1)) p.2 := by
      simpa [H, Function.comp_def] using
        (hcd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt p.2
          (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))
    rw [deriv_customerSubproblemObj_of_pos _ _ _ (hh j) hp1 hp2,
      derivWithin_of_mem_nhds (Ici_mem_nhds hp2), hline.deriv]
  have hGu_eq : G (θ₀, nStar θ₀ j) = 0 := by
    rw [hG_eq_at (θ₀, nStar θ₀ j) hσ₀ hn₀ hH_c2]
    exact hbase.2.2
  have hG_diff_u : DifferentiableAt ℝ G (θ₀, nStar θ₀ j) := hG_c1_u.differentiableAt one_ne_zero
  have hG_snd : fderiv ℝ G (θ₀, nStar θ₀ j) (0, 1) = deriv (deriv φ₀) (nStar θ₀ j) := by
    have ht : HasDerivAt (fun t ↦ G (θ₀, t)) (fderiv ℝ G (θ₀, nStar θ₀ j) (0, 1)) (nStar θ₀ j) := by
      simpa [Function.comp_def] using
        hG_diff_u.hasFDerivAt.comp_hasDerivAt (nStar θ₀ j)
          (HasDerivAt.prodMk (hasDerivAt_const (nStar θ₀ j) θ₀) (hasDerivAt_id' (nStar θ₀ j)))
    have hev_c2 : ∀ᶠ t in 𝓝 (nStar θ₀ j), ContDiffAt ℝ 2 H (θ₀, t) :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hH_c2.eventually (by simp))
    have hev : (fun t ↦ G (θ₀, t)) =ᶠ[𝓝 (nStar θ₀ j)] deriv φ₀ := by
      filter_upwards [eventually_gt_nhds hn₀, hev_c2] with t ht hct
      exact hG_eq_at (θ₀, t) hσ₀ ht hct
    rw [← ht.deriv]
    exact hev.deriv_eq
  have hG_fst : fderiv ℝ G (θ₀, nStar θ₀ j) (1, 0) =
      derivWithin (fun t ↦ deriv (fun s ↦ customerSubproblemObj (d j) (h j) (q j)
        (fun i ↦ g j i x₀) s t) θ₀) (Set.Ici 0) (nStar θ₀ j) := by
    have hs : HasDerivAt (fun s ↦ G (s, nStar θ₀ j))
        (fderiv ℝ G (θ₀, nStar θ₀ j) (1, 0)) θ₀ := by
      simpa [Function.comp_def] using
        hG_diff_u.hasFDerivAt.comp_hasDerivAt θ₀
          (HasDerivAt.prodMk (hasDerivAt_id' θ₀) (hasDerivAt_const θ₀ (nStar θ₀ j)))
    have hs2 := hasDerivAt_fderiv_prod_snd_sigma (d j) (q j) (fun i ↦ g j i x₀) (hh j)
      hσ₀ hn₀ hH_c2
    exact hs.unique hs2
  let L₂ : ℝ →L[ℝ] ℝ := fderiv ℝ G (θ₀, nStar θ₀ j) ∘L .inr ℝ ℝ ℝ
  let c₂ : ℝ := fderiv ℝ G (θ₀, nStar θ₀ j) (0, 1)
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; rw [hG_snd]; exact hqg.1
  let L₂inv : ℝ →L[ℝ] ℝ := c₂⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hL₂_inv1 : L₂ ∘L L₂inv = ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [L₂, L₂inv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [show (0, c₂⁻¹ * x) = (c₂⁻¹ * x) • ((0, 1) : ℝ × ℝ) by ext <;> simp,
      map_smul, smul_eq_mul]
    change (c₂⁻¹ * x) * c₂ = x
    field_simp [hc₂_pos.ne']
  have hL₂_inv2 : L₂inv ∘L L₂ = ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [L₂, L₂inv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [show (0, x) = x • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_smul, smul_eq_mul]
    change c₂⁻¹ * (x * c₂) = x
    field_simp [hc₂_pos.ne']
  have hif₂ : L₂.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hL₂_inv1 hL₂_inv2
  have hL₂inv_eq : L₂.inverse = L₂inv := ContinuousLinearMap.inverse_eq hL₂_inv1 hL₂_inv2
  have hcont_n : ContinuousAt (fun θ ↦ nStar θ j) θ₀ :=
    continuousAt_nStar_sigma j hreg hh hσ_pos hq
  set ψ_imp := hG_c1_u.implicitFunction one_ne_zero hif₂
  have hev_iff := hG_c1_u.eventually_apply_eq_iff_implicitFunction one_ne_zero hif₂
  have hev_eq : ψ_imp =ᶠ[𝓝 θ₀] fun θ ↦ nStar θ j := by
    have htend_pair : Tendsto (fun θ ↦ (θ, nStar θ j)) (𝓝 θ₀) (𝓝 (θ₀, nStar θ₀ j)) :=
      tendsto_id.prodMk_nhds hcont_n.tendsto
    have hev_c2 : ∀ᶠ θ in 𝓝 θ₀, ContDiffAt ℝ 2 H (θ, nStar θ j) :=
      htend_pair.eventually (hH_c2.eventually (by simp))
    have hev_G : ∀ᶠ θ in 𝓝 θ₀, G (θ, nStar θ j) = G (θ₀, nStar θ₀ j) := by
      filter_upwards [Filter.inter_mem (hreg.1.mem_nhds hθ₀) (Ioi_mem_nhds hσ₀), hev_c2] with
        θ hθ hct
      have hroot := (isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
        (fun _ _ ↦ hq) hθ.1 j).2.2
      simp only [Function.update_self] at hroot
      rw [hG_eq_at (θ, nStar θ j) hθ.2 ((hreg.2.2 θ hθ.1).2 j).1 hct, hGu_eq]
      exact hroot
    filter_upwards [htend_pair.eventually hev_iff, hev_G] with θ hiff hG0
    exact (hiff.1 hG0)
  have hstrict := hG_c1_u.hasStrictFDerivAt_implicitFunction one_ne_zero hif₂
  have hderiv_imp : HasDerivAt ψ_imp
      (-(derivWithin (fun t ↦ deriv (fun s ↦ customerSubproblemObj (d j) (h j) (q j)
        (fun i ↦ g j i x₀) s t) θ₀) (Set.Ici 0) (nStar θ₀ j) /
        deriv (deriv φ₀) (nStar θ₀ j))) θ₀ := by
    have hd := hstrict.hasFDerivAt.hasDerivAt
    refine hd.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.inl_apply, hG_fst]
    change -L₂.inverse _ = _
    rw [hL₂inv_eq]
    simp only [L₂inv, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, c₂, hG_snd]
    ring
  have hderiv_n : HasDerivAt (fun θ ↦ nStar θ j)
      (-(derivWithin (fun t ↦ deriv (fun s ↦ customerSubproblemObj (d j) (h j) (q j)
        (fun i ↦ g j i x₀) s t) θ₀) (Set.Ici 0) (nStar θ₀ j) /
        deriv (deriv φ₀) (nStar θ₀ j))) θ₀ :=
    hderiv_imp.congr_of_eventuallyEq hev_eq.symm
  refine ⟨hderiv_n, ?_⟩
  rw [hderiv_n.deriv]
  have hmix_neg := derivWithin_derivSigma_n_neg (d j) (fun i ↦ g j i x₀) (hh j) hσ₀ hn₀.le (hq j)
  exact neg_pos.2 (div_neg_of_neg_of_pos hmix_neg hqg.1)

/-- Theorem 2 (`thm:cs_value`) for `σ_j`, exact derivative formula and strict positivity under
`IsLearningStdDev` alone: `deriv V* θ₀ = (∂φ/∂σ)(nStar θ₀ j; θ₀) > 0` (via the envelope squeeze,
continuity of `σ ↦ nStar σ j`, and antitone difference quotients `(h(n, σ) - h(n, θ₀)) / (σ - θ₀)`).
-/
theorem hasDerivAt_valueStar_sigma_and_pos {m k : ℕ} [Nonempty (Fin m)]
    {e : ℝ} {d : Fin k → ℝ} {r : EuclideanSpace ℝ (Fin m)}
    {h : Fin k → ℝ → ℝ → ℝ} {q : Fin k → Fin m → ℝ}
    {g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {σ₀ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {T : Set ℝ} {θ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin m)} {nStar : ℝ → EuclideanSpace ℝ (Fin k)} (j : Fin k)
    (hreg : IsLocalRegularAt (fun θ x n ↦ abstractObj e d r h q g (Function.update σ₀ j θ) x n)
      X b T θ₀ x₀ nStar)
    (hh : ∀ l, IsLearningStdDev (h l)) (hσ_pos : ∀ θ ∈ T, ∀ l, 0 < Function.update σ₀ j θ l)
    (hq : ∀ l i, 0 < q l i) :
    HasDerivAt (fun θ ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) θ
        (nStar θ j))
      (deriv (fun s ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) s
        (nStar θ₀ j)) θ₀) θ₀ ∧
      0 < deriv (fun θ ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) θ
        (nStar θ j)) θ₀ := by
  have hθ₀ : θ₀ ∈ T := hreg.2.1
  have hσ₀ : 0 < θ₀ := by simpa [Function.update_self] using hσ_pos θ₀ hθ₀ j
  have hn₀ : 0 < nStar θ₀ j := ((hreg.2.2 θ₀ hθ₀).2 j).1
  have hcont_n := continuousAt_nStar_sigma j hreg hh hσ_pos hq
  let φ : ℝ → ℝ → ℝ :=
    fun θ n ↦ customerSubproblemObj (d j) (h j) (q j) (fun i ↦ g j i x₀) θ n
  let V : ℝ → ℝ := fun θ ↦ φ θ (nStar θ j)
  let L : ℝ := deriv (fun s ↦ φ s (nStar θ₀ j)) θ₀
  have hmin_at : ∀ θ ∈ T, IsMinOn (φ θ) (Set.Ici 0) (nStar θ j) := fun θ hθ ↦ by
    have hθ_pos : 0 < θ := by simpa [Function.update_self] using hσ_pos θ hθ j
    have hbase := isLocalRegularAt_abstractObj_deriv_eq_zero hreg (fun _ _ ↦ hh) hσ_pos
      (fun _ _ ↦ hq) hθ j
    simp only [Function.update_self] at hbase
    exact ((subproblem_root_uniqueMin_iff (d j) (fun i ↦ g j i x₀) (hh j) hθ_pos (hq j)
      ((hreg.2.2 θ hθ).2 j).1).2 ⟨hbase.1, hbase.2.1, hbase.2.2⟩).1
  have htend_h : Tendsto (fun θ ↦ h j (nStar θ j) θ) (𝓝 θ₀) (𝓝 (h j (nStar θ₀ j) θ₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont_h0 : ContinuousAt (fun t ↦ h j t θ₀) (nStar θ₀ j) :=
      (((hh j).2.2.2.1 θ₀ hσ₀).continuousOn).continuousAt (Ici_mem_nhds hn₀)
    obtain ⟨η, hη, hη_sub⟩ := Metric.continuousAt_iff.1 hcont_h0 (ε / 2) (half_pos hε)
    set η' := min (η / 2) (nStar θ₀ j / 2)
    have hη' : 0 < η' := lt_min (half_pos hη) (half_pos hn₀)
    have hlo_pos : 0 < nStar θ₀ j - η' := by linarith [min_le_right (η / 2) (nStar θ₀ j / 2)]
    have hhi_lt : dist (nStar θ₀ j + η') (nStar θ₀ j) < η := by
      rw [Real.dist_eq]
      have : η' < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
      simpa [abs_of_pos hη'] using this
    have hlo_lt : dist (nStar θ₀ j - η') (nStar θ₀ j) < η := by
      rw [Real.dist_eq, show nStar θ₀ j - η' - nStar θ₀ j = -η' by ring, abs_neg, abs_of_pos hη']
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
    have h0_hi : |h j (nStar θ₀ j + η') θ₀ - h j (nStar θ₀ j) θ₀| < ε / 2 := by
      simpa [Real.dist_eq] using hη_sub hhi_lt
    have h0_lo : |h j (nStar θ₀ j - η') θ₀ - h j (nStar θ₀ j) θ₀| < ε / 2 := by
      simpa [Real.dist_eq] using hη_sub hlo_lt
    have hev_n : ∀ᶠ θ in 𝓝 θ₀, dist (nStar θ j) (nStar θ₀ j) < η' :=
      hcont_n.tendsto (Metric.ball_mem_nhds (nStar θ₀ j) hη')
    have hev_s_lo : ∀ᶠ θ in 𝓝 θ₀, |h j (nStar θ₀ j - η') θ - h j (nStar θ₀ j - η') θ₀| < ε / 2 :=
      ((hh j).2.2.2.2.1 (nStar θ₀ j - η') hlo_pos.le θ₀ hσ₀).1.continuousAt.tendsto
        (Metric.ball_mem_nhds _ (half_pos hε))
    have hev_s_hi : ∀ᶠ θ in 𝓝 θ₀, |h j (nStar θ₀ j + η') θ - h j (nStar θ₀ j + η') θ₀| < ε / 2 :=
      ((hh j).2.2.2.2.1 (nStar θ₀ j + η') (by linarith) θ₀ hσ₀).1.continuousAt.tendsto
        (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [hev_n, hev_s_lo, hev_s_hi, Ioi_mem_nhds hσ₀] with θ hn hslo hshi hθ_pos
    rw [Real.dist_eq, abs_lt] at hn
    have hanti := (hh j).2.2.1 θ hθ_pos
    have h_ub : h j (nStar θ j) θ ≤ h j (nStar θ₀ j - η') θ :=
      hanti (Set.mem_Ici.2 hlo_pos.le) (Set.mem_Ici.2 (by linarith [hn.1, hlo_pos]))
        (by linarith [hn.1])
    have h_lb : h j (nStar θ₀ j + η') θ ≤ h j (nStar θ j) θ :=
      hanti (Set.mem_Ici.2 (by linarith [hn.1, hlo_pos]))
        (Set.mem_Ici.2 (by linarith [hn.2, hlo_pos, hη'])) (by linarith [hn.2])
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at h0_hi h0_lo hslo hshi
    constructor <;> linarith
  have htend_dh : Tendsto (fun θ ↦ (h j (nStar θ j) θ - h j (nStar θ j) θ₀) / (θ - θ₀))
      (𝓝[≠] θ₀) (𝓝 (deriv (fun s ↦ h j (nStar θ₀ j) s) θ₀)) := by
    have hanti_dh : ∀ θ > (0 : ℝ), θ ≠ θ₀ →
        AntitoneOn (fun t ↦ (h j t θ - h j t θ₀) / (θ - θ₀)) (Set.Ici 0) := by
      intro θ hθ_pos hne t₁ ht₁ t₂ ht₂ ht12
      have hanti_diff : AntitoneOn (fun s ↦ h j t₂ s - h j t₁ s) (Set.Ioi 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
        · exact fun s hs ↦
            (((hh j).2.2.2.2.1 t₂ ht₂ s hs).1.sub
              ((hh j).2.2.2.2.1 t₁ ht₁ s hs).1).continuousAt.continuousWithinAt
        · exact fun s hs ↦
            (((hh j).2.2.2.2.1 t₂ ht₂ s (interior_subset hs)).1.sub
              ((hh j).2.2.2.2.1 t₁ ht₁ s (interior_subset hs)).1).differentiableWithinAt
        · intro s hs
          have hs' : 0 < s := interior_subset hs
          have hd1 := ((hh j).2.2.2.2.1 t₁ ht₁ s hs').1.hasDerivAt
          have hd2 := ((hh j).2.2.2.2.1 t₂ ht₂ s hs').1.hasDerivAt
          rw [(hd2.fun_sub hd1).deriv, sub_nonpos]
          have hanti_n : AntitoneOn (fun t ↦ deriv (fun s' ↦ h j t s') s) (Set.Ici 0) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
            · exact fun t ht ↦ ((hh j).2.2.2.2.2 t ht s hs').1.continuousAt.continuousWithinAt
            · exact fun t ht ↦ ((hh j).2.2.2.2.2 t (interior_subset ht) s
                hs').1.differentiableWithinAt
            · exact fun t ht ↦ ((hh j).2.2.2.2.2 t (interior_subset ht) s hs').2.le
          exact hanti_n ht₁ ht₂ ht12
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle := hanti_diff hθ_pos hσ₀ hlt.le
        have hinv : (θ - θ₀)⁻¹ ≤ 0 := inv_nonpos.2 (sub_neg.2 hlt).le
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right (by linarith) hinv
      · have hle := hanti_diff hσ₀ hθ_pos hgt.le
        have hinv : 0 ≤ (θ - θ₀)⁻¹ := inv_nonneg.2 (sub_pos.2 hgt).le
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith) hinv
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont_dh0 : ContinuousAt (fun t ↦ deriv (fun s ↦ h j t s) θ₀) (nStar θ₀ j) :=
      ((hh j).2.2.2.2.2 (nStar θ₀ j) hn₀.le θ₀ hσ₀).1.continuousAt
    obtain ⟨η, hη, hη_sub⟩ := Metric.continuousAt_iff.1 hcont_dh0 (ε / 2) (half_pos hε)
    set η' := min (η / 2) (nStar θ₀ j / 2)
    have hη' : 0 < η' := lt_min (half_pos hη) (half_pos hn₀)
    have hlo_pos : 0 < nStar θ₀ j - η' := by linarith [min_le_right (η / 2) (nStar θ₀ j / 2)]
    have hhi_lt : dist (nStar θ₀ j + η') (nStar θ₀ j) < η := by
      rw [Real.dist_eq]
      have : η' < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
      simpa [abs_of_pos hη'] using this
    have hlo_lt : dist (nStar θ₀ j - η') (nStar θ₀ j) < η := by
      rw [Real.dist_eq, show nStar θ₀ j - η' - nStar θ₀ j = -η' by ring, abs_neg, abs_of_pos hη']
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
    have h0_hi : |deriv (fun s ↦ h j (nStar θ₀ j + η') s) θ₀ -
        deriv (fun s ↦ h j (nStar θ₀ j) s) θ₀| < ε / 2 := by
      simpa [Real.dist_eq] using hη_sub hhi_lt
    have h0_lo : |deriv (fun s ↦ h j (nStar θ₀ j - η') s) θ₀ -
        deriv (fun s ↦ h j (nStar θ₀ j) s) θ₀| < ε / 2 := by
      simpa [Real.dist_eq] using hη_sub hlo_lt
    have hev_n : ∀ᶠ θ in 𝓝[≠] θ₀, dist (nStar θ j) (nStar θ₀ j) < η' :=
      hcont_n.tendsto.mono_left nhdsWithin_le_nhds (Metric.ball_mem_nhds (nStar θ₀ j) hη')
    have hev_slo : ∀ᶠ θ in 𝓝[≠] θ₀,
        |(h j (nStar θ₀ j - η') θ - h j (nStar θ₀ j - η') θ₀) / (θ - θ₀) -
          deriv (fun s ↦ h j (nStar θ₀ j - η') s) θ₀| < ε / 2 := by
      have hd := hasDerivAt_iff_tendsto_slope.1
        ((hh j).2.2.2.2.1 (nStar θ₀ j - η') hlo_pos.le θ₀ hσ₀).1.hasDerivAt
      simpa [slope_def_field, Real.dist_eq] using Metric.tendsto_nhds.1 hd (ε / 2) (half_pos hε)
    have hev_shi : ∀ᶠ θ in 𝓝[≠] θ₀,
        |(h j (nStar θ₀ j + η') θ - h j (nStar θ₀ j + η') θ₀) / (θ - θ₀) -
          deriv (fun s ↦ h j (nStar θ₀ j + η') s) θ₀| < ε / 2 := by
      have hd := hasDerivAt_iff_tendsto_slope.1
        ((hh j).2.2.2.2.1 (nStar θ₀ j + η') (by linarith) θ₀ hσ₀).1.hasDerivAt
      simpa [slope_def_field, Real.dist_eq] using Metric.tendsto_nhds.1 hd (ε / 2) (half_pos hε)
    have hioi : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] θ₀ := nhdsWithin_le_nhds (Ioi_mem_nhds hσ₀)
    have hne_mem : {θ₀}ᶜ ∈ 𝓝[≠] θ₀ := self_mem_nhdsWithin
    filter_upwards [hev_n, hev_slo, hev_shi, hioi, hne_mem] with θ hn hslo hshi hθ_pos hne
    rw [Real.dist_eq, abs_lt] at hn
    have hlo_n : nStar θ₀ j - η' ≤ nStar θ j := by linarith [hn.1]
    have hhi_n : nStar θ j ≤ nStar θ₀ j + η' := by linarith [hn.2]
    have hanti_θ := hanti_dh θ hθ_pos hne
    have h_ub := hanti_θ (Set.mem_Ici.2 hlo_pos.le)
      (Set.mem_Ici.2 (hlo_pos.le.trans hlo_n)) hlo_n
    have h_lb := hanti_θ (Set.mem_Ici.2 (hlo_pos.le.trans hlo_n))
      (Set.mem_Ici.2 (by linarith [hlo_pos, hη'])) hhi_n
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at h0_hi h0_lo hslo hshi
    constructor <;> linarith
  have hw_deriv : ∀ i : Fin m, ∀ y > (0 : ℝ),
      HasDerivAt (fun t ↦ t * normalLoss (g j i x₀ / t))
        (gaussianPDFReal 0 1 (g j i x₀ / y)) y := fun i y hy ↦ by
    have hdiv : HasDerivAt (fun t ↦ g j i x₀ / t) (-(g j i x₀ * 1) / y ^ 2) y :=
      ((hasDerivAt_const y (g j i x₀)).div (hasDerivAt_id' y) hy.ne').congr_deriv (by ring)
    have hcomp : HasDerivAt (fun t ↦ normalLoss (g j i x₀ / t))
        (cdf (gaussianReal 0 1) (g j i x₀ / y) * (-(g j i x₀ * 1) / y ^ 2)) y := by
      simpa only [Function.comp_def] using (hasDerivAt_normalLoss (g j i x₀ / y)).comp y hdiv
    refine ((hasDerivAt_id' y).mul hcomp).congr_deriv ?_
    have hpsi := normalLoss_sub_mul_cdf (g j i x₀ / y)
    calc 1 * normalLoss (g j i x₀ / y) + y * (cdf (gaussianReal 0 1) (g j i x₀ / y) *
          (-(g j i x₀ * 1) / y ^ 2))
        = normalLoss (g j i x₀ / y) - (g j i x₀ / y) * cdf (gaussianReal 0 1) (g j i x₀ / y) := by
          field_simp [hy.ne']; ring
      _ = gaussianPDFReal 0 1 (g j i x₀ / y) := hpsi
  have htend_term : ∀ i : Fin m,
      Tendsto (fun θ ↦
        (h j (nStar θ j) θ * normalLoss (g j i x₀ / h j (nStar θ j) θ) -
          h j (nStar θ j) θ₀ * normalLoss (g j i x₀ / h j (nStar θ j) θ₀)) / (θ - θ₀))
        (𝓝[≠] θ₀)
        (𝓝 (gaussianPDFReal 0 1 (g j i x₀ / h j (nStar θ₀ j) θ₀) *
          deriv (fun s ↦ h j (nStar θ₀ j) s) θ₀)) := by
    intro i
    have htend_v : Tendsto (fun θ ↦ h j (nStar θ j) θ₀) (𝓝 θ₀) (𝓝 (h j (nStar θ₀ j) θ₀)) :=
      ((((hh j).2.2.2.1 θ₀ hσ₀).continuousOn).continuousAt (Ici_mem_nhds hn₀)).tendsto.comp
        hcont_n.tendsto
    have hgauss_cont : Continuous (gaussianPDFReal 0 1) := by
      rw [show gaussianPDFReal 0 1 =
          fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) from
            funext TauCeti.Probability.gaussianPDFReal_zero_one]
      fun_prop
    have hex_slope : ∀ θ ∈ T \ {θ₀}, 0 ≤ nStar θ j →
        ∃ η, min (h j (nStar θ j) θ) (h j (nStar θ j) θ₀) ≤ η ∧
          η ≤ max (h j (nStar θ j) θ) (h j (nStar θ j) θ₀) ∧
          (h j (nStar θ j) θ * normalLoss (g j i x₀ / h j (nStar θ j) θ) -
            h j (nStar θ j) θ₀ * normalLoss (g j i x₀ / h j (nStar θ j) θ₀)) =
            gaussianPDFReal 0 1 (g j i x₀ / η) *
              (h j (nStar θ j) θ - h j (nStar θ j) θ₀) := by
      intro θ ⟨hθT, hne⟩ hn_nn
      have hθ_pos : 0 < θ := by simpa [Function.update_self] using hσ_pos θ hθT j
      set u := h j (nStar θ j) θ
      set v := h j (nStar θ j) θ₀
      have hu_pos : 0 < u := (hh j).1 θ hθ_pos (nStar θ j) hn_nn
      have hv_pos : 0 < v := (hh j).1 θ₀ hσ₀ (nStar θ j) hn_nn
      have hs_mono : StrictMonoOn (fun s ↦ h j (nStar θ j) s) (Set.Ioi 0) :=
        strictMonoOn_of_deriv_pos (convex_Ioi 0)
          (fun s hs ↦ ((hh j).2.2.2.2.1 (nStar θ j) hn_nn s hs).1.continuousAt.continuousWithinAt)
          (fun s hs ↦ ((hh j).2.2.2.2.1 (nStar θ j) hn_nn s (interior_subset hs)).2)
      have huv : u ≠ v := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hs_mono hθ_pos hσ₀ hlt).ne
        · exact (hs_mono hσ₀ hθ_pos hgt).ne'
      have hmin_pos : 0 < min u v := lt_min hu_pos hv_pos
      have hdiff_seg : ∀ y ∈ Set.Icc (min u v) (max u v),
          HasDerivAt (fun t ↦ t * normalLoss (g j i x₀ / t))
            (gaussianPDFReal 0 1 (g j i x₀ / y)) y := fun y hy ↦
        hw_deriv i y (hmin_pos.trans_le hy.1)
      have hcont_seg : ContinuousOn (fun t ↦ t * normalLoss (g j i x₀ / t))
          (Set.Icc (min u v) (max u v)) := fun y hy ↦
        (hdiff_seg y hy).continuousAt.continuousWithinAt
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ t * normalLoss (g j i x₀ / t))
        (fun y ↦ gaussianPDFReal 0 1 (g j i x₀ / y)) (min_lt_max.2 huv) hcont_seg
        fun y hy ↦ hdiff_seg y (Set.Ioo_subset_Icc_self hy)
      refine ⟨η, hη.1.le, hη.2.le, ?_⟩
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hslope
        have hs := hslope.symm
        rw [div_eq_iff (sub_ne_zero.2 hlt.ne')] at hs
        linarith
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hslope
        have hs := hslope.symm
        rw [div_eq_iff (sub_ne_zero.2 hgt.ne')] at hs
        linarith
    classical
    let ηfun : ℝ → ℝ := fun θ ↦
      if hcond : θ ∈ T \ {θ₀} ∧ 0 ≤ nStar θ j then
        Classical.choose (hex_slope θ hcond.1 hcond.2)
      else h j (nStar θ₀ j) θ₀
    have hev_mem : ∀ᶠ θ in 𝓝[≠] θ₀, θ ∈ T \ {θ₀} ∧ 0 ≤ nStar θ j := by
      have hmem : T \ {θ₀} ∈ 𝓝[≠] θ₀ :=
        Filter.mem_of_superset (inter_mem_nhdsWithin {θ₀}ᶜ (hreg.1.mem_nhds hθ₀)) fun _ h ↦
          ⟨h.2, h.1⟩
      exact Filter.Eventually.mono hmem fun θ hθ ↦ ⟨hθ, ((hreg.2.2 θ hθ.1).2 j).1.le⟩
    have htend_eta : Tendsto ηfun (𝓝[≠] θ₀) (𝓝 (h j (nStar θ₀ j) θ₀)) := by
      have htend_min : Tendsto (fun θ ↦ min (h j (nStar θ j) θ) (h j (nStar θ j) θ₀))
          (𝓝[≠] θ₀) (𝓝 (h j (nStar θ₀ j) θ₀)) := by
        simpa only [min_self] using
          (htend_h.min htend_v).mono_left nhdsWithin_le_nhds
      have htend_max : Tendsto (fun θ ↦ max (h j (nStar θ j) θ) (h j (nStar θ j) θ₀))
          (𝓝[≠] θ₀) (𝓝 (h j (nStar θ₀ j) θ₀)) := by
        simpa only [max_self] using
          (htend_h.max htend_v).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_min htend_max ?_ ?_
      · refine hev_mem.mono fun θ hθ ↦ ?_
        simp only [ηfun]; split_ifs with hcond
        · exact (Classical.choose_spec (hex_slope θ hθ.1 hθ.2)).1
        · exact absurd hθ hcond
      · refine hev_mem.mono fun θ hθ ↦ ?_
        simp only [ηfun]; split_ifs with hcond
        · exact (Classical.choose_spec (hex_slope θ hθ.1 hθ.2)).2.1
        · exact absurd hθ hcond
    have hdiv_tend : Tendsto (fun θ ↦ g j i x₀ / ηfun θ)
        (𝓝[≠] θ₀) (𝓝 (g j i x₀ / h j (nStar θ₀ j) θ₀)) :=
      tendsto_const_nhds.div htend_eta ((hh j).1 θ₀ hσ₀ (nStar θ₀ j) hn₀.le).ne'
    have htend_pdf : Tendsto (fun θ ↦ gaussianPDFReal 0 1 (g j i x₀ / ηfun θ))
        (𝓝[≠] θ₀) (𝓝 (gaussianPDFReal 0 1 (g j i x₀ / h j (nStar θ₀ j) θ₀))) :=
      hgauss_cont.continuousAt.tendsto.comp hdiv_tend
    refine (htend_pdf.mul htend_dh).congr' (hev_mem.mono fun θ hθ ↦ ?_)
    have hspec := (Classical.choose_spec (hex_slope θ hθ.1 hθ.2)).2.2
    have hη_eq : ηfun θ = Classical.choose (hex_slope θ hθ.1 hθ.2) := by
      simp only [ηfun]; split_ifs with hcond
      · rfl
      · exact absurd hθ hcond
    rw [hη_eq, ← mul_div_assoc, ← hspec]
  have hd0 := hasDerivAt_customerSubproblemObj_sigma (d j) (q j) (fun i ↦ g j i x₀)
    (hh j) hσ₀ hn₀.le
  have hL_eq : L = deriv (fun s ↦ h j (nStar θ₀ j) s) θ₀ *
      customerSumA (h j) (q j) (fun i ↦ g j i x₀) θ₀ (nStar θ₀ j) := hd0.deriv
  have htend_B : Tendsto (fun θ ↦ (φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j)) / (θ - θ₀))
      (𝓝[≠] θ₀) (𝓝 L) := by
    have hdL : HasDerivAt (fun s ↦ φ s (nStar θ₀ j)) L θ₀ := hd0.differentiableAt.hasDerivAt
    refine (hasDerivAt_iff_tendsto_slope.1 hdL).congr fun θ ↦ ?_
    simp [slope_def_field]
  have htend_A : Tendsto (fun θ ↦ (φ θ (nStar θ j) - φ θ₀ (nStar θ j)) / (θ - θ₀))
      (𝓝[≠] θ₀) (𝓝 L) := by
    have hsum_t : Tendsto
        (fun θ ↦ ∑ i : Fin m, q j i *
          ((h j (nStar θ j) θ * normalLoss (g j i x₀ / h j (nStar θ j) θ) -
            h j (nStar θ j) θ₀ * normalLoss (g j i x₀ / h j (nStar θ j) θ₀)) / (θ - θ₀)))
        (𝓝[≠] θ₀)
        (𝓝 (∑ i : Fin m, q j i *
          (gaussianPDFReal 0 1 (g j i x₀ / h j (nStar θ₀ j) θ₀) *
            deriv (fun s ↦ h j (nStar θ₀ j) s) θ₀))) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul (htend_term i)
    have hlim_eq :
        (∑ i : Fin m, q j i * (gaussianPDFReal 0 1 (g j i x₀ / h j (nStar θ₀ j) θ₀) *
          deriv (fun s ↦ h j (nStar θ₀ j) s) θ₀)) = L := by
      rw [hL_eq, customerSumA_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hlim_eq] at hsum_t
    refine hsum_t.congr fun θ ↦ ?_
    simp only [φ, customerSubproblemObj_def, Finset.mul_sum]
    have hsub : (d j * nStar θ j + ∑ i : Fin m, h j (nStar θ j) θ *
          (q j i * normalLoss (g j i x₀ / h j (nStar θ j) θ))) -
        (d j * nStar θ j + ∑ i : Fin m, h j (nStar θ j) θ₀ *
          (q j i * normalLoss (g j i x₀ / h j (nStar θ j) θ₀))) =
        ∑ i : Fin m, q j i * (h j (nStar θ j) θ * normalLoss (g j i x₀ / h j (nStar θ j) θ) -
          h j (nStar θ j) θ₀ * normalLoss (g j i x₀ / h j (nStar θ j) θ₀)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsub, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsand : ∀ θ ∈ T, θ ≠ θ₀ →
      min ((φ θ (nStar θ j) - φ θ₀ (nStar θ j)) / (θ - θ₀))
          ((φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j)) / (θ - θ₀)) ≤ slope V θ₀ θ ∧
        slope V θ₀ θ ≤
          max ((φ θ (nStar θ j) - φ θ₀ (nStar θ j)) / (θ - θ₀))
            ((φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j)) / (θ - θ₀)) := by
    intro θ hθ hne
    have hn_pos : 0 < nStar θ j := ((hreg.2.2 θ hθ).2 j).1
    have hle_θ : φ θ (nStar θ j) ≤ φ θ (nStar θ₀ j) := hmin_at θ hθ hn₀.le
    have hle_0 : φ θ₀ (nStar θ₀ j) ≤ φ θ₀ (nStar θ j) := hmin_at θ₀ hθ₀ hn_pos.le
    have hlo : φ θ (nStar θ j) - φ θ₀ (nStar θ j) ≤ V θ - V θ₀ := by
      dsimp [V]; linarith
    have hhi : V θ - V θ₀ ≤ φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j) := by
      dsimp [V]; linarith
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hinv : (θ - θ₀)⁻¹ ≤ 0 := inv_nonpos.2 (sub_neg.2 hlt).le
      have h1 : (φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j)) / (θ - θ₀) ≤ (V θ - V θ₀) / (θ - θ₀) := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right hhi hinv
      have h2 : (V θ - V θ₀) / (θ - θ₀) ≤ (φ θ (nStar θ j) - φ θ₀ (nStar θ j)) / (θ - θ₀) := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right hlo hinv
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
    · have hinv : 0 ≤ (θ - θ₀)⁻¹ := inv_nonneg.2 (sub_pos.2 hgt).le
      have h1 : (φ θ (nStar θ j) - φ θ₀ (nStar θ j)) / (θ - θ₀) ≤ (V θ - V θ₀) / (θ - θ₀) := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hlo hinv
      have h2 : (V θ - V θ₀) / (θ - θ₀) ≤ (φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j)) / (θ - θ₀) := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hhi hinv
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  have hmem : T \ {θ₀} ∈ 𝓝[≠] θ₀ :=
    Filter.mem_of_superset (inter_mem_nhdsWithin {θ₀}ᶜ (hreg.1.mem_nhds hθ₀)) fun _ h ↦
      ⟨h.2, h.1⟩
  have hev_lo : ∀ᶠ θ in 𝓝[≠] θ₀,
      min ((φ θ (nStar θ j) - φ θ₀ (nStar θ j)) / (θ - θ₀))
        ((φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j)) / (θ - θ₀)) ≤ slope V θ₀ θ :=
    Filter.Eventually.mono hmem fun θ ⟨hθ, hne⟩ ↦ (hsand θ hθ hne).1
  have hev_hi : ∀ᶠ θ in 𝓝[≠] θ₀,
      slope V θ₀ θ ≤
        max ((φ θ (nStar θ j) - φ θ₀ (nStar θ j)) / (θ - θ₀))
          ((φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j)) / (θ - θ₀)) :=
    Filter.Eventually.mono hmem fun θ ⟨hθ, hne⟩ ↦ (hsand θ hθ hne).2
  have hmin_t : Tendsto
      (fun θ ↦ min ((φ θ (nStar θ j) - φ θ₀ (nStar θ j)) / (θ - θ₀))
        ((φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j)) / (θ - θ₀)))
      (𝓝[≠] θ₀) (𝓝 L) := by
    simpa only [min_self] using htend_A.min htend_B
  have hmax_t : Tendsto
      (fun θ ↦ max ((φ θ (nStar θ j) - φ θ₀ (nStar θ j)) / (θ - θ₀))
        ((φ θ (nStar θ₀ j) - φ θ₀ (nStar θ₀ j)) / (θ - θ₀)))
      (𝓝[≠] θ₀) (𝓝 L) := by
    simpa only [max_self] using htend_A.max htend_B
  have hderiv_V : HasDerivAt V L θ₀ :=
    hasDerivAt_iff_tendsto_slope.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin_t hmax_t
      hev_lo hev_hi)
  refine ⟨hderiv_V, ?_⟩
  rw [hderiv_V.deriv]
  exact deriv_customerSubproblemObj_sigma_pos (d j) (fun i ↦ g j i x₀) (hh j) hσ₀ hn₀.le (hq j)

end Papers.arxiv_2609_37489
