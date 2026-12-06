module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "Càdlàguity and
   compactness in submetric spaces", arXiv:2609.33841, https://arxiv.org/abs/2609.33841v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33841.SkorokhodSTopologyDefs

import Mathlib.Analysis.BoundedVariation
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Riemann–Stieltjes Integrals and Bounded Variation on `[0, T]`

This module proves convergence, linearity, norm bounds, step-function evaluation, integration by
parts (`stieltjesIntegralOn_integral_tail`), and right-continuity of variation for
`stieltjesIntegralOn` on `[0, T]` as used in Example 4.11 (`Cadlaguity_ArXiv.tex:463–516`) of
Adam Jakubowski, *Càdlàguity and compactness in submetric spaces* (`arXiv:2609.33841v1`).

## Main declarations

- `Papers.arxiv_2609_33841.rsSum`: Riemann–Stieltjes approximating sum on dyadic/uniform grids.
- `Papers.arxiv_2609_33841.tendsto_rsSum_of_continuousOn_of_finiteVariation`,
  `Papers.arxiv_2609_33841.tendsto_add_rsSum_stieltjesIntegralOn`: existence of the
  Riemann–Stieltjes integral for continuous integrands against finite-variation functions.
- `Papers.arxiv_2609_33841.abs_stieltjesIntegralOn_le`,
  `Papers.arxiv_2609_33841.stieltjesIntegralOn_indicator_Ici`,
  `Papers.arxiv_2609_33841.stieltjesIntegralOn_stepCadlag`: boundedness and explicit
  evaluation on `stepCadlag`.
- `Papers.arxiv_2609_33841.stieltjesIntegralOn_integral_tail`: integration by parts relating
  `stieltjesIntegralOn` against `G(t) = ∫_t^T g(s) ds` to `∫_0^T g(s) v(s) ds`.
- `Papers.arxiv_2609_33841.eVariationOn_tendsto_zero_right`: right-continuity of total variation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33841

open Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

section RiemannStieltjesConvergence

/-- Left-endpoint Riemann–Stieltjes approximating sum over the uniform partition of `[0, T]` into
`m + 1` subintervals. -/
@[nolint defsWithUnderscore]
noncomputable def rsSum (T : ℝ) (f v : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    f ((k : ℝ) / ((m : ℝ) + 1) * T) *
      (v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T))

/-- Explicit unfolding of `rsSum`. -/
lemma rsSum_def (T : ℝ) (f v : ℝ → ℝ) (m : ℕ) :
    rsSum T f v m =
      ∑ k ∈ Finset.range (m + 1),
        f ((k : ℝ) / ((m : ℝ) + 1) * T) *
          (v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T)) := by
  unfold rsSum
  rfl

lemma stieltjesIntegralOn_eq_limUnder_rsSum (T : ℝ) (f v : ℝ → ℝ) :
    stieltjesIntegralOn T f v = f 0 * v 0 + Filter.limUnder atTop (rsSum T f v) := by
  rw [stieltjesIntegralOn_def]
  rfl

private lemma sum_range_mul_eq {a b : ℕ} (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (a * b), g j =
      ∑ k ∈ Finset.range a, ∑ r ∈ Finset.range b, g (k * b + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma sum_abs_monotone_le_eVariationOn {v : ℝ → ℝ} {s : Set ℝ}
    (hv : eVariationOn v s < ⊤) {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u) (hus : ∀ i, u i ∈ s) :
    ∑ i ∈ Finset.range n, |v (u (i + 1)) - v (u i)| ≤ (eVariationOn v s).toReal := by
  have hle : (∑ i ∈ Finset.range n, edist (v (u (i + 1))) (v (u i))) ≤ eVariationOn v s :=
    eVariationOn.sum_le hu hus
  have hcast : ENNReal.ofReal (∑ i ∈ Finset.range n, |v (u (i + 1)) - v (u i)|) ≤
      eVariationOn v s := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    refine le_trans ?_ hle
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_iff_le_toReal hv.ne |>.mp hcast

private lemma rsSum_refine_sub_le {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) {f v : ℝ → ℝ}
    (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) {δ : ℝ} (_hδ : 0 < δ)
    (hfc : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, |s - t| < δ → |f s - f t| ≤ ε)
    {m n : ℕ} (hm : T / ((m : ℝ) + 1) < δ) :
    |rsSum T f v ((m + 1) * (n + 1) - 1) - rsSum T f v m| ≤
      ε * (eVariationOn v (Set.Icc (0 : ℝ) T)).toReal := by
  let N := (m + 1) * (n + 1)
  have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
  have hN_succ : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
  let grid : ℕ → ℝ := fun j ↦ (j : ℝ) / (N : ℝ) * T
  have hgrid_mono : Monotone grid := fun a b hab ↦ by
    dsimp only [grid]
    gcongr
  have hgrid_Icc : ∀ j ≤ N, grid j ∈ Set.Icc (0 : ℝ) T := by
    intro j hj
    dsimp only [grid]
    constructor
    · positivity
    · have hjN : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
      have hdiv : (j : ℝ) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hjN (by positivity)
      calc (j : ℝ) / (N : ℝ) * T ≤ 1 * T := mul_le_mul_of_nonneg_right hdiv hT.le
        _ = T := one_mul T
  have hgrid_m : ∀ k : ℕ, grid (k * (n + 1)) = (k : ℝ) / ((m : ℝ) + 1) * T := by
    intro k
    dsimp only [grid, N]
    push_cast
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm_ne, hn_ne]
  have hP_eq : rsSum T f v (N - 1) =
      ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (n + 1),
        f (grid (k * (n + 1) + r)) *
          (v (grid (k * (n + 1) + r + 1)) - v (grid (k * (n + 1) + r))) := by
    rw [rsSum_def]
    have hcast : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by
      have : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := congrArg Nat.cast hN_succ
      simpa [Nat.cast_add, Nat.cast_one] using this
    simp_rw [hN_succ, hcast]
    have hterm : ∀ j : ℕ,
        f ((j : ℝ) / (N : ℝ) * T) *
            (v (((j : ℝ) + 1) / (N : ℝ) * T) - v ((j : ℝ) / (N : ℝ) * T)) =
          f (grid j) * (v (grid (j + 1)) - v (grid j)) := fun j ↦ by
      simp [grid, Nat.cast_add, Nat.cast_one]
    simp_rw [hterm]
    exact sum_range_mul_eq fun j ↦ f (grid j) * (v (grid (j + 1)) - v (grid j))
  have hm_eq : rsSum T f v m =
      ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (n + 1),
        f (grid (k * (n + 1))) *
          (v (grid (k * (n + 1) + r + 1)) - v (grid (k * (n + 1) + r))) := by
    rw [rsSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← hgrid_m k]
    have htele := Finset.sum_range_sub (fun r : ℕ ↦ v (grid (k * (n + 1) + r))) (n + 1)
    have htop : grid (k * (n + 1) + (n + 1)) = ((k : ℝ) + 1) / ((m : ℝ) + 1) * T := by
      have heq : k * (n + 1) + (n + 1) = (k + 1) * (n + 1) := by ring
      rw [heq, hgrid_m (k + 1)]
      simp [Nat.cast_add, Nat.cast_one]
    have hbot : grid (k * (n + 1) + 0) = (k : ℝ) / ((m : ℝ) + 1) * T := by
      simp [hgrid_m k]
    have htele' : (∑ r ∈ Finset.range (n + 1),
        (v (grid (k * (n + 1) + r + 1)) - v (grid (k * (n + 1) + r)))) =
        v (grid (k * (n + 1) + (n + 1))) - v (grid (k * (n + 1) + 0)) := by
      simpa [add_assoc] using htele
    rw [htele', htop, hbot, hgrid_m k]
  have hdiff_eq : rsSum T f v (N - 1) - rsSum T f v m =
      ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (n + 1),
        (f (grid (k * (n + 1) + r)) - f (grid (k * (n + 1)))) *
          (v (grid (k * (n + 1) + r + 1)) - v (grid (k * (n + 1) + r))) := by
    rw [hP_eq, hm_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hdiff_eq]
  have hbound : ∀ k ∈ Finset.range (m + 1), ∀ r ∈ Finset.range (n + 1),
      |f (grid (k * (n + 1) + r)) - f (grid (k * (n + 1)))| ≤ ε := by
    intro k hk r hr
    rw [Finset.mem_range] at hk hr
    have h1 : k * (n + 1) + r ≤ N := by
      have : k * (n + 1) + r < (k + 1) * (n + 1) := by nlinarith
      have : (k + 1) * (n + 1) ≤ (m + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) hk
      omega
    have h2 : k * (n + 1) ≤ N := by omega
    refine hfc _ (hgrid_Icc _ h1) _ (hgrid_Icc _ h2) ?_
    have hdist : |grid (k * (n + 1) + r) - grid (k * (n + 1))| =
        (r : ℝ) / (N : ℝ) * T := by
      have hge : grid (k * (n + 1)) ≤ grid (k * (n + 1) + r) := hgrid_mono (by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      dsimp only [grid]
      push_cast
      ring
    rw [hdist]
    have hr_lt : (r : ℝ) < (n : ℝ) + 1 := by
      have : (r : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hr
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hN_cast : (N : ℝ) = ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
      dsimp only [N]; push_cast; ring
    have hdiv_lt : (r : ℝ) / (N : ℝ) < 1 / ((m : ℝ) + 1) := by
      rw [hN_cast, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]
    calc (r : ℝ) / (N : ℝ) * T < (1 / ((m : ℝ) + 1)) * T :=
          mul_lt_mul_of_pos_right hdiv_lt hT
      _ = T / ((m : ℝ) + 1) := by ring
      _ < δ := hm
  calc |∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (n + 1),
          (f (grid (k * (n + 1) + r)) - f (grid (k * (n + 1)))) *
            (v (grid (k * (n + 1) + r + 1)) - v (grid (k * (n + 1) + r)))|
      ≤ ∑ k ∈ Finset.range (m + 1),
          |∑ r ∈ Finset.range (n + 1),
            (f (grid (k * (n + 1) + r)) - f (grid (k * (n + 1)))) *
              (v (grid (k * (n + 1) + r + 1)) - v (grid (k * (n + 1) + r)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (n + 1),
          |(f (grid (k * (n + 1) + r)) - f (grid (k * (n + 1)))) *
            (v (grid (k * (n + 1) + r + 1)) - v (grid (k * (n + 1) + r)))| :=
        Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (n + 1),
          ε * |v (grid (k * (n + 1) + r + 1)) - v (grid (k * (n + 1) + r))| := by
        refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun r hr ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound k hk r hr) (abs_nonneg _)
    _ = ε * ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (n + 1),
          |v (grid (k * (n + 1) + r + 1)) - v (grid (k * (n + 1) + r))| := by
        simp_rw [← Finset.mul_sum]
    _ = ε * ∑ j ∈ Finset.range N, |v (grid (j + 1)) - v (grid j)| := by
        congr 1
        exact (sum_range_mul_eq fun j ↦ |v (grid (j + 1)) - v (grid j)|).symm
    _ ≤ ε * (eVariationOn v (Set.Icc (0 : ℝ) T)).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        let u : ℕ → ℝ := fun j ↦ if j ≤ N then grid j else T
        have hu_mono : Monotone u := by
          intro a b hab
          by_cases ha : a ≤ N <;> by_cases hb : b ≤ N <;> simp only [u, ha, hb, ↓reduceIte]
          · exact hgrid_mono hab
          · exact (hgrid_Icc a ha).2
          · exfalso; omega
          · exact le_rfl
        have hu_Icc : ∀ j : ℕ, u j ∈ Set.Icc (0 : ℝ) T := fun j ↦ by
          by_cases hj : j ≤ N <;> simp only [u, hj, ↓reduceIte]
          · exact hgrid_Icc j hj
          · exact ⟨hT.le, le_rfl⟩
        have hsum_u : (∑ j ∈ Finset.range N, |v (grid (j + 1)) - v (grid j)|) =
            ∑ j ∈ Finset.range N, |v (u (j + 1)) - v (u j)| := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have h1 : j ≤ N := by omega
          have h2 : j + 1 ≤ N := by omega
          simp [u, h1, h2]
        rw [hsum_u]
        exact sum_abs_monotone_le_eVariationOn hv hu_mono hu_Icc

/-- For `f` continuous on `[0, T]` (`0 ≤ T`) and `v` of finite variation on `[0, T]`, the
Riemann–Stieltjes sums `rsSum T f v m` converge to `stieltjesIntegralOn T f v - f 0 * v 0`. -/
theorem tendsto_rsSum_of_continuousOn_of_finiteVariation {T : ℝ} (hT : 0 ≤ T) {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) :
    Tendsto (rsSum T f v) atTop (𝓝 (stieltjesIntegralOn T f v - f 0 * v 0)) := by
  have hcau : CauchySeq (rsSum T f v) := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · have hzero : rsSum 0 f v = fun _ ↦ 0 := by
        ext m
        simp [rsSum_def]
      rw [hzero]
      exact tendsto_const_nhds.cauchySeq
    · refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      let V := (eVariationOn v (Set.Icc (0 : ℝ) T)).toReal
      have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
      let η : ℝ := ε / (2 * (V + 1))
      have hη : 0 < η := by positivity
      have hunif : UniformContinuousOn f (Set.Icc (0 : ℝ) T) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hf
      rcases Metric.uniformContinuousOn_iff.mp hunif η hη with ⟨δ, hδ, hδ_unif⟩
      have hfc : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
          |s - t| < δ → |f s - f t| ≤ η := fun s hs t ht hdist ↦
        (hδ_unif s hs t ht (by simpa [Real.dist_eq] using hdist)).le
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hδ hT_pos)
      have hM_bound : ∀ m ≥ M, T / ((m : ℝ) + 1) < δ := by
        intro m hm
        have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        have h2 : (1 : ℝ) / ((m : ℝ) + 1) < δ / T := h1.trans_lt hM
        calc T / ((m : ℝ) + 1) = T * (1 / ((m : ℝ) + 1)) := by ring
          _ < T * (δ / T) := mul_lt_mul_of_pos_left h2 hT_pos
          _ = δ := mul_div_cancel₀ δ hT_pos.ne'
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      have h1 := rsSum_refine_sub_le hT_pos hη hv hδ hfc (m := m) (n := n) (hM_bound m hm)
      have h2 := rsSum_refine_sub_le hT_pos hη hv hδ hfc (m := n) (n := m) (hM_bound n hn)
      have hcomm : (n + 1) * (m + 1) - 1 = (m + 1) * (n + 1) - 1 := by ring_nf
      rw [hcomm] at h2
      rw [Real.dist_eq]
      calc |rsSum T f v m - rsSum T f v n|
          ≤ |rsSum T f v ((m + 1) * (n + 1) - 1) - rsSum T f v m| +
              |rsSum T f v ((m + 1) * (n + 1) - 1) - rsSum T f v n| := by
            have heq : rsSum T f v m - rsSum T f v n =
                -(rsSum T f v ((m + 1) * (n + 1) - 1) - rsSum T f v m) +
                  (rsSum T f v ((m + 1) * (n + 1) - 1) - rsSum T f v n) := by ring
            rw [heq]
            calc |-(rsSum T f v ((m + 1) * (n + 1) - 1) - rsSum T f v m) +
                    (rsSum T f v ((m + 1) * (n + 1) - 1) - rsSum T f v n)|
                ≤ |-(rsSum T f v ((m + 1) * (n + 1) - 1) - rsSum T f v m)| +
                    |rsSum T f v ((m + 1) * (n + 1) - 1) - rsSum T f v n| := abs_add_le _ _
              _ = _ := by rw [abs_neg]
        _ ≤ η * V + η * V := add_le_add h1 h2
        _ < 2 * η * (V + 1) := by nlinarith
        _ = ε := by dsimp only [η]; field_simp [show V + 1 ≠ 0 by linarith]
  rcases cauchySeq_tendsto_of_complete hcau with ⟨I, hI⟩
  have hst : stieltjesIntegralOn T f v - f 0 * v 0 = I := by
    rw [stieltjesIntegralOn_eq_limUnder_rsSum, hI.limUnder_eq]
    ring
  rwa [hst]

/-- Full convergence `f(0)v(0) + rsSum T f v m → stieltjesIntegralOn T f v`. -/
theorem tendsto_add_rsSum_stieltjesIntegralOn {T : ℝ} (hT : 0 ≤ T) {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) :
    Tendsto (fun m : ℕ ↦ f 0 * v 0 + rsSum T f v m) atTop (𝓝 (stieltjesIntegralOn T f v)) := by
  have h := tendsto_const_nhds (x := f 0 * v 0) |>.add
    (tendsto_rsSum_of_continuousOn_of_finiteVariation hT hf hv)
  simpa [add_sub_cancel] using h

end RiemannStieltjesConvergence

section StieltjesLinearityAndStep

lemma stieltjesIntegralOn_add_left {T : ℝ} (hT : 0 ≤ T) {f g v : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) (hg : ContinuousOn g (Set.Icc (0 : ℝ) T))
    (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) :
    stieltjesIntegralOn T (fun t ↦ f t + g t) v =
      stieltjesIntegralOn T f v + stieltjesIntegralOn T g v := by
  have hfg : ContinuousOn (fun t ↦ f t + g t) (Set.Icc (0 : ℝ) T) := hf.add hg
  have h1 := tendsto_add_rsSum_stieltjesIntegralOn hT hfg hv
  have h2 := (tendsto_add_rsSum_stieltjesIntegralOn hT hf hv).add
    (tendsto_add_rsSum_stieltjesIntegralOn hT hg hv)
  have heq : (fun m : ℕ ↦ (f 0 + g 0) * v 0 + rsSum T (fun t ↦ f t + g t) v m) =
      fun m : ℕ ↦ (f 0 * v 0 + rsSum T f v m) + (g 0 * v 0 + rsSum T g v m) := by
    ext m
    simp only [rsSum_def, add_mul, Finset.sum_add_distrib]
    ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma stieltjesIntegralOn_smul_left {T : ℝ} (hT : 0 ≤ T) (c : ℝ) {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T))
    (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) :
    stieltjesIntegralOn T (fun t ↦ c * f t) v = c * stieltjesIntegralOn T f v := by
  have hcf : ContinuousOn (fun t ↦ c * f t) (Set.Icc (0 : ℝ) T) := continuousOn_const.mul hf
  have h1 := tendsto_add_rsSum_stieltjesIntegralOn hT hcf hv
  have h2 := (tendsto_const_nhds (x := c)).mul (tendsto_add_rsSum_stieltjesIntegralOn hT hf hv)
  have heq : (fun m : ℕ ↦ (c * f 0) * v 0 + rsSum T (fun t ↦ c * f t) v m) =
      fun m : ℕ ↦ c * (f 0 * v 0 + rsSum T f v m) := by
    ext m
    simp only [rsSum_def, mul_assoc, ← Finset.mul_sum]
    ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma stieltjesIntegralOn_sub_left {T : ℝ} (hT : 0 ≤ T) {f g v : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) (hg : ContinuousOn g (Set.Icc (0 : ℝ) T))
    (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) :
    stieltjesIntegralOn T (fun t ↦ f t - g t) v =
      stieltjesIntegralOn T f v - stieltjesIntegralOn T g v := by
  have hneg : ContinuousOn (fun t ↦ (-1 : ℝ) * g t) (Set.Icc (0 : ℝ) T) :=
    continuousOn_const.mul hg
  have heq : (fun t ↦ f t - g t) = fun t ↦ f t + ((-1 : ℝ) * g t) := by
    ext t; ring
  rw [heq, stieltjesIntegralOn_add_left hT hf hneg hv,
    stieltjesIntegralOn_smul_left hT (-1) hg hv]
  ring

lemma stieltjesIntegralOn_add_right {T : ℝ} (hT : 0 ≤ T) {f v w : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T))
    (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤)
    (hw : eVariationOn w (Set.Icc (0 : ℝ) T) < ⊤) :
    stieltjesIntegralOn T f (fun t ↦ v t + w t) =
      stieltjesIntegralOn T f v + stieltjesIntegralOn T f w := by
  have hvw : eVariationOn (fun t ↦ v t + w t) (Set.Icc (0 : ℝ) T) < ⊤ :=
    lt_of_le_of_lt (eVariationOn_add_le v w _) (ENNReal.add_lt_top.mpr ⟨hv, hw⟩)
  have h1 := tendsto_add_rsSum_stieltjesIntegralOn hT hf hvw
  have h2 := (tendsto_add_rsSum_stieltjesIntegralOn hT hf hv).add
    (tendsto_add_rsSum_stieltjesIntegralOn hT hf hw)
  have heq : (fun m : ℕ ↦ f 0 * (v 0 + w 0) + rsSum T f (fun t ↦ v t + w t) m) =
      fun m : ℕ ↦ (f 0 * v 0 + rsSum T f v m) + (f 0 * w 0 + rsSum T f w m) := by
    ext m
    have hsum : rsSum T f (fun t ↦ v t + w t) m = rsSum T f v m + rsSum T f w m := by
      simp only [rsSum_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma stieltjesIntegralOn_smul_right {T : ℝ} (hT : 0 ≤ T) (c : ℝ) {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T))
    (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) :
    stieltjesIntegralOn T f (fun t ↦ c * v t) = c * stieltjesIntegralOn T f v := by
  have hcv : eVariationOn (fun t ↦ c * v t) (Set.Icc (0 : ℝ) T) < ⊤ := by
    refine lt_of_le_of_lt (eVariationOn_fun_smul_le (f := fun _ ↦ c) (g := v)
      (C := (‖c‖₊ : ℝ≥0∞)) (D := ⊤)
      (fun _ _ ↦ by simp [eNorm_eq_nnNorm]) (fun _ _ ↦ le_top)) ?_
    have hconst : eVariationOn (fun _ : ℝ ↦ c) (Set.Icc (0 : ℝ) T) = 0 :=
      eVariationOn.constant_on (fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ by rw [← ha, ← hb])
    rw [hconst, mul_zero, add_zero]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hv
  have h1 := tendsto_add_rsSum_stieltjesIntegralOn hT hf hcv
  have h2 := (tendsto_const_nhds (x := c)).mul (tendsto_add_rsSum_stieltjesIntegralOn hT hf hv)
  have heq : (fun m : ℕ ↦ f 0 * (c * v 0) + rsSum T f (fun t ↦ c * v t) m) =
      fun m : ℕ ↦ c * (f 0 * v 0 + rsSum T f v m) := by
    ext m
    have hsum : rsSum T f (fun t ↦ c * v t) m = c * rsSum T f v m := by
      simp only [rsSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma stieltjesIntegralOn_sub_right {T : ℝ} (hT : 0 ≤ T) {f v w : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T))
    (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤)
    (hw : eVariationOn w (Set.Icc (0 : ℝ) T) < ⊤) :
    stieltjesIntegralOn T f (fun t ↦ v t - w t) =
      stieltjesIntegralOn T f v - stieltjesIntegralOn T f w := by
  have hw' : eVariationOn (fun t ↦ (-1 : ℝ) * w t) (Set.Icc (0 : ℝ) T) < ⊤ := by
    refine lt_of_le_of_lt (eVariationOn_fun_smul_le (f := fun _ ↦ (-1 : ℝ)) (g := w)
      (C := 1) (D := ⊤) (fun _ _ ↦ by simp [eNorm_eq_nnNorm]) (fun _ _ ↦ le_top)) ?_
    have hconst : eVariationOn (fun _ : ℝ ↦ (-1 : ℝ)) (Set.Icc (0 : ℝ) T) = 0 :=
      eVariationOn.constant_on (fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ by rw [← ha, ← hb])
    rw [hconst, mul_zero, add_zero, one_mul]
    exact hw
  have heq : (fun t ↦ v t - w t) = fun t ↦ v t + (-1 : ℝ) * w t := by
    ext t; ring
  rw [heq, stieltjesIntegralOn_add_right hT hf hv hw', stieltjesIntegralOn_smul_right hT (-1) hf hw]
  ring

lemma stieltjesIntegralOn_sum_right {T : ℝ} (hT : 0 ≤ T) {ι : Type*} (S : Finset ι)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) T))
    (v : ι → ℝ → ℝ) (hv : ∀ i ∈ S, eVariationOn (v i) (Set.Icc (0 : ℝ) T) < ⊤) :
    stieltjesIntegralOn T f (fun t ↦ ∑ i ∈ S, v i t) =
      ∑ i ∈ S, stieltjesIntegralOn T f (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, stieltjesIntegralOn_def, mul_zero, sub_self, Finset.sum_const_zero,
      zero_add]
    rw [tendsto_const_nhds.limUnder_eq]
  | @insert a S ha ih =>
    have hfn : (fun t ↦ ∑ i ∈ insert a S, v i t) = fun t ↦ v a t + ∑ i ∈ S, v i t := by
      ext t; exact Finset.sum_insert ha
    have hv_sum : eVariationOn (fun t ↦ ∑ i ∈ S, v i t) (Set.Icc (0 : ℝ) T) < ⊤ := by
      refine lt_of_le_of_lt (eVariationOn_sum_le S v (Set.Icc (0 : ℝ) T)) ?_
      exact ENNReal.sum_lt_top.mpr fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    rw [hfn, Finset.sum_insert ha,
      stieltjesIntegralOn_add_right hT hf (hv a (Finset.mem_insert_self a S)) hv_sum,
      ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)]

/-- Bound on `|stieltjesIntegralOn T f v|` in terms of `‖f‖_∞` on `[0, T]` and
`totalVariationOn T v`. -/
theorem abs_stieltjesIntegralOn_le {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) (hfC : ∀ t ∈ Set.Icc (0 : ℝ) T, |f t| ≤ C)
    (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) :
    |stieltjesIntegralOn T f v| ≤ C * (totalVariationOn T v).toReal := by
  have hlim : Tendsto (fun m : ℕ ↦ |f 0 * v 0 + rsSum T f v m|) atTop
      (𝓝 |stieltjesIntegralOn T f v|) :=
    continuous_abs.continuousAt.tendsto.comp (tendsto_add_rsSum_stieltjesIntegralOn hT hf hv)
  refine le_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
  have htv_eq : (totalVariationOn T v).toReal =
      |v 0| + (eVariationOn v (Set.Icc (0 : ℝ) T)).toReal := by
    rw [totalVariationOn_def, ENNReal.toReal_add ENNReal.ofReal_ne_top hv.ne,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [htv_eq, mul_add]
  have h0 : |f 0 * v 0| ≤ C * |v 0| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hfC 0 ⟨le_rfl, hT⟩) (abs_nonneg _)
  have hgrid : ∀ j : ℕ, j ≤ m + 1 →
      (j : ℝ) / ((m : ℝ) + 1) * T ∈ Set.Icc (0 : ℝ) T := fun j hj ↦ by
    constructor
    · positivity
    · have hj_le : (j : ℝ) ≤ (m : ℝ) + 1 := by
        have : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hdiv : (j : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hj_le (by positivity)
      calc (j : ℝ) / ((m : ℝ) + 1) * T ≤ 1 * T := mul_le_mul_of_nonneg_right hdiv hT
        _ = T := one_mul T
  have hsum : |rsSum T f v m| ≤ C * (eVariationOn v (Set.Icc (0 : ℝ) T)).toReal := by
    rw [rsSum_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (m + 1),
            |f ((k : ℝ) / ((m : ℝ) + 1) * T) *
              (v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T))|
        ≤ ∑ k ∈ Finset.range (m + 1),
            C * |v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T)| := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact hfC _ (hgrid k (Finset.mem_range.mp hk).le)
      _ = C * ∑ k ∈ Finset.range (m + 1),
            |v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C * (eVariationOn v (Set.Icc (0 : ℝ) T)).toReal := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          let u : ℕ → ℝ := fun j ↦ if j ≤ m + 1 then (j : ℝ) / ((m : ℝ) + 1) * T else T
          have hu_mono : Monotone u := fun a b hab ↦ by
            by_cases ha : a ≤ m + 1 <;> by_cases hb : b ≤ m + 1 <;>
              simp only [u, ha, hb, ↓reduceIte]
            · gcongr
            · exact (hgrid a ha).2
            · exfalso; omega
            · exact le_rfl
          have hu_Icc : ∀ j : ℕ, u j ∈ Set.Icc (0 : ℝ) T := fun j ↦ by
            by_cases hj : j ≤ m + 1 <;> simp only [u, hj, ↓reduceIte]
            · exact hgrid j hj
            · exact ⟨hT, le_rfl⟩
          have heq : (∑ k ∈ Finset.range (m + 1),
              |v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T)|) =
              ∑ k ∈ Finset.range (m + 1), |v (u (k + 1)) - v (u k)| := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            have h1 : k ≤ m + 1 := by omega
            have h2 : k + 1 ≤ m + 1 := by omega
            simp [u, h1, h2, Nat.cast_add, Nat.cast_one]
          rw [heq]
          exact sum_abs_monotone_le_eVariationOn hv hu_mono hu_Icc
  exact (abs_add_le _ _).trans (add_le_add h0 hsum)

/-- Stieltjes integral of a continuous function against the indicator `1_{[a, ∞)}` for
`a ∈ [0, T]` equals `f a`. -/
theorem stieltjesIntegralOn_indicator_Ici {T a : ℝ} (hT : 0 ≤ T) (ha : a ∈ Set.Icc (0 : ℝ) T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) :
    stieltjesIntegralOn T f (fun t ↦ if a ≤ t then 1 else 0) = f a := by
  let v : ℝ → ℝ := fun t ↦ if a ≤ t then 1 else 0
  have hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤ :=
    lt_of_le_of_lt (eVariationOn_indicator_Ici_le a 1 _) ENNReal.ofReal_lt_top
  rcases eq_or_lt_of_le ha.1 with ha0 | ha_pos
  · have hv1 : ∀ t : ℝ, 0 ≤ t → v t = 1 := fun t ht ↦ by simp [v, ← ha0, ht]
    have hsum_zero : ∀ m : ℕ, rsSum T f v m = 0 := fun m ↦ by
      rw [rsSum_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h1 : 0 ≤ (k : ℝ) / ((m : ℝ) + 1) * T := by positivity
      have h2 : 0 ≤ ((k : ℝ) + 1) / ((m : ℝ) + 1) * T := by positivity
      rw [hv1 _ h1, hv1 _ h2, sub_self, mul_zero]
    have h0 : v 0 = 1 := hv1 0 le_rfl
    have h1 := tendsto_add_rsSum_stieltjesIntegralOn hT hf hv
    simp_rw [hsum_zero, h0, mul_one, add_zero] at h1
    have heq := tendsto_nhds_unique h1 tendsto_const_nhds
    simpa [v, ← ha0] using heq
  · have hT_pos : 0 < T := lt_of_lt_of_le ha_pos ha.2
    have h0 : v 0 = 0 := by simp [v, ha_pos]
    let seq : ℕ → ℝ := fun m ↦ f 0 * v 0 + rsSum T f v m
    have h1 := tendsto_add_rsSum_stieltjesIntegralOn hT hf hv
    have h2 : Tendsto seq atTop (𝓝 (f a)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      rcases Metric.continuousOn_iff.mp hf a ha ε hε with ⟨δ, hδ, hδ_cont⟩
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hδ hT_pos)
      refine Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
      let S : Finset ℕ := (Finset.range (m + 1)).filter fun k ↦
        (k : ℝ) / ((m : ℝ) + 1) * T < a ∧ a ≤ ((k : ℝ) + 1) / ((m : ℝ) + 1) * T
      have hS_ne : S.Nonempty := by
        let k₀ := Nat.ceil (a / T * ((m : ℝ) + 1)) - 1
        have hratio_pos : 0 < a / T * ((m : ℝ) + 1) := by positivity
        have hratio_le : a / T * ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := by
          have haT : a / T ≤ 1 := (div_le_one hT_pos).mpr ha.2
          linarith [mul_le_mul_of_nonneg_right haT (by positivity : 0 ≤ (m : ℝ) + 1)]
        have hk₀_mem : k₀ ∈ S := by
          have hceil_pos : 1 ≤ Nat.ceil (a / T * ((m : ℝ) + 1)) :=
            Nat.one_le_ceil_iff.mpr hratio_pos
          have hceil_le : Nat.ceil (a / T * ((m : ℝ) + 1)) ≤ m + 1 := by
            rw [Nat.ceil_le]
            simpa [Nat.cast_add, Nat.cast_one] using hratio_le
          have hk₀_lt_m1 : k₀ < m + 1 := by omega
          have hk₀_succ : k₀ + 1 = Nat.ceil (a / T * ((m : ℝ) + 1)) := by omega
          have hlt_left : (k₀ : ℝ) < a / T * ((m : ℝ) + 1) := by
            by_contra hge
            push Not at hge
            have : Nat.ceil (a / T * ((m : ℝ) + 1)) ≤ k₀ := Nat.ceil_le.mpr hge
            omega
          have hle_right : a / T * ((m : ℝ) + 1) ≤ (k₀ : ℝ) + 1 := by
            have := Nat.le_ceil (a / T * ((m : ℝ) + 1))
            rw [← hk₀_succ] at this
            simpa [Nat.cast_add, Nat.cast_one] using this
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₀_lt_m1, ?_, ?_⟩
          · calc (k₀ : ℝ) / ((m : ℝ) + 1) * T
                < (a / T * ((m : ℝ) + 1)) / ((m : ℝ) + 1) * T := by gcongr
              _ = a := by field_simp [hT_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
          · calc a = (a / T * ((m : ℝ) + 1)) / ((m : ℝ) + 1) * T := by
                  field_simp [hT_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
              _ ≤ ((k₀ : ℝ) + 1) / ((m : ℝ) + 1) * T := by gcongr
        exact ⟨k₀, hk₀_mem⟩
      rcases hS_ne with ⟨k₀, hk₀_mem⟩
      have hk₀_prop := (Finset.mem_filter.mp hk₀_mem).2
      have hseq_eq : seq m = f ((k₀ : ℝ) / ((m : ℝ) + 1) * T) := by
        dsimp only [seq]
        rw [h0, mul_zero, zero_add, rsSum_def]
        rw [Finset.sum_eq_single k₀]
        · simp [v, not_le.mpr hk₀_prop.1, hk₀_prop.2]
        · intro k _ hk_ne
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have hk1 : ((k : ℝ) + 1) / ((m : ℝ) + 1) * T ≤ (k₀ : ℝ) / ((m : ℝ) + 1) * T := by
              gcongr
              exact_mod_cast hlt
            have h1 : ¬ a ≤ (k : ℝ) / ((m : ℝ) + 1) * T := not_le.mpr (by
              have hkk : (k : ℝ) / ((m : ℝ) + 1) * T ≤ (k₀ : ℝ) / ((m : ℝ) + 1) * T := by gcongr
              exact lt_of_le_of_lt hkk hk₀_prop.1)
            have h2 : ¬ a ≤ ((k : ℝ) + 1) / ((m : ℝ) + 1) * T :=
              not_le.mpr (lt_of_le_of_lt hk1 hk₀_prop.1)
            simp [v, h1, h2]
          · have hk_ge : ((k₀ : ℝ) + 1) / ((m : ℝ) + 1) * T ≤ (k : ℝ) / ((m : ℝ) + 1) * T := by
              gcongr
              exact_mod_cast hgt
            have h1 : a ≤ (k : ℝ) / ((m : ℝ) + 1) * T := hk₀_prop.2.trans hk_ge
            have h2 : a ≤ ((k : ℝ) + 1) / ((m : ℝ) + 1) * T :=
              h1.trans (by gcongr; linarith)
            simp [v, h1, h2]
        · intro h; exact absurd (Finset.mem_filter.mp hk₀_mem).1 h
      rw [hseq_eq]
      have hk₀_Icc : (k₀ : ℝ) / ((m : ℝ) + 1) * T ∈ Set.Icc (0 : ℝ) T :=
        ⟨by positivity, hk₀_prop.1.le.trans ha.2⟩
      have hdist : dist ((k₀ : ℝ) / ((m : ℝ) + 1) * T) a < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hk₀_prop.1)]
        have hstep_le : a - (k₀ : ℝ) / ((m : ℝ) + 1) * T ≤ T / ((m : ℝ) + 1) := by
          have : ((k₀ : ℝ) + 1) / ((m : ℝ) + 1) * T - (k₀ : ℝ) / ((m : ℝ) + 1) * T =
              T / ((m : ℝ) + 1) := by ring
          linarith [hk₀_prop.2]
        have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hm) le_rfl)
        have h2 : T / ((m : ℝ) + 1) < δ := by
          calc T / ((m : ℝ) + 1) = T * (1 / ((m : ℝ) + 1)) := by ring
            _ < T * (δ / T) := mul_lt_mul_of_pos_left (h1.trans_lt hM) hT_pos
            _ = δ := mul_div_cancel₀ δ hT_pos.ne'
        linarith
      exact hδ_cont _ hk₀_Icc hdist
    exact tendsto_nhds_unique h1 h2

lemma stieltjesIntegralOn_const (T c : ℝ) (f : ℝ → ℝ) :
    stieltjesIntegralOn T f (fun _ ↦ c) = f 0 * c := by
  rw [stieltjesIntegralOn_def]
  simp only [sub_self, mul_zero, Finset.sum_const_zero]
  rw [tendsto_const_nhds.limUnder_eq, add_zero]

/-- Evaluation of `stieltjesIntegralOn T f (stepCadlag τ c)` when `τ` takes values in `[0, T]`. -/
theorem stieltjesIntegralOn_stepCadlag {T : ℝ} (hT : 0 ≤ T) {n : ℕ}
    (τ c : Fin (n + 1) → ℝ) (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) T)) :
    stieltjesIntegralOn T f (stepCadlag τ c) =
      f 0 * c 0 + ∑ j : Fin n, (c j.succ - c j.castSucc) * f (τ j.succ) := by
  let v₀ : ℝ → ℝ := fun _ ↦ c 0
  let vstep : Fin n → ℝ → ℝ := fun j t ↦
    (c j.succ - c j.castSucc) * (if τ j.succ ≤ t then 1 else 0)
  have hfn : stepCadlag τ c = fun t ↦ v₀ t + ∑ j : Fin n, vstep j t := by
    ext t
    rw [stepCadlag_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : τ j.succ ≤ t <;> simp [vstep, h]
  have hv₀ : eVariationOn v₀ (Set.Icc (0 : ℝ) T) < ⊤ := by
    rw [eVariationOn.constant_on (fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ by rw [← ha, ← hb])]
    exact bot_lt_top
  have hvstep : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      eVariationOn (vstep j) (Set.Icc (0 : ℝ) T) < ⊤ := fun j _ ↦ by
    have heq : vstep j = fun t ↦ if τ j.succ ≤ t then c j.succ - c j.castSucc else 0 := by
      ext t; by_cases h : τ j.succ ≤ t <;> simp [vstep, h]
    rw [heq]
    exact lt_of_le_of_lt (eVariationOn_indicator_Ici_le _ _ _) ENNReal.ofReal_lt_top
  have hsum_var : eVariationOn (fun t ↦ ∑ j : Fin n, vstep j t) (Set.Icc (0 : ℝ) T) < ⊤ :=
    lt_of_le_of_lt (eVariationOn_sum_le Finset.univ vstep _)
      (ENNReal.sum_lt_top.mpr fun j hj ↦ hvstep j hj)
  rw [hfn, stieltjesIntegralOn_add_right hT hf hv₀ hsum_var, stieltjesIntegralOn_const,
    stieltjesIntegralOn_sum_right hT Finset.univ hf vstep hvstep]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hind_var : eVariationOn (fun t ↦ if τ j.succ ≤ t then (1 : ℝ) else 0)
      (Set.Icc (0 : ℝ) T) < ⊤ :=
    lt_of_le_of_lt (eVariationOn_indicator_Ici_le _ 1 _) ENNReal.ofReal_lt_top
  rw [show vstep j = fun t ↦ (c j.succ - c j.castSucc) * (if τ j.succ ≤ t then 1 else 0) from rfl,
    stieltjesIntegralOn_smul_right hT _ hf hind_var,
    stieltjesIntegralOn_indicator_Ici hT (hτ j.succ) hf]

end StieltjesLinearityAndStep

section IntegrationByPartsAndVariation

private lemma continuousOn_abs_bddAbove {T : ℝ} (_hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, |g s| ≤ M := by
  have hbdd : BddAbove ((fun s : ℝ ↦ |g s|) '' Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.bddAbove_image hg.abs
  refine ⟨max (sSup ((fun s : ℝ ↦ |g s|) '' Set.Icc (0 : ℝ) T)) 0, le_max_right _ _, fun s hs ↦ ?_⟩
  exact (le_csSup hbdd ⟨s, hs, rfl⟩).trans (le_max_left _ _)

private lemma abel_summation_zero_end (A B : ℕ → ℝ) (N : ℕ) (hAN : A N = 0) :
    A 0 * B 0 + ∑ k ∈ Finset.range N, A k * (B (k + 1) - B k) =
      ∑ k ∈ Finset.range N, (A k - A (k + 1)) * B (k + 1) := by
  have hgen : ∀ n : ℕ,
      A 0 * B 0 + ∑ k ∈ Finset.range n, A k * (B (k + 1) - B k) =
        (∑ k ∈ Finset.range n, (A k - A (k + 1)) * B (k + 1)) + A n * B n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have hN := hgen N
  rw [hAN, zero_mul, add_zero] at hN
  exact hN

/-- Integration by parts: for `g` continuous on `[0, T]` (`0 ≤ T`) and `G(t) = ∫ s in t..T, g s`,
`stieltjesIntegralOn T G v = ∫ s in (0 : ℝ)..T, g s * v s` whenever `v` is càdlàg on `[0, T]` with
finite total variation. -/
theorem stieltjesIntegralOn_integral_tail {T : ℝ} (hT : 0 ≤ T) {g v : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) T))
    (hv_cad : IsCadlagOn T v) (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) :
    ContinuousOn (fun t ↦ ∫ s in t..T, g s) (Set.Icc (0 : ℝ) T) ∧
      stieltjesIntegralOn T (fun t ↦ ∫ s in t..T, g s) v = ∫ s in (0 : ℝ)..T, g s * v s := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in t..T, g s
  obtain ⟨Mg, hMg, hMg_bound⟩ := continuousOn_abs_bddAbove hT hg
  have hg_int : IntervalIntegrable g volume 0 T := hg.intervalIntegrable_of_Icc hT
  have hG_diff : ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ w ∈ Set.Icc (0 : ℝ) T,
      G u - G w = ∫ s in u..w, g s := by
    intro u hu w hw
    have huw : IntervalIntegrable g volume u w :=
      hg_int.mono_set (Set.uIcc_subset_uIcc (Set.uIcc_of_le hT ▸ hu) (Set.uIcc_of_le hT ▸ hw))
    have hwT : IntervalIntegrable g volume w T :=
      hg_int.mono_set (Set.uIcc_subset_uIcc (Set.uIcc_of_le hT ▸ hw) Set.right_mem_uIcc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals huw hwT
    change (∫ s in u..T, g s) - (∫ s in w..T, g s) = ∫ s in u..w, g s
    linarith
  have hG_lip : ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ w ∈ Set.Icc (0 : ℝ) T,
      |G u - G w| ≤ Mg * |u - w| := by
    intro u hu w hw
    rw [hG_diff u hu w hw]
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := u) (b := w) (C := Mg)
        fun s hs ↦ by
          have hs_sub : Set.uIoc u w ⊆ Set.Icc (0 : ℝ) T := fun y hy ↦
            Set.uIcc_of_le hT ▸ Set.uIcc_subset_uIcc (Set.uIcc_of_le hT ▸ hu)
              (Set.uIcc_of_le hT ▸ hw) (Set.uIoc_subset_uIcc hy)
          exact hMg_bound s (hs_sub hs)
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) T) := by
    refine Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ?_
    refine ⟨ε / (Mg + 1), by positivity, fun u hu hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hG_lip u hu t ht
    calc |G u - G t| ≤ Mg * |u - t| := h1
      _ < (Mg + 1) * (ε / (Mg + 1)) := by
          by_cases hMg0 : Mg = 0
          · subst hMg0; simpa using hε
          · have hMg_pos : 0 < Mg := lt_of_le_of_ne hMg (Ne.symm hMg0)
            calc Mg * |u - t| < Mg * (ε / (Mg + 1)) := mul_lt_mul_of_pos_left hdist hMg_pos
              _ < (Mg + 1) * (ε / (Mg + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  refine ⟨hG_cont, ?_⟩
  have hgv_int : IntervalIntegrable (fun s ↦ g s * v s) volume 0 T := by
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
    have : IsFiniteMeasure μ := by
      constructor
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_Ioc_lt_top
    have hv_int : IntervalIntegrable v volume 0 T := intervalIntegrable_of_isCadlagOn hT hv_cad
    have hg_aesm : AEStronglyMeasurable g μ :=
      (hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hv_aesm : AEStronglyMeasurable v μ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hv_int).aestronglyMeasurable
    have hbdd : ∀ᵐ s ∂μ, ‖g s * v s‖ ≤ Mg * uniformNormOn T v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hMg_bound s hs_Icc)
        (abs_le_uniformNormOn_of_isCadlagOn hT hv_cad hs_Icc)
        (abs_nonneg _) hMg
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (MeasureTheory.Integrable.of_bound (hg_aesm.mul hv_aesm) (Mg * uniformNormOn T v) hbdd)
  have hlim1 := tendsto_add_rsSum_stieltjesIntegralOn hT hG_cont hv
  have hlim2 : Tendsto (fun m : ℕ ↦ G 0 * v 0 + rsSum T G v m) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, g s * v s)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let V := (eVariationOn v (Set.Icc (0 : ℝ) T)).toReal
    have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · refine Filter.eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩
      have hG0 : G 0 = 0 := intervalIntegral.integral_same
      have hsum0 : rsSum 0 G v m = 0 := by simp [rsSum_def]
      simp [hG0, hsum0, intervalIntegral.integral_same, hε]
    · obtain ⟨M, hM⟩ := exists_nat_one_div_lt
        (div_pos hε (mul_pos (by positivity : 0 < (Mg + 1) * (V + 1)) hT_pos))
      refine Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
      let t : ℕ → ℝ := fun k ↦ (k : ℝ) / ((m : ℝ) + 1) * T
      have ht_mono : Monotone t := fun a b hab ↦ by dsimp only [t]; gcongr
      have ht_Icc : ∀ k ≤ m + 1, t k ∈ Set.Icc (0 : ℝ) T := fun k hk ↦ by
        dsimp only [t]
        refine ⟨by positivity, ?_⟩
        have hk_le : (k : ℝ) ≤ (m : ℝ) + 1 := by
          have : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk
          simpa [Nat.cast_add, Nat.cast_one] using this
        have hdiv : (k : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk_le (by positivity)
        calc (k : ℝ) / ((m : ℝ) + 1) * T ≤ 1 * T := mul_le_mul_of_nonneg_right hdiv hT
          _ = T := one_mul T
      have ht0 : t 0 = 0 := by simp [t]
      have ht_top : t (m + 1) = T := by
        dsimp only [t]
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [div_self hm1, one_mul]
      have hGT : G (t (m + 1)) = 0 := by rw [ht_top]; exact intervalIntegral.integral_same
      have hlhs : G 0 * v 0 + rsSum T G v m =
          ∑ k ∈ Finset.range (m + 1), (G (t k) - G (t (k + 1))) * v (t (k + 1)) := by
        have h1 : G 0 * v 0 = G (t 0) * v (t 0) := by rw [ht0]
        have h2 : rsSum T G v m =
            ∑ k ∈ Finset.range (m + 1), G (t k) * (v (t (k + 1)) - v (t k)) := by
          rw [rsSum_def]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [t, Nat.cast_add, Nat.cast_one]
        rw [h1, h2]
        exact abel_summation_zero_end (fun k ↦ G (t k)) (fun k ↦ v (t k)) (m + 1) hGT
      have hsum_approx : ∑ k ∈ Finset.range (m + 1),
          (G (t k) - G (t (k + 1))) * v (t (k + 1)) =
          ∑ k ∈ Finset.range (m + 1), ∫ s in (t k)..(t (k + 1)), g s * v (t (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [hG_diff (t k) (ht_Icc k hk.le) (t (k + 1)) (ht_Icc (k + 1) hk)]
        exact (intervalIntegral.integral_mul_const _ _).symm
      have hrhs : ∫ s in (0 : ℝ)..T, g s * v s =
          ∑ k ∈ Finset.range (m + 1), ∫ s in (t k)..(t (k + 1)), g s * v s := by
        have hsum := intervalIntegral.sum_integral_adjacent_intervals
          (f := fun s ↦ g s * v s) (a := t) (n := m + 1) fun k hk ↦
            hgv_int.mono_set (Set.uIcc_subset_uIcc
              (by simpa [Set.uIcc_of_le hT] using ht_Icc k hk.le)
              (by simpa [Set.uIcc_of_le hT] using ht_Icc (k + 1) hk))
        rw [ht0, ht_top] at hsum
        exact hsum.symm
      have hsub_sum : (G 0 * v 0 + rsSum T G v m) - ∫ s in (0 : ℝ)..T, g s * v s =
          ∑ k ∈ Finset.range (m + 1),
            ∫ s in (t k)..(t (k + 1)), (g s * v (t (k + 1)) - g s * v s) := by
        rw [hlhs, hsum_approx, hrhs, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hint1 : IntervalIntegrable (fun s ↦ g s * v (t (k + 1))) volume (t k) (t (k + 1)) :=
          (hg_int.mono_set (Set.uIcc_subset_uIcc
            (by simpa [Set.uIcc_of_le hT] using ht_Icc k hk.le)
            (by simpa [Set.uIcc_of_le hT] using ht_Icc (k + 1) hk))).mul_const _
        have hint2 : IntervalIntegrable (fun s ↦ g s * v s) volume (t k) (t (k + 1)) :=
          hgv_int.mono_set (Set.uIcc_subset_uIcc
            (by simpa [Set.uIcc_of_le hT] using ht_Icc k hk.le)
            (by simpa [Set.uIcc_of_le hT] using ht_Icc (k + 1) hk))
        exact (intervalIntegral.integral_sub hint1 hint2).symm
      let Vpiece : ℕ → ℝ := fun k ↦ (eVariationOn v (Set.Icc (t k) (t (k + 1)))).toReal
      have hv_piece_lt : ∀ k ≤ m, eVariationOn v (Set.Icc (t k) (t (k + 1))) < ⊤ := fun k hk ↦
        lt_of_le_of_lt (eVariationOn.mono v (Set.Icc_subset_Icc
          (ht_Icc k (by omega)).1 (ht_Icc (k + 1) (by omega)).2)) hv
      have hterm_le : ∀ k ∈ Finset.range (m + 1),
          |∫ s in (t k)..(t (k + 1)), (g s * v (t (k + 1)) - g s * v s)| ≤
            Mg * (T / ((m : ℝ) + 1)) * Vpiece k := by
        intro k hk
        rw [Finset.mem_range] at hk
        have htk_le : t k ≤ t (k + 1) := ht_mono (Nat.le_succ k)
        have hlen : |t (k + 1) - t k| = T / ((m : ℝ) + 1) := by
          rw [abs_of_nonneg (sub_nonneg.mpr htk_le)]
          dsimp only [t]; push_cast; ring
        calc |∫ s in (t k)..(t (k + 1)), (g s * v (t (k + 1)) - g s * v s)|
            ≤ (Mg * Vpiece k) * |t (k + 1) - t k| := by
              rw [← Real.norm_eq_abs]
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
              have hs' : s ∈ Set.Ioc (t k) (t (k + 1)) := by
                simpa [Set.uIoc_of_le htk_le] using hs
              have hs_Icc : s ∈ Set.Icc (0 : ℝ) T :=
                ⟨(ht_Icc k hk.le).1.trans hs'.1.le, hs'.2.trans (ht_Icc (k + 1) hk).2⟩
              have hgs : |g s| ≤ Mg := hMg_bound s hs_Icc
              have hvs : |v (t (k + 1)) - v s| ≤ Vpiece k := by
                have hpair : eVariationOn v (Set.Icc (t k) (t (k + 1))) ≥
                    edist (v (t (k + 1))) (v s) := by
                  let u : ℕ → ℝ := fun i ↦ if i = 0 then s else t (k + 1)
                  have hu_mono : Monotone u := by
                    intro a b hab
                    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
                      simp only [u, ha, hb, ↓reduceIte]
                    · exact le_rfl
                    · exact hs'.2
                    · exfalso; omega
                    · exact le_rfl
                  have hu_Icc : ∀ i : ℕ, u i ∈ Set.Icc (t k) (t (k + 1)) := fun i ↦ by
                    by_cases hi : i = 0 <;> simp only [u, hi, ↓reduceIte]
                    · exact ⟨hs'.1.le, hs'.2⟩
                    · exact ⟨htk_le, le_rfl⟩
                  have hsum := eVariationOn.sum_le (f := v) (s := Set.Icc (t k) (t (k + 1)))
                    (n := 1) hu_mono hu_Icc
                  simpa [u] using hsum
                have hle_ofReal : ENNReal.ofReal |v (t (k + 1)) - v s| ≤
                    eVariationOn v (Set.Icc (t k) (t (k + 1))) := by
                  simpa [edist_dist, Real.dist_eq] using hpair
                exact ENNReal.ofReal_le_iff_le_toReal (hv_piece_lt k (by omega)).ne |>.mp hle_ofReal
              calc ‖g s * v (t (k + 1)) - g s * v s‖
                  = |g s| * |v (t (k + 1)) - v s| := by
                    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
                _ ≤ Mg * Vpiece k := mul_le_mul hgs hvs (abs_nonneg _) hMg
          _ = Mg * (T / ((m : ℝ) + 1)) * Vpiece k := by rw [hlen]; ring
      have hVsum : ∑ k ∈ Finset.range (m + 1), Vpiece k ≤ V := by
        have hadd_enn : ∀ N ≤ m + 1,
            (∑ k ∈ Finset.range N, eVariationOn v (Set.Icc (t k) (t (k + 1)))) =
              eVariationOn v (Set.Icc (t 0) (t N)) := by
          intro N hN
          induction N with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            exact (eVariationOn.constant_on fun x hx y hy ↦ by
              rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
              rw [le_antisymm hx'.2 hx'.1, le_antisymm hy'.2 hy'.1]).symm
          | succ N ih =>
            rw [Finset.sum_range_succ, ih (by omega)]
            have h1 := eVariationOn.Icc_add_Icc v (s := Set.univ) (ht_mono (Nat.zero_le N))
              (ht_mono (Nat.le_succ N)) (Set.mem_univ (t N))
            simpa only [Set.univ_inter] using h1
        have hfull : (∑ k ∈ Finset.range (m + 1), eVariationOn v (Set.Icc (t k) (t (k + 1)))) =
            eVariationOn v (Set.Icc (0 : ℝ) T) := by
          rw [hadd_enn (m + 1) le_rfl, ht0, ht_top]
        have hcast : ∀ N ≤ m + 1,
            ∑ k ∈ Finset.range N, Vpiece k =
              (∑ k ∈ Finset.range N, eVariationOn v (Set.Icc (t k) (t (k + 1)))).toReal := by
          intro N hN
          induction N with
          | zero => simp
          | succ N ih =>
            have hlt1 : (∑ k ∈ Finset.range N, eVariationOn v (Set.Icc (t k) (t (k + 1)))) < ⊤ := by
              rw [hadd_enn N (by omega)]
              exact lt_of_le_of_lt (eVariationOn.mono v (Set.Icc_subset_Icc
                (ht_Icc 0 (by omega)).1 (ht_Icc N (by omega)).2)) hv
            have hlt2 := hv_piece_lt N (by omega)
            rw [Finset.sum_range_succ, Finset.sum_range_succ,
              ENNReal.toReal_add hlt1.ne hlt2.ne, ih (by omega)]
        rw [hcast (m + 1) le_rfl, hfull]
      rw [Real.dist_eq, hsub_sum]
      calc |∑ k ∈ Finset.range (m + 1),
              ∫ s in (t k)..(t (k + 1)), (g s * v (t (k + 1)) - g s * v s)|
          ≤ ∑ k ∈ Finset.range (m + 1),
              |∫ s in (t k)..(t (k + 1)), (g s * v (t (k + 1)) - g s * v s)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (m + 1), Mg * (T / ((m : ℝ) + 1)) * Vpiece k :=
            Finset.sum_le_sum hterm_le
        _ = Mg * (T / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 1), Vpiece k :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Mg * (T / ((m : ℝ) + 1)) * V :=
            mul_le_mul_of_nonneg_left hVsum (by positivity)
        _ < (Mg + 1) * (T / ((m : ℝ) + 1)) * (V + 1) := by
            have h1 : Mg * (T / ((m : ℝ) + 1)) * V ≤ Mg * (T / ((m : ℝ) + 1)) * (V + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
            have h2 : Mg * (T / ((m : ℝ) + 1)) * (V + 1) <
                (Mg + 1) * (T / ((m : ℝ) + 1)) * (V + 1) := by
              nlinarith [div_pos hT_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
            exact h1.trans_lt h2
        _ < ε := by
            have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hm) le_rfl)
            have h2 := h1.trans_lt hM
            have h3 : T / ((m : ℝ) + 1) < ε / ((Mg + 1) * (V + 1)) := by
              calc T / ((m : ℝ) + 1) = T * (1 / ((m : ℝ) + 1)) := by ring
                _ < T * (ε / ((Mg + 1) * (V + 1) * T)) :=
                    mul_lt_mul_of_pos_left h2 hT_pos
                _ = ε / ((Mg + 1) * (V + 1)) := by
                    field_simp [hT_pos.ne']
            calc (Mg + 1) * (T / ((m : ℝ) + 1)) * (V + 1)
                = ((Mg + 1) * (V + 1)) * (T / ((m : ℝ) + 1)) := by ring
              _ < ((Mg + 1) * (V + 1)) * (ε / ((Mg + 1) * (V + 1))) :=
                  mul_lt_mul_of_pos_left h3 (by positivity)
              _ = ε := mul_div_cancel₀ ε (by positivity)
  exact tendsto_nhds_unique hlim1 hlim2

/-- Right-continuity of total variation: for a càdlàg finite-variation function `v` on `[0, T]`,
`V_{[a, b]}(v)` becomes arbitrarily small for `b ∈ (a, T]` close to `a ∈ [0, T)`. -/
theorem eVariationOn_tendsto_zero_right {T a ε : ℝ} (_hT : 0 ≤ T) (ha : a ∈ Set.Ico (0 : ℝ) T)
    (hε : 0 < ε) {v : ℝ → ℝ} (hv_cad : IsCadlagOn T v)
    (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤) :
    ∃ b ∈ Set.Ioc a T, (eVariationOn v (Set.Icc a b)).toReal < ε := by
  have haT : a < T := ha.2
  have hv_aT : eVariationOn v (Set.Icc a T) < ⊤ :=
    lt_of_le_of_lt (eVariationOn.mono v (Set.Icc_subset_Icc ha.1 le_rfl)) hv
  have hrc := ((isCadlagOn_def T v).mp hv_cad).1 a ha
  have hcont_Ici : ContinuousWithinAt v (Set.Ici a) a := by
    rw [← Set.insert_Ioi, continuousWithinAt_insert_self]
    exact hrc
  have hIoc_eq : eVariationOn v (Set.Ioc a T) = eVariationOn v (Set.Icc a T) :=
    eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt hcont_Ici
  by_cases hle : eVariationOn v (Set.Ioc a T) ≤ ENNReal.ofReal (ε / 2)
  · refine ⟨T, ⟨haT, le_rfl⟩, ?_⟩
    have htoReal : (eVariationOn v (Set.Icc a T)).toReal ≤ ε / 2 := by
      rw [← hIoc_eq]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    linarith
  · push Not at hle
    have hv_Ioc_ne : eVariationOn v (Set.Ioc a T) ≠ ⊤ := (hIoc_eq ▸ hv_aT).ne
    have hIoc_pos : eVariationOn v (Set.Ioc a T) ≠ 0 := (bot_le.trans_lt hle).ne'
    have hlt_sup : eVariationOn v (Set.Ioc a T) - ENNReal.ofReal (ε / 2) <
        eVariationOn v (Set.Ioc a T) :=
      ENNReal.sub_lt_self hv_Ioc_ne hIoc_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rcases lt_iSup_iff.mp hlt_sup with ⟨p, hp⟩
    have hp0_ne : p.1 ≠ 0 := by
      intro hp0
      simp only [hp0, Finset.range_zero, Finset.sum_empty] at hp
      exact not_lt_of_ge bot_le hp
    let b : ℝ := p.2.1 0
    have hb_mem : b ∈ Set.Ioc a T := p.2.2.2 0
    have hb_Icc : ∀ i : ℕ, p.2.1 i ∈ Set.Icc b T := fun i ↦
      ⟨p.2.2.1 (Nat.zero_le i), (p.2.2.2 i).2⟩
    have hp_le_bT :
        (∑ i ∈ Finset.range p.1, edist (v (p.2.1 (i + 1))) (v (p.2.1 i))) ≤
          eVariationOn v (Set.Icc b T) :=
      eVariationOn.sum_le p.2.2.1 hb_Icc
    have hsub_lt : eVariationOn v (Set.Icc a T) - ENNReal.ofReal (ε / 2) <
        eVariationOn v (Set.Icc b T) := by
      rw [← hIoc_eq]
      exact lt_of_lt_of_le hp hp_le_bT
    have hadd_eq : eVariationOn v (Set.Icc a b) + eVariationOn v (Set.Icc b T) =
        eVariationOn v (Set.Icc a T) := by
      have h1 := eVariationOn.Icc_add_Icc v (s := Set.univ) hb_mem.1.le hb_mem.2 (Set.mem_univ b)
      simpa only [Set.univ_inter] using h1
    have hv_ab_lt : eVariationOn v (Set.Icc a b) < ⊤ :=
      lt_of_le_of_lt (eVariationOn.mono v (Set.Icc_subset_Icc le_rfl hb_mem.2)) hv_aT
    have hv_bT_lt : eVariationOn v (Set.Icc b T) < ⊤ :=
      lt_of_le_of_lt (eVariationOn.mono v (Set.Icc_subset_Icc hb_mem.1.le le_rfl)) hv_aT
    have htoReal_add :
        (eVariationOn v (Set.Icc a b)).toReal + (eVariationOn v (Set.Icc b T)).toReal =
          (eVariationOn v (Set.Icc a T)).toReal := by
      rw [← ENNReal.toReal_add hv_ab_lt.ne hv_bT_lt.ne, hadd_eq]
    have htoReal_diff :
        (eVariationOn v (Set.Icc a T)).toReal - ε / 2 < (eVariationOn v (Set.Icc b T)).toReal := by
      by_cases hnonneg : 0 ≤ (eVariationOn v (Set.Icc a T)).toReal - ε / 2
      · have hof : ENNReal.ofReal ((eVariationOn v (Set.Icc a T)).toReal - ε / 2) <
            eVariationOn v (Set.Icc b T) := by
          rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_toReal hv_aT.ne]
          exact hsub_lt
        have hlt := ENNReal.toReal_strict_mono hv_bT_lt.ne hof
        rwa [ENNReal.toReal_ofReal hnonneg] at hlt
      · push Not at hnonneg
        linarith [ENNReal.toReal_nonneg (a := eVariationOn v (Set.Icc b T))]
    refine ⟨b, hb_mem, ?_⟩
    linarith

end IntegrationByPartsAndVariation

end Papers.arxiv_2609_33841
