module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.SuperlinearWeight

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Limit-Passage Helpers for Truncated Becker--Döring Solutions

This module establishes the analytical limit-passage lemmas turning locally uniformly convergent
subsequences of finite-dimensional truncated Becker--Döring solutions (`TruncatedSolution`) into
global mild solutions (`IsGlobalMildSolution`) under standard Lean axioms.

## Main declarations

* `abs_sub_le_of_deriv_bound`: Lipschitz increment bound on $[0, \infty)$ from bounded derivatives.
* `omegaLe_split_filter`: decomposition of $\Omega_{\le N}$ into $\Omega_{\le M}$ and its tail.
* `flux_abs_le_bound`: uniform pointwise bound on quadratic-minus-linear reaction terms.
* `pass_ge2_mild`: limit passage in the mild integral equation for cluster sizes $r + s \ge 2$.
* `pass_integrable_W`: a.e. summability and Bochner integrability of the reaction series $W$ on
  compact time intervals $[0, t]$.
* `recover_monomer_eq`: recovery of the $(1, 0)$ and $(0, 1)$ monomer mild integral equations.

## Source correspondence

* Limit passage from finite-dimensional truncations underlying Theorem 1.2 (`mcBDCauchy`):
  `Introduction.tex` lines 76–78 (`arXiv:2609.29891v2`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal Interval

namespace Papers.arxiv_2609_29891

/-! ### Derivative Increment, Continuity, and Summation-by-Parts Helpers -/

/-- If $f : \mathbb{R} \to \mathbb{R}$ has derivative bounded in absolute value by $L$ at every
point of $[0, \infty)$, then $|f(t) - f(s)| \le L |t - s|$ for all $s, t \ge 0$. -/
lemma abs_sub_le_of_deriv_bound {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ L)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |f t - f s| ≤ L * |t - s| := by
  have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |f b - f a| ≤ L * (b - a) := fun a b ha hab ↦ by
    have hup : f b - f a ≤ L * (b - a) := by
      have ha' := antitoneOn_of_deriv_nonpos (convex_Icc a b)
        (fun x hx ↦ let ⟨_, hd, _⟩ := hf x (ha.trans hx.1)
          (hd.sub ((hasDerivAt_id x).const_mul L)).continuousAt.continuousWithinAt)
        (fun x hx ↦ let ⟨_, hd, _⟩ := hf x (ha.trans (interior_subset hx).1)
          (hd.sub ((hasDerivAt_id x).const_mul L)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          obtain ⟨d, hd, hle⟩ := hf x (ha.trans (interior_subset hx).1)
          have h := hd.sub ((hasDerivAt_id x).const_mul L); rw [mul_one] at h
          rw [h.deriv]; linarith [(abs_le.mp hle).2]
      have hcmp := ha' ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      change f b - L * b ≤ f a - L * a at hcmp; linarith
    have hlo : -(L * (b - a)) ≤ f b - f a := by
      have hm' := monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun x hx ↦ let ⟨_, hd, _⟩ := hf x (ha.trans hx.1)
          (hd.add ((hasDerivAt_id x).const_mul L)).continuousAt.continuousWithinAt)
        (fun x hx ↦ let ⟨_, hd, _⟩ := hf x (ha.trans (interior_subset hx).1)
          (hd.add ((hasDerivAt_id x).const_mul L)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          obtain ⟨d, hd, hle⟩ := hf x (ha.trans (interior_subset hx).1)
          have h := hd.add ((hasDerivAt_id x).const_mul L); rw [mul_one] at h
          rw [h.deriv]; linarith [(abs_le.mp hle).1]
      have hcmp := hm' ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      change f a + L * a ≤ f b + L * b at hcmp; linarith
    exact abs_le.mpr ⟨hlo, hup⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact h1 s t hs hst
  · rw [abs_sub_comm (f t), abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr hts)]; exact h1 t s ht hts

private lemma continuousOn_flux (a aDot b bDot : ℕ × ℕ → ℝ) {c : ℝ → ℕ × ℕ → ℝ} {A : Set ℝ}
    (hc : ∀ q ∈ Omega, ContinuousOn (fun τ ↦ c τ q) A) {q : ℕ × ℕ} (hq : q ∈ Omega) :
    ContinuousOn (fun τ ↦ fluxR a b (c τ) q) A ∧
    ContinuousOn (fun τ ↦ fluxS aDot bDot (c τ) q) A :=
  ⟨((continuousOn_const.mul (hc (1, 0) one_zero_mem_Omega)).mul (hc q hq)).sub
      (continuousOn_const.mul (hc (q.1 + 1, q.2) (succ_fst_mem_Omega q))),
   ((continuousOn_const.mul (hc (0, 1) zero_one_mem_Omega)).mul (hc q hq)).sub
      (continuousOn_const.mul (hc (q.1, q.2 + 1) (succ_snd_mem_Omega q)))⟩

private lemma continuousOn_cluster_rhs (a aDot b bDot : ℕ × ℕ → ℝ) {c : ℝ → ℕ × ℕ → ℝ}
    {A : Set ℝ} (hc : ∀ q ∈ Omega, ContinuousOn (fun τ ↦ c τ q) A) (p : ℕ × ℕ) :
    ContinuousOn (fun τ ↦ delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) A := by
  have hExt : ∀ F : ℝ → ℕ × ℕ → ℝ, (∀ q ∈ Omega, ContinuousOn (fun τ ↦ F τ q) A) →
      ∀ q, ContinuousOn (fun τ ↦ extOmega (F τ) q) A := fun F hF q ↦ by
    by_cases hq : 1 ≤ q.1 + q.2
    · simpa only [extOmega_of_mem hq] using hF q hq
    · exact continuousOn_const.congr fun τ _ ↦ by
        rw [extOmega_def, ite_eq_right_iff]; exact fun h ↦ absurd h hq
  have hR := hExt _ fun q hq ↦ (continuousOn_flux a aDot b bDot hc hq).1
  have hS := hExt _ fun q hq ↦ (continuousOn_flux a aDot b bDot hc hq).2
  refine ContinuousOn.add ?_ ?_
  · by_cases h0 : p.1 = 0
    · exact (hR p).congr fun τ _ ↦ by
        rw [delr_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), sub_zero]
    · exact ((hR p).sub (hR (p.1 - 1, p.2))).congr fun τ _ ↦ by
        rw [delr_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]; rfl
  · by_cases h0 : p.2 = 0
    · exact (hS p).congr fun τ _ ↦ by
        rw [dels_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), sub_zero]
    · exact ((hS p).sub (hS (p.1, p.2 - 1))).congr fun τ _ ↦ by
        rw [dels_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]; rfl

/-- Splits a sum over `omegaLe N` ($M \le N$) into `omegaLe M` and the annulus $M + 1 \le r + s$. -/
lemma omegaLe_split_filter {M N : ℕ} (hMN : M ≤ N) (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ omegaLe N, f p =
      (∑ p ∈ omegaLe M, f p) + ∑ p ∈ (omegaLe N).filter (fun p ↦ M + 1 ≤ p.1 + p.2), f p := by
  let S := (omegaLe N).filter (fun p ↦ M + 1 ≤ p.1 + p.2)
  have hun : omegaLe N = omegaLe M ∪ S := by
    ext p; simp only [S, Finset.mem_union, Finset.mem_filter, mem_omegaLe_iff]; omega
  have hdj : Disjoint (omegaLe M) S := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rw [mem_omegaLe_iff] at h1; rw [Finset.mem_filter] at h2; omega
  have h := Finset.sum_union hdj (f := f); rwa [← hun] at h

private lemma sum_omegaLe_delr_dels_parts (g J : ℕ × ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    -(∑ p ∈ omegaLe N, g p * delr J p) =
        (∑ q ∈ omegaLe (N - 1), delr g (q.1 + 1, q.2) * J q) - ∑ p ∈ omegaEq N, g p * J p ∧
    -(∑ p ∈ omegaLe N, g p * dels J p) =
        (∑ q ∈ omegaLe (N - 1), dels g (q.1, q.2 + 1) * J q) - ∑ p ∈ omegaEq N, g p * J p := by
  have hsumN : ∑ p ∈ omegaLe N, g p * J p =
      (∑ q ∈ omegaLe (N - 1), g q * J q) + ∑ p ∈ omegaEq N, g p * J p := by
    rw [show omegaLe N = omegaLe (N - 1) ∪ omegaEq N from by
      ext p; simp only [mem_omegaLe_iff, Finset.mem_union, mem_omegaEq_iff]; omega]
    exact Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rw [mem_omegaLe_iff] at h1; rw [mem_omegaEq_iff] at h2; omega)
  constructor
  · have hexp : ∑ p ∈ omegaLe N, g p * delr J p = (∑ p ∈ omegaLe N, g p * J p) -
        ∑ p ∈ omegaLe N, g p * (if p.1 = 0 then 0 else extOmega J (p.1 - 1, p.2)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p hp ↦ by
        rw [delr_def, extOmega_of_mem (mem_omegaLe_iff.mp hp).1]; ring
    have hfilt : (∑ p ∈ omegaLe N, g p * (if p.1 = 0 then 0 else extOmega J (p.1 - 1, p.2))) =
        ∑ p ∈ (omegaLe N).filter (fun p ↦ p.1 ≠ 0 ∧ 1 ≤ p.1 - 1 + p.2),
          g p * J (p.1 - 1, p.2) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : p.1 = 0; · simp [h1]
      by_cases h2 : (p.1 - 1, p.2) ∈ Omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), extOmega_of_mem h2,
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, mem_Omega_iff.mp h2⟩ h)]
      · simp [h1, show ¬ 1 ≤ p.1 - 1 + p.2 from fun h ↦ h2 (mem_Omega_iff.mpr h), extOmega_def]
    have hshift : ∑ p ∈ omegaLe N, g p * (if p.1 = 0 then 0 else extOmega J (p.1 - 1, p.2)) =
        ∑ q ∈ omegaLe (N - 1), g (q.1 + 1, q.2) * J q := by
      rw [hfilt]; symm
      refine Finset.sum_bij' (fun q _ ↦ (q.1 + 1, q.2)) (fun p _ ↦ (p.1 - 1, p.2))
        (fun q hq ↦ by rw [mem_omegaLe_iff] at hq
                       simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq]; omega)
        (fun p hp ↦ by simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp ⊢; omega)
        (fun _ _ ↦ by ext <;> simp)
        (fun p hp ↦ by simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp
                       exact Prod.ext (by omega) rfl) fun _ _ ↦ rfl
    have hd : ∑ q ∈ omegaLe (N - 1), g (q.1 + 1, q.2) * J q - ∑ q ∈ omegaLe (N - 1), g q * J q =
        ∑ q ∈ omegaLe (N - 1), delr g (q.1 + 1, q.2) * J q := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q hq ↦ by rw [delr_succ_fst g (mem_omegaLe_iff.mp hq).1]; ring
    linarith
  · have hexp : ∑ p ∈ omegaLe N, g p * dels J p = (∑ p ∈ omegaLe N, g p * J p) -
        ∑ p ∈ omegaLe N, g p * (if p.2 = 0 then 0 else extOmega J (p.1, p.2 - 1)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p hp ↦ by
        rw [dels_def, extOmega_of_mem (mem_omegaLe_iff.mp hp).1]; ring
    have hfilt : (∑ p ∈ omegaLe N, g p * (if p.2 = 0 then 0 else extOmega J (p.1, p.2 - 1))) =
        ∑ p ∈ (omegaLe N).filter (fun p ↦ p.2 ≠ 0 ∧ 1 ≤ p.1 + (p.2 - 1)),
          g p * J (p.1, p.2 - 1) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : p.2 = 0; · simp [h1]
      by_cases h2 : (p.1, p.2 - 1) ∈ Omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), extOmega_of_mem h2,
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, mem_Omega_iff.mp h2⟩ h)]
      · simp [h1, show ¬ 1 ≤ p.1 + (p.2 - 1) from fun h ↦ h2 (mem_Omega_iff.mpr h), extOmega_def]
    have hshift : ∑ p ∈ omegaLe N, g p * (if p.2 = 0 then 0 else extOmega J (p.1, p.2 - 1)) =
        ∑ q ∈ omegaLe (N - 1), g (q.1, q.2 + 1) * J q := by
      rw [hfilt]; symm
      refine Finset.sum_bij' (fun q _ ↦ (q.1, q.2 + 1)) (fun p _ ↦ (p.1, p.2 - 1))
        (fun q hq ↦ by rw [mem_omegaLe_iff] at hq
                       simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq]; omega)
        (fun p hp ↦ by simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp ⊢; omega)
        (fun _ _ ↦ by ext <;> simp)
        (fun p hp ↦ by simp only [Finset.mem_filter, mem_omegaLe_iff, ne_eq] at hp
                       exact Prod.ext rfl (by omega)) fun _ _ ↦ rfl
    have hd : ∑ q ∈ omegaLe (N - 1), g (q.1, q.2 + 1) * J q - ∑ q ∈ omegaLe (N - 1), g q * J q =
        ∑ q ∈ omegaLe (N - 1), dels g (q.1, q.2 + 1) * J q := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q hq ↦ by rw [dels_succ_snd g (mem_omegaLe_iff.mp hq).1]; ring
    linarith

private lemma tendsto_dyadic_avg {u : ℕ → ℝ} {L : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds L)) :
    Filter.Tendsto (fun M : ℕ ↦ (∑ N ∈ Finset.Ico M (2 * M), u N) / (M : ℝ))
      Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at hu ⊢; intro ε hε
  obtain ⟨K, hK⟩ := hu (ε / 2) (by positivity); refine ⟨max K 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM; have hMK : K ≤ M := (le_max_left _ _).trans hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hcard : (Finset.Ico M (2 * M)).card = M := by simp; omega
  have hsub : (∑ N ∈ Finset.Ico M (2 * M), u N) / (M : ℝ) - L =
      (∑ N ∈ Finset.Ico M (2 * M), (u N - L)) / (M : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, sub_div,
      mul_div_cancel_left₀ L hM_pos.ne']
  rw [Real.dist_eq, hsub, abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
  calc |∑ N ∈ Finset.Ico M (2 * M), (u N - L)|
      ≤ ∑ N ∈ Finset.Ico M (2 * M), |u N - L| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _N ∈ Finset.Ico M (2 * M), (ε / 2) := Finset.sum_le_sum fun N hN ↦
          le_of_lt (by simpa [Real.dist_eq] using hK N (hMK.trans (Finset.mem_Ico.mp hN).1))
    _ = (M : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ < ε * (M : ℝ) := by nlinarith

/-! ### Recovery of Monomer Equations, Cluster Limit Passage, and $W$-Integrability -/

/-- Recovers the Type I and Type II monomer mild integral equations on $[0, t]$ from exact mass
conservation, integrability of the reaction series $W$, and the cluster mild equations for
$r + s \ge 2$ via dyadic Cesàro averaging. -/
lemma recover_monomer_eq {a aDot b bDot c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ} {B : ℝ}
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (hcX : ∀ t ≥ 0, InXPlus (c t)) (hcB : ∀ t ≥ 0, bdNorm (c t) ≤ B)
    (hc0 : ∀ p ∈ Omega, c 0 p = c0 p)
    (hCont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (Set.Ici 0))
    (hMass : ∀ t ≥ 0, typeIMass (c t) = typeIMass c0 ∧ typeIIMass (c t) = typeIIMass c0)
    (hW : ∀ t ≥ 0,
      (∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
        Summable (fun p : Omega ↦ (a p.1 + aDot p.1) * c τ p.1 +
          b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
          bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) ∧
      MeasureTheory.IntegrableOn (fun τ ↦ ∑' p : Omega, ((a p.1 + aDot p.1) * c τ p.1 +
        b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
        bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) (Set.Icc 0 t) MeasureTheory.volume)
    (hge2 : ∀ t ≥ 0, ∀ p : ℕ × ℕ, 2 ≤ p.1 + p.2 →
      c t p = c0 p - ∫ τ in (0 : ℝ)..t,
        (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p))
    {t : ℝ} (ht : 0 ≤ t) :
    c t (1, 0) = c0 (1, 0) - ∫ τ in (0 : ℝ)..t,
        (fluxR a b (c τ) (1, 0) + fluxS aDot bDot (c τ) (1, 0) +
          ∑' p : Omega, fluxR a b (c τ) p.1) ∧
    c t (0, 1) = c0 (0, 1) - ∫ τ in (0 : ℝ)..t,
        (fluxR a b (c τ) (0, 1) + fluxS aDot bDot (c τ) (0, 1) +
          ∑' p : Omega, fluxS aDot bDot (c τ) p.1) := by
  let W : ℝ → ℕ × ℕ → ℝ := fun τ p ↦
    (a p + aDot p) * c τ p + b (p.1 + 1, p.2) * c τ (p.1 + 1, p.2) +
      bDot (p.1, p.2 + 1) * c τ (p.1, p.2 + 1)
  have hWnn : ∀ τ ≥ 0, ∀ p ∈ Omega, 0 ≤ W τ p := fun τ hτ p hp ↦ by
    obtain ⟨ha, haDot, hb, hbDot⟩ := hRates p hp; have hcx := hcX τ hτ
    exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg ha haDot) (hcx.nonneg hp))
      (mul_nonneg hb (hcx.nonneg (succ_fst_mem_Omega p))))
      (mul_nonneg hbDot (hcx.nonneg (succ_snd_mem_Omega p)))
  have hflux_bd : ∀ τ ≥ 0, ∀ p ∈ Omega,
      |fluxR a b (c τ) p| + |fluxS aDot bDot (c τ) p| ≤ 2 * max B 1 * W τ p := fun τ hτ p hp ↦ by
    obtain ⟨ha, haDot, hb, hbDot⟩ := hRates p hp; have hcx := hcX τ hτ
    have hK1 : (1 : ℝ) ≤ max B 1 := le_max_right B 1
    have h10 : c τ (1, 0) ≤ max B 1 := ((monomer_fst_le_typeIMass hcx).trans
      (by linarith [bdNorm_eq_add_masses hcx, typeIIMass_nonneg hcx, hcB τ hτ])).trans
      (le_max_left _ _)
    have h01 : c τ (0, 1) ≤ max B 1 := ((monomer_snd_le_typeIIMass hcx).trans
      (by linarith [bdNorm_eq_add_masses hcx, typeIMass_nonneg hcx, hcB τ hτ])).trans
      (le_max_left _ _)
    have hstep : ∀ (r1 r2 x1 x2 x3 : ℝ), 0 ≤ r1 → 0 ≤ r2 → 0 ≤ x1 → x1 ≤ max B 1 →
        0 ≤ x2 → 0 ≤ x3 → |r1 * x1 * x2 - r2 * x3| ≤ max B 1 * (r1 * x2 + r2 * x3) :=
      fun r1 r2 x1 x2 x3 hr1 hr2 hx1 hx1B hx2 hx3 ↦ by
        have h1 := abs_sub (r1 * x1 * x2) (r2 * x3)
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hr1 hx1) hx2),
          abs_of_nonneg (mul_nonneg hr2 hx3)] at h1
        have h2 : r1 * x1 * x2 ≤ max B 1 * (r1 * x2) := by
          have := mul_le_mul_of_nonneg_right hx1B (mul_nonneg hr1 hx2); linarith
        have h3 := le_mul_of_one_le_left (mul_nonneg hr2 hx3) hK1; linarith
    have hR := hstep _ _ _ _ _ ha hb (hcx.nonneg one_zero_mem_Omega) h10 (hcx.nonneg hp)
      (hcx.nonneg (succ_fst_mem_Omega p))
    have hS := hstep _ _ _ _ _ haDot hbDot (hcx.nonneg zero_one_mem_Omega) h01 (hcx.nonneg hp)
      (hcx.nonneg (succ_snd_mem_Omega p))
    rw [fluxR_apply, fluxS_apply]; have := hWnn τ hτ p hp; dsimp only [W] at this ⊢; nlinarith
  have hcont_c : ∀ p ∈ Omega, ContinuousOn (fun τ ↦ c τ p) (Set.Icc 0 t) := fun p hp ↦
    (hCont p hp).mono fun _ h ↦ h.1
  have hcont_R : ∀ p ∈ Omega, ContinuousOn (fun τ ↦ fluxR a b (c τ) p) (Set.Icc 0 t) :=
    fun _ hp ↦ (continuousOn_flux a aDot b bDot hcont_c hp).1
  have hcont_S : ∀ p ∈ Omega, ContinuousOn (fun τ ↦ fluxS aDot bDot (c τ) p) (Set.Icc 0 t) :=
    fun _ hp ↦ (continuousOn_flux a aDot b bDot hcont_c hp).2
  obtain ⟨haeW, hIntW⟩ := hW t ht
  have haeW_oc := MeasureTheory.ae_mono
    (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) haeW
  have hmem_oc : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 t)), τ ∈ Set.Ioc 0 t :=
    MeasureTheory.ae_restrict_mem measurableSet_Ioc
  have hfin_le_tsum : ∀ τ ≥ 0, Summable (fun p : Omega ↦ W τ p.1) →
      ∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, p ∈ Omega) → ∑ p ∈ S, W τ p ≤ ∑' p : Omega, W τ p.1 :=
    fun τ hτ hsum S hS ↦ by
      let emb : {x : ℕ × ℕ // x ∈ S} ↪ Omega :=
        ⟨fun q ↦ ⟨q.1, hS q.1 q.2⟩, by rintro ⟨a, _⟩ ⟨b, _⟩ h; exact Subtype.ext (Subtype.mk.inj h)⟩
      let S' : Finset Omega := S.attach.map emb
      rw [show ∑ p ∈ S, W τ p = ∑ p ∈ S', W τ p.1 from by
        simp only [S', emb, Finset.sum_map]; exact (Finset.sum_attach S (W τ)).symm]
      exact hsum.sum_le_tsum S' fun p _ ↦ hWnn τ hτ p.1 p.2
  have hbi_le : ∀ τ ≥ 0, Summable (fun p : Omega ↦ W τ p.1) → ∀ M : ℕ,
      ∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)), ∑ p ∈ omegaEq N, W τ p ≤
        (∑' p : Omega, W τ p.1) - ∑ p ∈ omegaLe M, W τ p := fun τ hτ hsum M ↦ by
    have hbi : ∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)), ∑ p ∈ omegaEq N, W τ p =
        ∑ p ∈ (Finset.Ico (M + 1) (2 * (M + 1))).biUnion omegaEq, W τ p :=
      (Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
        hne ((mem_omegaEq_iff.mp h1).symm.trans (mem_omegaEq_iff.mp h2))).symm
    have hsub : omegaLe M ∪ (Finset.Ico (M + 1) (2 * (M + 1))).biUnion omegaEq =
        omegaLe (2 * (M + 1) - 1) := by
      ext p; simp only [Finset.mem_union, mem_omegaLe_iff, Finset.mem_biUnion, Finset.mem_Ico,
        mem_omegaEq_iff]
      exact ⟨by rintro (⟨_, _⟩ | ⟨N, ⟨_, _⟩, _⟩) <;> omega, fun ⟨h1, h2⟩ ↦
        if hpM : p.1 + p.2 ≤ M then Or.inl ⟨h1, hpM⟩
        else Or.inr ⟨p.1 + p.2, ⟨by omega, by omega⟩, rfl⟩⟩
    have hdj : Disjoint (omegaLe M) ((Finset.Ico (M + 1) (2 * (M + 1))).biUnion omegaEq) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        obtain ⟨N, hN, hpN⟩ := Finset.mem_biUnion.mp h2
        rw [mem_omegaLe_iff] at h1; rw [Finset.mem_Ico] at hN; rw [mem_omegaEq_iff] at hpN; omega
    have htot := hfin_le_tsum τ hτ hsum (omegaLe (2 * (M + 1) - 1)) fun _ hp ↦
      mem_Omega_of_mem_omegaLe hp
    rw [← hsub, Finset.sum_union hdj, ← hbi] at htot; linarith
  have hcoord : ∀ (w : ℕ × ℕ → ℝ) (p0 : ℕ × ℕ),
      (p0 = (1, 0) ∧ w = fun p ↦ (p.1 : ℝ)) ∨ (p0 = (0, 1) ∧ w = fun p ↦ (p.2 : ℝ)) →
      c t p0 = c0 p0 - ∫ τ in (0 : ℝ)..t, (fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0 +
        ∑' p : Omega, if p0 = (1, 0) then fluxR a b (c τ) p.1 else fluxS aDot bDot (c τ) p.1) := by
    intro w p0 hcase
    let Jp : ℝ → ℕ × ℕ → ℝ := fun τ p ↦
      if p0 = (1, 0) then fluxR a b (c τ) p else fluxS aDot bDot (c τ) p
    have hw_bd : ∀ p ∈ Omega, 0 ≤ w p ∧ w p ≤ ((p.1 + p.2 : ℕ) : ℝ) := fun p _ ↦ by
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_add_right p.1 p.2)⟩
      · exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_add_left p.2 p.1)⟩
    have hw_p0 : w p0 = 1 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hp0_om : p0 ∈ Omega := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hw_other : ∀ q ∈ Omega, q.1 + q.2 = 1 → q ≠ p0 → w q = 0 := fun q _ h1 hne ↦ by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : q.1 = 0 := by by_contra h0; exact hne (Prod.ext (by omega) (by omega))
        simp [this]
      · have : q.2 = 0 := by by_contra h0; exact hne (Prod.ext (by omega) (by omega))
        simp [this]
    have hmass_eq : ∑' p : Omega, w p.1 * c t p.1 = ∑' p : Omega, w p.1 * c0 p.1 := by
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (hMass t ht).1
      · exact (hMass t ht).2
    have hsum_t : Summable (fun p : Omega ↦ w p.1 * c t p.1) := by
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (hcX t ht).summable_fst
      · exact (hcX t ht).summable_snd
    have hsum_0 : Summable (fun p : Omega ↦ w p.1 * c0 p.1) := by
      have h0 : Summable (fun p : Omega ↦ w p.1 * c 0 p.1) := by
        rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact (hcX 0 le_rfl).summable_fst
        · exact (hcX 0 le_rfl).summable_snd
      exact h0.congr fun p ↦ by rw [hc0 p.1 p.2]
    let F : ℕ → ℝ → ℝ := fun N τ ↦
      (fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0 + ∑ q ∈ omegaLe (N - 1), Jp τ q) -
        ∑ p ∈ omegaEq N, w p * (fluxR a b (c τ) p + fluxS aDot bDot (c τ) p)
    have hN_id : ∀ N, 1 ≤ N →
        (∑ p ∈ omegaLe N, w p * c t p - ∑ p ∈ omegaLe N, w p * c0 p) - (c t p0 - c0 p0) =
          ∫ τ in (0 : ℝ)..t, F N τ := fun N hN ↦ by
      have hp0_mem : p0 ∈ omegaLe N := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hN]
      have hL : (∑ p ∈ omegaLe N, w p * c t p - ∑ p ∈ omegaLe N, w p * c0 p) - (c t p0 - c0 p0) =
          ∑ p ∈ (omegaLe N).erase p0, w p * (c t p - c0 p) := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hp0_mem, hw_p0, one_mul, one_mul,
          Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm]; ring
      have hterm : ∀ p ∈ (omegaLe N).erase p0, w p * (c t p - c0 p) = -∫ τ in (0 : ℝ)..t,
          w p * (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) := fun p hp ↦ by
        have hle := Finset.mem_of_mem_erase hp
        by_cases h1 : p.1 + p.2 = 1
        · rw [hw_other p (mem_Omega_of_mem_omegaLe hle) h1 (Finset.ne_of_mem_erase hp)]; simp
        · rw [hge2 t ht p (by have := (mem_omegaLe_iff.mp hle).1; omega),
            sub_sub_cancel_left, mul_neg, ← intervalIntegral.integral_const_mul]
      rw [hL, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
        ← intervalIntegral.integral_finsetSum fun p _ ↦
          ((continuousOn_cluster_rhs a aDot b bDot hcont_c p).intervalIntegrable_of_Icc
            ht).const_mul _,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hfull : -(∑ p ∈ (omegaLe N).erase p0,
            w p * (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p)) =
          -(∑ p ∈ omegaLe N, w p * (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p)) +
          w p0 * (delr (fluxR a b (c τ)) p0 + dels (fluxS aDot bDot (c τ)) p0) := by
        rw [← Finset.add_sum_erase _ _ hp0_mem]; ring
      rw [hfull, hw_p0, one_mul,
        show ∑ p ∈ omegaLe N, w p * (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) =
            (∑ p ∈ omegaLe N, w p * delr (fluxR a b (c τ)) p) +
              ∑ p ∈ omegaLe N, w p * dels (fluxS aDot bDot (c τ)) p from by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        neg_add, (sum_omegaLe_delr_dels_parts w (fluxR a b (c τ)) hN).1,
        (sum_omegaLe_delr_dels_parts w (fluxS aDot bDot (c τ)) hN).2]
      have hdel_p0 : delr (fluxR a b (c τ)) p0 + dels (fluxS aDot bDot (c τ)) p0 =
          fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0 := by
        rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [delr_one_zero, dels_zero_snd_of_pos _ le_rfl]
        · rw [delr_zero_fst_of_pos _ le_rfl, dels_zero_one]
      have hsum_q : (∑ q ∈ omegaLe (N - 1), delr w (q.1 + 1, q.2) * fluxR a b (c τ) q) +
          (∑ q ∈ omegaLe (N - 1), dels w (q.1, q.2 + 1) * fluxS aDot bDot (c τ) q) =
          ∑ q ∈ omegaLe (N - 1), Jp τ q := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqo := mem_Omega_of_mem_omegaLe hq
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (simp only [Jp, ↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self,
            delr_succ_fst _ hqo, dels_succ_snd _ hqo]; push_cast; ring)
      have hbd_eq : (∑ p ∈ omegaEq N, w p * fluxR a b (c τ) p) +
          (∑ p ∈ omegaEq N, w p * fluxS aDot bDot (c τ) p) =
          ∑ p ∈ omegaEq N, w p * (fluxR a b (c τ) p + fluxS aDot bDot (c τ) p) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [F]; linarith
    have hF_cont : ∀ N, 1 ≤ N → ContinuousOn (F N) (Set.Icc 0 t) := fun N hN ↦
      (((hcont_R p0 hp0_om).add (hcont_S p0 hp0_om)).add (continuousOn_finsetSum _ fun q hq ↦ by
          dsimp only [Jp]; split_ifs
          · exact hcont_R q (mem_Omega_of_mem_omegaLe hq)
          · exact hcont_S q (mem_Omega_of_mem_omegaLe hq))).sub
        (continuousOn_finsetSum _ fun p hp ↦ continuousOn_const.mul
          ((hcont_R p (by rw [mem_Omega_iff, mem_omegaEq_iff.mp hp]; exact hN)).add
            (hcont_S p (by rw [mem_Omega_iff, mem_omegaEq_iff.mp hp]; exact hN))))
    let G : ℕ → ℝ → ℝ := fun M τ ↦
      (∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)), F N τ) / ((M + 1 : ℕ) : ℝ)
    have hG_int_eq : ∀ M, (∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
        ((∑ p ∈ omegaLe N, w p * c t p - ∑ p ∈ omegaLe N, w p * c0 p) - (c t p0 - c0 p0))) /
          ((M + 1 : ℕ) : ℝ) = ∫ τ in (0 : ℝ)..t, G M τ := fun M ↦ by
      rw [Finset.sum_congr rfl fun N hN ↦
          hN_id N (le_trans (Nat.succ_pos M) (Finset.mem_Ico.mp hN).1),
        ← intervalIntegral.integral_finsetSum fun N hN ↦
          (hF_cont N (le_trans (Nat.succ_pos M)
            (Finset.mem_Ico.mp hN).1)).intervalIntegrable_of_Icc ht,
        ← intervalIntegral.integral_div]
    have hLHS_lim : Filter.Tendsto (fun M ↦ (∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
          ((∑ p ∈ omegaLe N, w p * c t p - ∑ p ∈ omegaLe N, w p * c0 p) - (c t p0 - c0 p0))) /
          ((M + 1 : ℕ) : ℝ)) Filter.atTop (nhds (-(c t p0 - c0 p0))) := by
      have hu := ((tendsto_sum_omegaLe (fun p ↦ w p * c t p) hsum_t).sub
        (tendsto_sum_omegaLe (fun p ↦ w p * c0 p) hsum_0)).sub
        (tendsto_const_nhds (x := c t p0 - c0 p0))
      rw [hmass_eq, sub_self, zero_sub] at hu
      exact (tendsto_dyadic_avg hu).comp (Filter.tendsto_add_atTop_nat 1)
    have hEq_bd : ∀ τ ≥ 0, ∀ M, ∀ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
        |∑ p ∈ omegaEq N, w p * (fluxR a b (c τ) p + fluxS aDot bDot (c τ) p)| ≤
          2 * ((M + 1 : ℕ) : ℝ) * (2 * max B 1) * ∑ p ∈ omegaEq N, W τ p := fun τ hτ0 M N hN ↦ by
      have hN1 : 1 ≤ N := le_trans (Nat.succ_pos M) (Finset.mem_Ico.mp hN).1
      have hN_le' : (N : ℝ) ≤ 2 * ((M + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp hN).2.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_eq := mem_omegaEq_iff.mp hp
      have hp_om : p ∈ Omega := by rw [mem_Omega_iff, hp_eq]; exact hN1
      have hw_le : |w p| ≤ 2 * ((M + 1 : ℕ) : ℝ) := by
        rw [abs_of_nonneg (hw_bd p hp_om).1]; exact (hw_bd p hp_om).2.trans (hp_eq.symm ▸ hN_le')
      rw [abs_mul]
      have := mul_le_mul hw_le ((abs_add_le _ _).trans (hflux_bd τ hτ0 p hp_om))
        (abs_nonneg _) (by positivity)
      linarith
    have hG_bound : ∀ M, ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 t)),
        ‖G M τ‖ ≤ 4 * (2 * max B 1) * ∑' p : Omega, W τ p.1 := fun M ↦ by
      filter_upwards [haeW_oc, hmem_oc] with τ hsumW hτ
      have hτ0 : 0 ≤ τ := hτ.1.le; have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have hK_nn : 0 ≤ 2 * max B 1 := by linarith [le_max_right B 1]
      have hcard : (Finset.Ico (M + 1) (2 * (M + 1))).card = M + 1 := by simp; omega
      have hWsum_nn : 0 ≤ ∑ p ∈ omegaLe M, W τ p := Finset.sum_nonneg fun p hp ↦
        hWnn τ hτ0 p (mem_Omega_of_mem_omegaLe hp)
      have hbi_tot : ∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)), ∑ p ∈ omegaEq N, W τ p ≤
          ∑' p : Omega, W τ p.1 := by linarith [hbi_le τ hτ0 hsumW M]
      have hN_le : ∀ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
          |F N τ| ≤ 2 * (2 * max B 1) * ∑' p : Omega, W τ p.1 +
            2 * ((M + 1 : ℕ) : ℝ) * (2 * max B 1) * ∑ p ∈ omegaEq N, W τ p := fun N hN ↦ by
        have hp0_le : |fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0| ≤
            2 * max B 1 * ∑' p : Omega, W τ p.1 :=
          ((abs_add_le _ _).trans (hflux_bd τ hτ0 p0 hp0_om)).trans (mul_le_mul_of_nonneg_left
            (hsumW.le_tsum ⟨p0, hp0_om⟩ fun p _ ↦ hWnn τ hτ0 p.1 p.2) hK_nn)
        have hJp : |∑ q ∈ omegaLe (N - 1), Jp τ q| ≤ 2 * max B 1 * ∑' p : Omega, W τ p.1 := by
          have h1 : ∑ q ∈ omegaLe (N - 1), |Jp τ q| ≤
              ∑ q ∈ omegaLe (N - 1), (2 * max B 1 * W τ q) := Finset.sum_le_sum fun q hq ↦ by
            have hf := hflux_bd τ hτ0 q (mem_Omega_of_mem_omegaLe hq); dsimp only [Jp]; split_ifs
            · linarith [abs_nonneg (fluxS aDot bDot (c τ) q)]
            · linarith [abs_nonneg (fluxR a b (c τ) q)]
          rw [← Finset.mul_sum] at h1
          exact ((Finset.abs_sum_le_sum_abs _ _).trans h1).trans (mul_le_mul_of_nonneg_left
            (hfin_le_tsum τ hτ0 hsumW _ fun _ hq ↦ mem_Omega_of_mem_omegaLe hq) hK_nn)
        have := abs_sub (fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0 +
          ∑ q ∈ omegaLe (N - 1), Jp τ q)
          (∑ p ∈ omegaEq N, w p * (fluxR a b (c τ) p + fluxS aDot bDot (c τ) p))
        have := abs_add_le (fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0)
          (∑ q ∈ omegaLe (N - 1), Jp τ q)
        have := hEq_bd τ hτ0 M N hN; dsimp only [F]; linarith
      rw [Real.norm_eq_abs]; dsimp only [G]; rw [abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
      have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hN_le)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left hbi_tot (by positivity :
        (0 : ℝ) ≤ 2 * ((M + 1 : ℕ) : ℝ) * (2 * max B 1))
      linarith
    have hG_lim : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 t)),
        Filter.Tendsto (fun M ↦ G M τ) Filter.atTop
          (nhds (fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0 + ∑' p : Omega, Jp τ p.1)) := by
      filter_upwards [haeW_oc, hmem_oc] with τ hsumW hτ
      have hτ0 : 0 ≤ τ := hτ.1.le
      have hsumJ : Summable (fun p : Omega ↦ Jp τ p.1) :=
        Summable.of_norm_bounded (hsumW.mul_left (2 * max B 1)) fun p ↦ by
          rw [Real.norm_eq_abs]; have hf := hflux_bd τ hτ0 p.1 p.2; dsimp only [Jp]; split_ifs
          · linarith [abs_nonneg (fluxS aDot bDot (c τ) p.1)]
          · linarith [abs_nonneg (fluxR a b (c τ) p.1)]
      have hsub1 : Filter.Tendsto (fun N : ℕ ↦ N - 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun k ↦ ⟨k + 1, fun _ hn ↦ by omega⟩
      have hmain := (tendsto_dyadic_avg ((tendsto_const_nhds
        (x := fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0)).add
        ((tendsto_sum_omegaLe (Jp τ) hsumJ).comp hsub1))).comp
        (Filter.tendsto_add_atTop_nat 1)
      have htail : Filter.Tendsto (fun M ↦ (∑ N ∈ Finset.Ico (M + 1) (2 * (M + 1)),
            ∑ p ∈ omegaEq N, w p * (fluxR a b (c τ) p + fluxS aDot bDot (c τ) p)) /
            ((M + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp (tendsto_sum_omegaLe (W τ) hsumW)
          (ε / (4 * (2 * max B 1) + 1)) (by positivity)
        refine ⟨K0 + 1, fun M hM ↦ ?_⟩
        have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos]
        have hdist_M := hK0 M (by omega); rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg
          (sub_nonneg.mpr (hfin_le_tsum τ hτ0 hsumW (omegaLe M) fun _ hp ↦
            mem_Omega_of_mem_omegaLe hp))] at hdist_M
        have hnum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (hEq_bd τ hτ0 M))
        rw [← Finset.mul_sum] at hnum
        have h1 := mul_le_mul_of_nonneg_left ((hbi_le τ hτ0 hsumW M).trans hdist_M.le)
          (by positivity : (0 : ℝ) ≤ 2 * ((M + 1 : ℕ) : ℝ) * (2 * max B 1))
        have h2 : 2 * (2 * max B 1) * (ε / (4 * (2 * max B 1) + 1)) < ε := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (2 * max B 1) + 1)]
          nlinarith [le_max_right B 1]
        have := mul_lt_mul_of_pos_right h2 hM_pos; linarith
      have hdiff := hmain.sub htail; rw [sub_zero] at hdiff
      exact hdiff.congr fun M ↦ by dsimp only [G, F]; rw [Finset.sum_sub_distrib, sub_div]; rfl
    have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun τ ↦ 4 * (2 * max B 1) * ∑' p : Omega, W τ p.1)
      (fun M ↦ (((continuousOn_finsetSum _ fun N hN ↦
          hF_cont N (le_trans (Nat.succ_pos M) (Finset.mem_Ico.mp hN).1)).div_const _).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hIntW.mono_set Set.Ioc_subset_Icc_self).const_mul _) hG_bound hG_lim
    have hRHS_lim : Filter.Tendsto (fun M ↦ ∫ τ in (0 : ℝ)..t, G M τ) Filter.atTop
        (nhds (∫ τ in (0 : ℝ)..t,
          (fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0 + ∑' p : Omega, Jp τ p.1))) := by
      simpa only [intervalIntegral.integral_of_le ht] using hdct
    linarith [tendsto_nhds_unique (hLHS_lim.congr hG_int_eq) hRHS_lim]
  exact ⟨by simpa using hcoord (fun p ↦ (p.1 : ℝ)) (1, 0) (Or.inl ⟨rfl, rfl⟩),
    by simpa using hcoord (fun p ↦ (p.2 : ℝ)) (0, 1) (Or.inr ⟨rfl, rfl⟩)⟩

/-- Uniform bound on a coagulation-minus-fragmentation flux expression for a `TruncatedSolution`
bounded coordinatewise by $G_0$. -/
lemma flux_abs_le_bound {a aDot b bDot : ℕ × ℕ → ℝ} {N : ℕ} {c0N : ℕ × ℕ → ℝ}
    (sol : TruncatedSolution a aDot b bDot N c0N) {G₀ τ : ℝ} (hG₀ : 0 ≤ G₀) (hτ : 0 ≤ τ)
    (hbd : ∀ p, sol.c τ p ≤ G₀) (r1 r2 : ℝ) (q1 q2 q3 : ℕ × ℕ) :
    |r1 * sol.c τ q1 * sol.c τ q2 - r2 * sol.c τ q3| ≤ |r1| * G₀ ^ 2 + |r2| * G₀ := by
  have h1 : |r1 * sol.c τ q1 * sol.c τ q2| ≤ |r1| * G₀ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sol.nonneg τ hτ _),
      abs_of_nonneg (sol.nonneg τ hτ _), sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hbd _) (hbd _) (sol.nonneg τ hτ _) hG₀)
      (abs_nonneg _)
  have h2 : |r2 * sol.c τ q3| ≤ |r2| * G₀ := by
    rw [abs_mul, abs_of_nonneg (sol.nonneg τ hτ _)]
    exact mul_le_mul_of_nonneg_left (hbd _) (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Passes to the limit in the mild integral equation on $[0, t]$ at any cluster $p$ of total size
$r + s \ge 2$ along a locally uniformly convergent subsequence of truncated solutions. -/
lemma pass_ge2_mild {a aDot b bDot c0 : ℕ × ℕ → ℝ} {N : ℕ → ℕ} {c0N : ℕ → ℕ × ℕ → ℝ}
    {φ : ℕ → ℕ} (hN_top : Filter.Tendsto N Filter.atTop Filter.atTop) (hφ : StrictMono φ)
    (sol : ∀ k, TruncatedSolution a aDot b bDot (N k) (c0N k))
    {c : ℝ → ℕ × ℕ → ℝ} {G₀ : ℝ} (hG₀_nn : 0 ≤ G₀)
    (hcoord_le : ∀ k, ∀ t ≥ 0, ∀ p, (sol k).c t p ≤ G₀) (hc_init : ∀ p ∈ Omega, c 0 p = c0 p)
    (hunif_all : ∀ T ≥ 0, ∀ p ∈ Omega, TendstoUniformlyOn (fun k t ↦ (sol (φ k)).c t p)
      (fun t ↦ c t p) Filter.atTop (Set.Icc 0 T))
    {t : ℝ} (ht : 0 ≤ t) {p : ℕ × ℕ} (hp2 : 2 ≤ p.1 + p.2) :
    c t p = c0 p - ∫ τ in (0 : ℝ)..t,
      (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) := by
  have hp_om : p ∈ Omega := by rw [mem_Omega_iff]; omega
  have hne10 : p ≠ (1, 0) := fun h ↦ by rw [h] at hp2; simp at hp2
  have hne01 : p ≠ (0, 1) := fun h ↦ by rw [h] at hp2; simp at hp2
  have hLHS : Filter.Tendsto (fun k ↦ (sol (φ k)).c t p - (sol (φ k)).c 0 p)
      Filter.atTop (nhds (c t p - c0 p)) := by
    rw [← hc_init p hp_om]
    exact ((hunif_all t ht p hp_om).tendsto_at ⟨ht, le_rfl⟩).sub
      ((hunif_all t ht p hp_om).tendsto_at ⟨le_rfl, ht⟩)
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp (hN_top.comp hφ.tendsto_atTop) (p.1 + p.2 + 1)
  have hcont_k : ∀ k, ∀ q : ℕ × ℕ, ContinuousOn (fun τ ↦ (sol (φ k)).c τ q) (Set.Icc 0 t) :=
    fun k q ↦ by
      by_cases hqN : q ∈ omegaLe (N (φ k))
      · exact fun τ hτ ↦ ((sol (φ k)).hasDerivAt τ hτ.1 q hqN).continuousAt.continuousWithinAt
      · exact continuousOn_const.congr fun τ _ ↦ (sol (φ k)).support τ q hqN
  have hRHS_eq : ∀ᶠ k in Filter.atTop, (sol (φ k)).c t p - (sol (φ k)).c 0 p =
      -∫ τ in (0 : ℝ)..t, (delr (fluxR a b ((sol (φ k)).c τ)) p +
        dels (fluxS aDot bDot ((sol (φ k)).c τ)) p) := by
    filter_upwards [Filter.eventually_ge_atTop K] with k hk
    have hNk : p.1 + p.2 + 1 ≤ N (φ k) := hK k hk
    have hpN : p ∈ omegaLe (N (φ k)) := mem_omegaLe_iff.mpr ⟨mem_Omega_iff.mp hp_om, by omega⟩
    have htr_eq : ∀ τ, truncRHS a aDot b bDot (N (φ k)) ((sol (φ k)).c τ) p =
        -(delr (fluxR a b ((sol (φ k)).c τ)) p + dels (fluxS aDot bDot ((sol (φ k)).c τ)) p) := by
      intro τ
      rw [truncRHS_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne10),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne01),
        ite_eq_left_iff.mpr (fun h ↦ absurd hpN h)]
      have hfl : ∀ q ∈ Omega, q.1 + q.2 ≤ p.1 + p.2 →
          truncFluxR a b (N (φ k)) ((sol (φ k)).c τ) q = fluxR a b ((sol (φ k)).c τ) q ∧
          truncFluxS aDot bDot (N (φ k)) ((sol (φ k)).c τ) q =
            fluxS aDot bDot ((sol (φ k)).c τ) q := fun q hq hle ↦ by
        have hqN : q ∈ omegaLe (N (φ k) - 1) := mem_omegaLe_iff.mpr ⟨mem_Omega_iff.mp hq, by omega⟩
        rw [truncFluxR_def, truncFluxS_def]; simp [hqN]
      congr 1; congr 1
      · rw [delr_def, delr_def, extOmega_of_mem hp_om, extOmega_of_mem hp_om,
          (hfl p hp_om le_rfl).1]
        congr 1; split_ifs with h0; · rfl
        have hpm : (p.1 - 1, p.2) ∈ Omega := by rw [mem_Omega_iff]; omega
        rw [extOmega_of_mem hpm, extOmega_of_mem hpm, (hfl _ hpm (by omega)).1]
      · rw [dels_def, dels_def, extOmega_of_mem hp_om, extOmega_of_mem hp_om,
          (hfl p hp_om le_rfl).2]
        congr 1; split_ifs with h0; · rfl
        have hpm : (p.1, p.2 - 1) ∈ Omega := by rw [mem_Omega_iff]; omega
        rw [extOmega_of_mem hpm, extOmega_of_mem hpm, (hfl _ hpm (by omega)).2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun τ ↦ -(delr (fluxR a b ((sol (φ k)).c τ)) p +
        dels (fluxS aDot bDot ((sol (φ k)).c τ)) p)) ht (hcont_k k p)
      (fun τ hτ ↦ by rw [← htr_eq τ]; exact (sol (φ k)).hasDerivAt τ hτ.1.le p hpN)
      (((continuousOn_cluster_rhs a aDot b bDot (fun q _ ↦ hcont_k k q) p).neg).mono
        Set.Subset.rfl |>.intervalIntegrable_of_Icc ht)
    rw [intervalIntegral.integral_neg] at hftc; exact hftc.symm
  have hRHS_lim : Filter.Tendsto (fun k ↦ -∫ τ in (0 : ℝ)..t,
      (delr (fluxR a b ((sol (φ k)).c τ)) p + dels (fluxS aDot bDot ((sol (φ k)).c τ)) p))
      Filter.atTop (nhds (-∫ τ in (0 : ℝ)..t,
        (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p))) := by
    refine Filter.Tendsto.neg ?_
    let fB : (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ) → ℕ × ℕ → ℝ := fun r1 r2 q ↦
      |r1 q| * G₀ ^ 2 + |r2 q| * G₀
    let M_int : ℝ := (fB a (fun q ↦ b (q.1 + 1, q.2)) p + fB a (fun q ↦ b (q.1 + 1, q.2))
      (p.1 - 1, p.2)) + (fB aDot (fun q ↦ bDot (q.1, q.2 + 1)) p +
      fB aDot (fun q ↦ bDot (q.1, q.2 + 1)) (p.1, p.2 - 1))
    have hpt : ∀ τ ∈ Set.Icc 0 t,
        Filter.Tendsto (fun k ↦ delr (fluxR a b ((sol (φ k)).c τ)) p +
          dels (fluxS aDot bDot ((sol (φ k)).c τ)) p) Filter.atTop
          (nhds (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p)) := fun τ hτ ↦ by
      have hflR_t : ∀ q ∈ Omega, Filter.Tendsto (fun k ↦ fluxR a b ((sol (φ k)).c τ) q)
          Filter.atTop (nhds (fluxR a b (c τ) q)) := fun q hq ↦
        ((((hunif_all t ht (1, 0) one_zero_mem_Omega).tendsto_at hτ).const_mul (a q)).mul
          ((hunif_all t ht q hq).tendsto_at hτ)).sub
          (((hunif_all t ht (q.1 + 1, q.2) (succ_fst_mem_Omega q)).tendsto_at hτ).const_mul _)
      have hflS_t : ∀ q ∈ Omega, Filter.Tendsto (fun k ↦ fluxS aDot bDot ((sol (φ k)).c τ) q)
          Filter.atTop (nhds (fluxS aDot bDot (c τ) q)) := fun q hq ↦
        ((((hunif_all t ht (0, 1) zero_one_mem_Omega).tendsto_at hτ).const_mul (aDot q)).mul
          ((hunif_all t ht q hq).tendsto_at hτ)).sub
          (((hunif_all t ht (q.1, q.2 + 1) (succ_snd_mem_Omega q)).tendsto_at hτ).const_mul _)
      refine Filter.Tendsto.add ?_ ?_
      · simp only [delr_def, extOmega_of_mem hp_om]; split_ifs with h0
        · simpa only [sub_zero] using hflR_t p hp_om
        · have hpm : (p.1 - 1, p.2) ∈ Omega := by rw [mem_Omega_iff]; omega
          simp only [extOmega_of_mem hpm]; exact (hflR_t p hp_om).sub (hflR_t _ hpm)
      · simp only [dels_def, extOmega_of_mem hp_om]; split_ifs with h0
        · simpa only [sub_zero] using hflS_t p hp_om
        · have hpm : (p.1, p.2 - 1) ∈ Omega := by rw [mem_Omega_iff]; omega
          simp only [extOmega_of_mem hpm]; exact (hflS_t p hp_om).sub (hflS_t _ hpm)
    have hbd : ∀ k, ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 t)),
        ‖delr (fluxR a b ((sol (φ k)).c τ)) p +
          dels (fluxS aDot bDot ((sol (φ k)).c τ)) p‖ ≤ M_int := fun k ↦ by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ0 : 0 ≤ τ := hτ.1.le
      have hR : ∀ q, |fluxR a b ((sol (φ k)).c τ) q| ≤ fB a (fun q ↦ b (q.1 + 1, q.2)) q :=
        fun q ↦ flux_abs_le_bound (sol (φ k)) hG₀_nn hτ0 (hcoord_le (φ k) τ hτ0) _ _ _ _ _
      have hS : ∀ q, |fluxS aDot bDot ((sol (φ k)).c τ) q| ≤
          fB aDot (fun q ↦ bDot (q.1, q.2 + 1)) q :=
        fun q ↦ flux_abs_le_bound (sol (φ k)) hG₀_nn hτ0 (hcoord_le (φ k) τ hτ0) _ _ _ _ _
      have hdR : |delr (fluxR a b ((sol (φ k)).c τ)) p| ≤
          fB a (fun q ↦ b (q.1 + 1, q.2)) p + fB a (fun q ↦ b (q.1 + 1, q.2)) (p.1 - 1, p.2) := by
        rw [delr_def, extOmega_of_mem hp_om]; refine (abs_sub _ _).trans (add_le_add (hR p) ?_)
        split_ifs; · simp only [abs_zero]; positivity
        rw [extOmega_def]; split_ifs; exacts [hR _, by simp only [abs_zero]; positivity]
      have hdS : |dels (fluxS aDot bDot ((sol (φ k)).c τ)) p| ≤
          fB aDot (fun q ↦ bDot (q.1, q.2 + 1)) p +
            fB aDot (fun q ↦ bDot (q.1, q.2 + 1)) (p.1, p.2 - 1) := by
        rw [dels_def, extOmega_of_mem hp_om]; refine (abs_sub _ _).trans (add_le_add (hS p) ?_)
        split_ifs; · simp only [abs_zero]; positivity
        rw [extOmega_def]; split_ifs; exacts [hS _, by simp only [abs_zero]; positivity]
      rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add hdR hdS)
    have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M_int)
      (fun k ↦ ((continuousOn_cluster_rhs a aDot b bDot (fun q _ ↦ hcont_k k q) p).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)) hbd
      (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with τ hτ
          exact hpt τ (Set.Ioc_subset_Icc_self hτ))
    simpa only [intervalIntegral.integral_of_le ht] using hdct
  linarith [tendsto_nhds_unique (hLHS.congr' hRHS_eq) hRHS_lim]

/-- Transfers the truncated integrated fragmentation bound (`fragmentation_integral_le`) and
sublinear coagulation bound to establish a.e. summability and Bochner integrability of the
reaction series $W$ on $[0, t]$ for the limit configuration $c$. -/
lemma pass_integrable_W {a aDot b bDot c0 : ℕ × ℕ → ℝ} {C G₀ : ℝ}
    (hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧ 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (hC : ∀ p ∈ Omega, a p + aDot p ≤ C * ((p.1 + p.2 : ℕ) : ℝ)) (hC_nn : 0 ≤ C)
    {N : ℕ → ℕ} (hN_ge2 : ∀ k, 2 ≤ N k) (hN_top : Filter.Tendsto N Filter.atTop Filter.atTop)
    {c0N : ℕ → ℕ × ℕ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (sol : ∀ k, TruncatedSolution a aDot b bDot (N k) (c0N k))
    (hmass_le_G0 : ∀ k, typeIMassTrunc (N k) (c0N k) + typeIIMassTrunc (N k) (c0N k) ≤ G₀)
    (hcoord_le : ∀ k, ∀ t ≥ 0, ∀ p, (sol k).c t p ≤ G₀) {c : ℝ → ℕ × ℕ → ℝ}
    (hc_nn : ∀ t ≥ 0, ∀ p ∈ Omega, 0 ≤ c t p) (hc_X : ∀ t ≥ 0, InXPlus (c t))
    (hc_mass : ∀ t ≥ 0, typeIMass (c t) = typeIMass c0 ∧ typeIIMass (c t) = typeIIMass c0)
    (hc_cont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (Set.Ici 0))
    (hunif_all : ∀ T ≥ 0, ∀ p ∈ Omega, TendstoUniformlyOn (fun k t ↦ (sol (φ k)).c t p)
      (fun t ↦ c t p) Filter.atTop (Set.Icc 0 T))
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
      Summable (fun p : Omega ↦ (a p.1 + aDot p.1) * c τ p.1 +
        b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
        bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) ∧
    MeasureTheory.IntegrableOn (fun τ ↦ ∑' p : Omega, ((a p.1 + aDot p.1) * c τ p.1 +
      b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
      bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) (Set.Icc 0 t) MeasureTheory.volume := by
  have hcont_k : ∀ k, ∀ q : ℕ × ℕ, ContinuousOn (fun τ ↦ (sol (φ k)).c τ q) (Set.Icc 0 t) :=
    fun k q ↦ by
      by_cases hqN : q ∈ omegaLe (N (φ k))
      · exact fun τ hτ ↦ ((sol (φ k)).hasDerivAt τ hτ.1 q hqN).continuousAt.continuousWithinAt
      · exact continuousOn_const.congr fun τ _ ↦ (sol (φ k)).support τ q hqN
  let Ffrag : ℝ → Omega → ℝ := fun τ p ↦
    b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
      bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1)
  have hFfrag_nn : ∀ τ ≥ 0, ∀ p : Omega, 0 ≤ Ffrag τ p := fun τ hτ p ↦
    add_nonneg (mul_nonneg (hRates p.1 p.2).2.2.1 (hc_nn τ hτ _ (succ_fst_mem_Omega p.1)))
      (mul_nonneg (hRates p.1 p.2).2.2.2 (hc_nn τ hτ _ (succ_snd_mem_Omega p.1)))
  have hcont_p : ∀ p : Omega, ContinuousOn (fun τ ↦ Ffrag τ p) (Set.Icc 0 t) := fun p ↦
    ((continuousOn_const.mul (hc_cont _ (succ_fst_mem_Omega p.1))).add
      (continuousOn_const.mul (hc_cont _ (succ_snd_mem_Omega p.1)))).mono fun _ h ↦ h.1
  have hmeas_p : ∀ p : Omega, AEMeasurable (fun τ ↦ ENNReal.ofReal (Ffrag τ p))
      (MeasureTheory.volume.restrict (Set.Icc 0 t)) := fun p ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hcont_p p).aemeasurable measurableSet_Icc)
  have hfrag_lint : ∫⁻ τ in Set.Icc 0 t, ∑' p : Omega, ENNReal.ofReal (Ffrag τ p) ≤
      ENNReal.ofReal (G₀ + t * C * G₀ ^ 2) := by
    rw [MeasureTheory.lintegral_tsum hmeas_p, tsum_eq_iSup_sum]; refine iSup_le fun u ↦ ?_
    let M : ℕ := u.sup (fun p : Omega ↦ p.1.1 + p.1.2)
    have hlim_u : Filter.Tendsto (fun k ↦ ∫ τ in (0 : ℝ)..t, ∑ p ∈ u,
        (b (p.1.1 + 1, p.1.2) * (sol (φ k)).c τ (p.1.1 + 1, p.1.2) +
          bDot (p.1.1, p.1.2 + 1) * (sol (φ k)).c τ (p.1.1, p.1.2 + 1))) Filter.atTop
        (nhds (∫ τ in (0 : ℝ)..t, ∑ p ∈ u, Ffrag τ p)) := by
      let Mb : ℝ := ∑ p ∈ u, (|b (p.1.1 + 1, p.1.2)| + |bDot (p.1.1, p.1.2 + 1)|) * G₀
      have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := MeasureTheory.volume.restrict (Set.Ioc 0 t)) (fun _ ↦ Mb)
        (F := fun k τ ↦ ∑ p ∈ u, (b (p.1.1 + 1, p.1.2) * (sol (φ k)).c τ (p.1.1 + 1, p.1.2) +
          bDot (p.1.1, p.1.2 + 1) * (sol (φ k)).c τ (p.1.1, p.1.2 + 1)))
        (f := fun τ ↦ ∑ p ∈ u, Ffrag τ p)
        (fun k ↦ ((continuousOn_finsetSum u fun p _ ↦
            ((continuousOn_const.mul (hcont_k k (p.1.1 + 1, p.1.2))).add
              (continuousOn_const.mul (hcont_k k (p.1.1, p.1.2 + 1))))).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun k ↦ by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with τ hτ
          have hτ0 : 0 ≤ τ := hτ.1.le; rw [Real.norm_eq_abs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          have h1 : |b (p.1.1 + 1, p.1.2) * (sol (φ k)).c τ (p.1.1 + 1, p.1.2)| ≤
              |b (p.1.1 + 1, p.1.2)| * G₀ := by
            rw [abs_mul, abs_of_nonneg ((sol (φ k)).nonneg τ hτ0 _)]
            exact mul_le_mul_of_nonneg_left (hcoord_le _ τ hτ0 _) (abs_nonneg _)
          have h2 : |bDot (p.1.1, p.1.2 + 1) * (sol (φ k)).c τ (p.1.1, p.1.2 + 1)| ≤
              |bDot (p.1.1, p.1.2 + 1)| * G₀ := by
            rw [abs_mul, abs_of_nonneg ((sol (φ k)).nonneg τ hτ0 _)]
            exact mul_le_mul_of_nonneg_left (hcoord_le _ τ hτ0 _) (abs_nonneg _)
          exact (abs_add_le _ _).trans (by linarith))
        (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with τ hτ
          have hτc := Set.Ioc_subset_Icc_self hτ
          exact tendsto_finsetSum u fun p _ ↦
            (((hunif_all t ht _ (succ_fst_mem_Omega p.1)).tendsto_at hτc).const_mul _).add
              (((hunif_all t ht _ (succ_snd_mem_Omega p.1)).tendsto_at hτc).const_mul _))
      simpa only [intervalIntegral.integral_of_le ht] using hdct
    have hint_u_le : ∫ τ in (0 : ℝ)..t, ∑ p ∈ u, Ffrag τ p ≤ G₀ + t * C * G₀ ^ 2 := by
      refine le_of_tendsto hlim_u ?_
      obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp (hN_top.comp hφ.tendsto_atTop) (M + 1)
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      have hNk : M + 1 ≤ N (φ k) := hK k hk
      have hfrag_k := (sol (φ k)).fragmentation_integral_le (hN_ge2 (φ k)) hRates hC ht
      have hmono_k : ∫ τ in (0 : ℝ)..t, ∑ p ∈ u,
            (b (p.1.1 + 1, p.1.2) * (sol (φ k)).c τ (p.1.1 + 1, p.1.2) +
              bDot (p.1.1, p.1.2 + 1) * (sol (φ k)).c τ (p.1.1, p.1.2 + 1)) ≤
          ∫ τ in (0 : ℝ)..t, ∑ q ∈ omegaLe (N (φ k) - 1),
            (b (q.1 + 1, q.2) * (sol (φ k)).c τ (q.1 + 1, q.2) +
              bDot (q.1, q.2 + 1) * (sol (φ k)).c τ (q.1, q.2 + 1)) := by
        refine intervalIntegral.integral_mono_on ht
          ((continuousOn_finsetSum u fun p _ ↦ (continuousOn_const.mul (hcont_k k _)).add
            (continuousOn_const.mul (hcont_k k _))).intervalIntegrable_of_Icc ht)
          ((continuousOn_finsetSum (omegaLe (N (φ k) - 1)) fun q _ ↦
            (continuousOn_const.mul (hcont_k k _)).add
              (continuousOn_const.mul (hcont_k k _))).intervalIntegrable_of_Icc ht) fun τ hτ ↦ ?_
        rw [← sum_omegaSubFinset (N (φ k) - 1) (fun q ↦
          b (q.1 + 1, q.2) * (sol (φ k)).c τ (q.1 + 1, q.2) +
            bDot (q.1, q.2 + 1) * (sol (φ k)).c τ (q.1, q.2 + 1))]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦
          add_nonneg (mul_nonneg (hRates p.1 p.2).2.2.1 ((sol (φ k)).nonneg τ hτ.1 _))
            (mul_nonneg (hRates p.1 p.2).2.2.2 ((sol (φ k)).nonneg τ hτ.1 _))
        rw [mem_omegaSubFinset_iff]
        have hleM : p.1.1 + p.1.2 ≤ M := Finset.le_sup (f := fun p : Omega ↦ p.1.1 + p.1.2) hp
        omega
      have hB_le := hmass_le_G0 (φ k)
      have hB_nn : 0 ≤ typeIMassTrunc (N (φ k)) (c0N (φ k)) +
          typeIIMassTrunc (N (φ k)) (c0N (φ k)) := by
        rw [← (sol (φ k)).bdNorm_eq (hN_ge2 (φ k)) le_rfl]; exact bdNorm_nonneg _
      have hm := mul_le_mul_of_nonneg_left (by nlinarith : (typeIMassTrunc (N (φ k)) (c0N (φ k)) +
          typeIIMassTrunc (N (φ k)) (c0N (φ k))) ^ 2 ≤ G₀ ^ 2) (mul_nonneg ht hC_nn)
      linarith
    have hlint_eq : ∑ p ∈ u, ∫⁻ τ in Set.Icc 0 t, ENNReal.ofReal (Ffrag τ p) =
        ENNReal.ofReal (∫ τ in (0 : ℝ)..t, ∑ p ∈ u, Ffrag τ p) := by
      rw [← MeasureTheory.lintegral_finsetSum' u fun p _ ↦ hmeas_p p,
        MeasureTheory.setLIntegral_congr_fun measurableSet_Icc (fun τ hτ ↦
          (ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hFfrag_nn τ hτ.1 p).symm),
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          ((continuousOn_finsetSum u fun p _ ↦ hcont_p p).integrableOn_Icc)
          (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with τ hτ
              exact Finset.sum_nonneg fun p _ ↦ hFfrag_nn τ hτ.1 p),
        MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht]
    rw [hlint_eq]; exact ENNReal.ofReal_le_ofReal hint_u_le
  have hmeas_tsum : AEMeasurable (fun τ ↦ ∑' p : Omega, ENNReal.ofReal (Ffrag τ p))
      (MeasureTheory.volume.restrict (Set.Icc 0 t)) := by
    simp_rw [tsum_eq_iSup_sum]
    exact AEMeasurable.iSup fun s ↦ Finset.aemeasurable_fun_sum s fun p _ ↦ hmeas_p p
  have hae_sum_frag : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
      Summable (fun p : Omega ↦ Ffrag τ p) := by
    filter_upwards [MeasureTheory.ae_lt_top' hmeas_tsum
      (lt_of_le_of_lt hfrag_lint ENNReal.ofReal_lt_top).ne,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with τ hlt hτ
    let fnn : Omega → NNReal := fun p ↦ ⟨Ffrag τ p, hFfrag_nn τ hτ.1 p⟩
    have hne : ∑' p : Omega, (fnn p : ℝ≥0∞) ≠ ⊤ := by
      rw [show (∑' p : Omega, (fnn p : ℝ≥0∞)) = ∑' p : Omega, ENNReal.ofReal (Ffrag τ p) from
        tsum_congr fun p ↦ (ENNReal.ofReal_eq_coe_nnreal (hFfrag_nn τ hτ.1 p)).symm]; exact hlt.ne
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne
  have hcoag_sum : ∀ τ ≥ 0, Summable (fun p : Omega ↦ (a p.1 + aDot p.1) * c τ p.1) := fun τ hτ ↦
    Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (add_nonneg (hRates p.1 p.2).1 (hRates p.1 p.2).2.1) (hc_nn τ hτ p.1 p.2))
      (fun p ↦ by have := mul_le_mul_of_nonneg_right (hC p.1 p.2) (hc_nn τ hτ p.1 p.2); linarith)
      ((hc_X τ hτ).summable_weighted.mul_left C)
  have hae_W : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc 0 t)),
      Summable (fun p : Omega ↦ (a p.1 + aDot p.1) * c τ p.1 +
        b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
        bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1)) := by
    filter_upwards [hae_sum_frag, MeasureTheory.ae_restrict_mem measurableSet_Icc] with τ hsf hτ
    exact ((hcoag_sum τ hτ.1).add hsf).congr fun p ↦ by dsimp only [Ffrag]; ring
  have hmeas_W : MeasureTheory.AEStronglyMeasurable (fun τ ↦ ∑' p : Omega,
      ((a p.1 + aDot p.1) * c τ p.1 + b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
        bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1)))
      (MeasureTheory.volume.restrict (Set.Icc 0 t)) :=
    MeasureTheory.AEStronglyMeasurable.tsum fun p ↦ by
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ h ↦ h.1
      exact (((continuousOn_const.mul ((hc_cont p.1 p.2).mono hsub)).add
        (continuousOn_const.mul ((hc_cont _ (succ_fst_mem_Omega p.1)).mono hsub))).add
        (continuousOn_const.mul
          ((hc_cont _ (succ_snd_mem_Omega p.1)).mono hsub))).aestronglyMeasurable measurableSet_Icc
  refine ⟨hae_W, hmeas_W, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with τ hτ
    exact tsum_nonneg fun p ↦ add_nonneg (add_nonneg
      (mul_nonneg (add_nonneg (hRates p.1 p.2).1 (hRates p.1 p.2).2.1) (hc_nn τ hτ.1 p.1 p.2))
      (mul_nonneg (hRates p.1 p.2).2.2.1 (hc_nn τ hτ.1 _ (succ_fst_mem_Omega p.1))))
      (mul_nonneg (hRates p.1 p.2).2.2.2 (hc_nn τ hτ.1 _ (succ_snd_mem_Omega p.1))))]
  have hle_lint : ∫⁻ τ in Set.Icc 0 t, ENNReal.ofReal (∑' p : Omega, ((a p.1 + aDot p.1) * c τ p.1 +
        b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
        bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) ≤
      ∫⁻ τ in Set.Icc 0 t, (ENNReal.ofReal (C * (typeIMass c0 + typeIIMass c0)) +
        ∑' p : Omega, ENNReal.ofReal (Ffrag τ p)) := by
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [hae_sum_frag, MeasureTheory.ae_restrict_mem measurableSet_Icc] with τ hsf hτ
    have hts_eq : (∑' p : Omega, ((a p.1 + aDot p.1) * c τ p.1 +
          b (p.1.1 + 1, p.1.2) * c τ (p.1.1 + 1, p.1.2) +
          bDot (p.1.1, p.1.2 + 1) * c τ (p.1.1, p.1.2 + 1))) =
        (∑' p : Omega, (a p.1 + aDot p.1) * c τ p.1) + ∑' p : Omega, Ffrag τ p := by
      rw [← (hcoag_sum τ hτ.1).tsum_add hsf]; exact tsum_congr fun p ↦ by dsimp only [Ffrag]; ring
    have hnn1 : 0 ≤ ∑' p : Omega, (a p.1 + aDot p.1) * c τ p.1 := tsum_nonneg fun p : Omega ↦
      mul_nonneg (add_nonneg (hRates p.1 p.2).1 (hRates p.1 p.2).2.1) (hc_nn τ hτ.1 p.1 p.2)
    rw [hts_eq, ENNReal.ofReal_add hnn1 (tsum_nonneg fun p : Omega ↦ hFfrag_nn τ hτ.1 p),
      ENNReal.ofReal_tsum_of_nonneg (hFfrag_nn τ hτ.1) hsf]
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hts_coag : ∑' p : Omega, (a p.1 + aDot p.1) * c τ p.1 ≤
        C * ∑' p : Omega, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c τ p.1 := by
      rw [← tsum_mul_left]
      exact (hcoag_sum τ hτ.1).tsum_le_tsum (fun p ↦ by
        have := mul_le_mul_of_nonneg_right (hC p.1 p.2) (hc_nn τ hτ.1 p.1 p.2); linarith)
        ((hc_X τ hτ.1).summable_weighted.mul_left C)
    have hbd_eq : ∑' p : Omega, ((p.1.1 + p.1.2 : ℕ) : ℝ) * c τ p.1 =
        typeIMass c0 + typeIIMass c0 := by
      have h1 := bdNorm_eq_add_masses (hc_X τ hτ.1)
      rw [(hc_mass τ hτ.1).1, (hc_mass τ hτ.1).2, bdNorm_def] at h1
      rw [← h1]; exact tsum_congr fun p ↦ by rw [abs_of_nonneg (hc_nn τ hτ.1 p.1 p.2)]
    rwa [hbd_eq] at hts_coag
  refine hle_lint.trans_lt ?_
  rw [MeasureTheory.lintegral_add_left' aemeasurable_const]
  refine ENNReal.add_lt_top.mpr ⟨?_, hfrag_lint.trans_lt ENNReal.ofReal_lt_top⟩
  rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top

end Papers.arxiv_2609_29891
