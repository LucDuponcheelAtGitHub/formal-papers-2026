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

public import Papers.arxiv_2609_29891.StrictPositivity
public import Papers.arxiv_2609_29891.SteadyState
public import Papers.arxiv_2609_29891.SubseqCompactness

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Entropy Dissipation Inequality for the Two-Component Becker--Döring System

This module establishes Theorem 1.3 (`entropyInequality`) of Jens Scholten, *Long Time Behaviour of
the Two-Component Becker--Döring System* (`arXiv:2609.29891v2`), together with its Bochner
interval-integral and relative-entropy corollaries, all under standard Lean axioms:

1. **Exact truncated free-energy dissipation**: for strictly positive initial approximations
   $c^{0,k}_p = c^0_p + (k + 1)^{-1} 6^{-(r+s)}$, the smooth $(k + 2)$-truncated Becker--Döring
   solutions (`TruncatedODE.lean`) remain strictly positive on $[0, \infty) \times \Omega_{\le k+2}$
   and satisfy the exact identity
   $V(c^k(t_2)) + \int_{t_1}^{t_2} D^{k+2}(c^k(\tau))\,\mathrm{d}\tau = V(c^k(t_1))$.
2. **Subsequence limit passage and Fatou lower semicontinuity (`entropyInequality`)**: combining
   de la Vallée Poussin superlinear moment bounds (`SuperlinearWeight.lean`), Arzelà--Ascoli
   compactness and strong `bdNorm` convergence (`SubseqCompactness.lean`), strict positivity of the
   limiting global mild solution on $(0, \infty) \times \Omega$ (`StrictPositivity.lean`),
   `bdNorm`-continuity of `freeEnergy` (`SteadyState.lean`), Fatou's lemma on $(t_1, t_2]$, and
   monotone convergence over finite cluster cutoffs yields a strictly positive global mild solution
   satisfying the entropy dissipation inequality on every interval
   $[t_1, t_2] \subseteq [0, \infty)$.
3. **Interval-integral and relative-entropy forms (`entropyInequality_intervalIntegral`,
   `entropyInequality_relEntropy`, `exists_mild_solution_relEntropy`)**: finite integrated
   dissipation, monotonicity of $t \mapsto H[c(t) \mid \bar{c}^{z,w}]$ on $[0, \infty)$, and exact
   transfer of the dissipation inequality from $V(c)$ to $H[c \mid \bar{c}^{z,w}]$ via mass
   conservation for any $(z, w) \in \mathcal{E}$ with $z, w > 0$.

## Main declarations

* `entropyInequality`: Theorem 1.3 (existence of a strictly positive global mild solution
  satisfying the free-energy dissipation inequality).
* `entropyInequality_intervalIntegral`: finiteness and Bochner interval-integral reformulation of
  the free-energy dissipation inequality.
* `relEntropy_equil_sub_eq_freeEnergy_sub`: mass-conserving difference identity
  $H[c(t_1) \mid \bar{c}^{z,w}] - H[c(t_2) \mid \bar{c}^{z,w}] = V(c(t_1)) - V(c(t_2))$.
* `entropyInequality_relEntropy`: relative-entropy monotonicity, finite dissipation, and
  Lebesgue and Bochner dissipation bounds for trajectories satisfying the free-energy inequality.
* `exists_mild_solution_relEntropy`: combined existence corollary in relative-entropy form.

## Source correspondence

* Theorem 1.3 (`entropyInequality`): `Introduction.tex` lines 91–103 (`arXiv:2609.29891v2`).
* Monotonicity of $H[c(t) \mid \bar{c}^{z,w}]$ and finite dissipation in Theorem `longtimeMain`:
  `proofs/longtimeMain.tex` lines 1–16 (`arXiv:2609.29891v2`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal Interval
open Filter Topology

namespace Papers.arxiv_2609_29891

/-! ### Measurability, Pointwise Continuity, and Monotone Exhaustion of Dissipation -/

private noncomputable def dissTerm (a aDot b bDot c : ℕ × ℕ → ℝ) (q : ℕ × ℕ) : ℝ≥0∞ :=
  logDissKernel (a q * c (1, 0) * c q) (b (q.1 + 1, q.2) * c (q.1 + 1, q.2)) +
    logDissKernel (aDot q * c (0, 1) * c q) (bDot (q.1, q.2 + 1) * c (q.1, q.2 + 1))

private lemma measurable_logDissKernel_ed :
    Measurable (fun xy : ℝ × ℝ ↦ logDissKernel xy.1 xy.2) := by
  have h1 : MeasurableSet {xy : ℝ × ℝ | xy.1 ≤ 0 ∧ xy.2 ≤ 0} :=
    isClosed_Iic.measurableSet.prod isClosed_Iic.measurableSet
  have h2 : MeasurableSet {xy : ℝ × ℝ | 0 < xy.1 ∧ 0 < xy.2} :=
    isOpen_Ioi.measurableSet.prod isOpen_Ioi.measurableSet
  have hfun : Measurable
      (fun xy : ℝ × ℝ ↦ ENNReal.ofReal ((xy.1 - xy.2) * Real.log (xy.1 / xy.2))) :=
    ((measurable_fst.sub measurable_snd).mul
      (Real.measurable_log.comp (measurable_fst.div measurable_snd))).ennreal_ofReal
  have heq : (fun xy : ℝ × ℝ ↦ logDissKernel xy.1 xy.2) = fun xy : ℝ × ℝ ↦
      if xy ∈ {xy : ℝ × ℝ | xy.1 ≤ 0 ∧ xy.2 ≤ 0} then (0 : ℝ≥0∞)
      else if xy ∈ {xy : ℝ × ℝ | 0 < xy.1 ∧ 0 < xy.2} then
        ENNReal.ofReal ((xy.1 - xy.2) * Real.log (xy.1 / xy.2))
      else ⊤ := funext fun xy ↦ by rw [logDissKernel_def]; rfl
  rw [heq]
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 hfun measurable_const)

private lemma measurable_dissTerm_subtype {a aDot b bDot : ℕ × ℕ → ℝ}
    {c : ℝ → ℕ × ℕ → ℝ} {s : Set ℝ}
    (hCont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) s)
    {q : ℕ × ℕ} (hq : q ∈ Omega) :
    Measurable (fun τ : s ↦ dissTerm a aDot b bDot (c τ) q) := by
  have hc : ∀ p ∈ Omega, Measurable (fun τ : s ↦ c τ p) :=
    fun p hp ↦ (continuousOn_iff_continuous_domRestrict.mp (hCont p hp)).measurable
  have h10 := hc (1, 0) one_zero_mem_Omega
  have h01 := hc (0, 1) zero_one_mem_Omega
  have hqp := hc q hq
  have hqR := hc (q.1 + 1, q.2) (succ_fst_mem_Omega q)
  have hqS := hc (q.1, q.2 + 1) (succ_snd_mem_Omega q)
  exact (measurable_logDissKernel_ed.comp
      (((measurable_const.mul h10).mul hqp).prodMk (measurable_const.mul hqR))).add
    (measurable_logDissKernel_ed.comp
      (((measurable_const.mul h01).mul hqp).prodMk (measurable_const.mul hqS)))

private lemma aemeasurable_sum_dissTerm_restrict {a aDot b bDot : ℕ × ℕ → ℝ}
    {c : ℝ → ℕ × ℕ → ℝ} {s : Set ℝ} {μ : MeasureTheory.Measure ℝ}
    (hs : MeasurableSet s) (hCont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) s) (M : ℕ) :
    AEMeasurable (fun τ ↦ ∑ q ∈ omegaLe M, dissTerm a aDot b bDot (c τ) q) (μ.restrict s) := by
  refine aemeasurable_restrict_of_measurable_subtype hs ?_
  exact Finset.measurable_sum (omegaLe M) fun q hq ↦
    measurable_dissTerm_subtype hCont (mem_Omega_of_mem_omegaLe hq)

private lemma aemeasurable_dissipation_Icc_ed {a aDot b bDot c0 : ℕ × ℕ → ℝ}
    {c : ℝ → ℕ × ℕ → ℝ} (hSol : IsGlobalMildSolution a aDot b bDot c0 c)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) :
    AEMeasurable (fun τ ↦ dissipation a aDot b bDot (c τ))
      (MeasureTheory.volume.restrict (Set.Icc t₁ t₂)) := by
  have hCont : ∀ p ∈ Omega, ContinuousOn (fun t ↦ c t p) (Set.Icc t₁ t₂) := fun p hp ↦ by
    have hc := (isMildSolution_def.mp hSol).2.2.2.1 p hp
    rw [timeDom_top] at hc
    exact hc.mono fun τ hτ ↦ ht₁.trans hτ.1
  refine aemeasurable_restrict_of_measurable_subtype measurableSet_Icc ?_
  rw [show (fun τ : Set.Icc t₁ t₂ ↦ dissipation a aDot b bDot (c τ)) = _ from
    funext fun τ ↦ dissipation_def a aDot b bDot (c τ)]
  exact Measurable.tsum fun p ↦ measurable_dissTerm_subtype hCont p.2

private lemma logDissKernel_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logDissKernel x y = ENNReal.ofReal ((x - y) * Real.log (x / y)) := by
  rw [logDissKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le.mpr hx)),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx, hy⟩ h)]

private lemma scalar_logDiss_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) * Real.log (x / y) := by
  rcases le_or_gt y x with hyx | hxy
  · exact mul_nonneg (sub_nonneg.mpr hyx) (Real.log_nonneg ((one_le_div hy).mpr hyx))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy.le)
      (Real.log_nonpos (div_pos hx hy).le ((div_le_one hy).mpr hxy.le))

private lemma tendsto_logDissKernel_of_pos {u v : ℕ → ℝ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hu : Tendsto u atTop (nhds x)) (hv : Tendsto v atTop (nhds y)) :
    Tendsto (fun k ↦ logDissKernel (u k) (v k)) atTop (nhds (logDissKernel x y)) := by
  rw [logDissKernel_of_pos hx hy]
  have hreal : Tendsto (fun k ↦ (u k - v k) * Real.log (u k / v k)) atTop
      (nhds ((x - y) * Real.log (x / y))) :=
    (hu.sub hv).mul ((Real.continuousAt_log (div_pos hx hy).ne').tendsto.comp (hu.div hv hy.ne'))
  refine (ENNReal.tendsto_ofReal hreal).congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds hx), hv.eventually (lt_mem_nhds hy)] with k huk hvk
  exact (logDissKernel_of_pos huk hvk).symm

private lemma continuousOn_sum_finset_ed {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) : ContinuousOn (fun τ ↦ ∑ i ∈ s, f i τ) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert j t hj ih =>
    have hcongr : (fun τ ↦ ∑ i ∈ insert j t, f i τ) = fun τ ↦ f j τ + ∑ i ∈ t, f i τ :=
      funext fun τ ↦ Finset.sum_insert hj
    rw [hcongr]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset_ennreal {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ≥0∞} {g : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma dissipation_eq_iSup_omegaLe (a aDot b bDot c : ℕ × ℕ → ℝ) :
    dissipation a aDot b bDot c =
      ⨆ M : ℕ, ∑ q ∈ omegaLe M, dissTerm a aDot b bDot c q := by
  rw [dissipation_def, show (∑' p : Omega,
      (logDissKernel (a p.1 * c (1, 0) * c p.1) (b (p.1.1 + 1, p.1.2) * c (p.1.1 + 1, p.1.2)) +
        logDissKernel (aDot p.1 * c (0, 1) * c p.1)
          (bDot (p.1.1, p.1.2 + 1) * c (p.1.1, p.1.2 + 1)))) =
      ∑' p : Omega, dissTerm a aDot b bDot c p.1 from rfl, tsum_eq_iSup_sum]
  refine le_antisymm (iSup_le fun s ↦ ?_) (iSup_le fun M ↦ ?_)
  · let M := s.sup (fun p : Omega ↦ p.1.1 + p.1.2)
    have hsub : s ⊆ omegaSubFinset M := fun p hp ↦
      mem_omegaSubFinset_iff.mpr (Finset.le_sup (f := fun q : Omega ↦ q.1.1 + q.1.2) hp)
    calc
      ∑ p ∈ s, dissTerm a aDot b bDot c p.1
          ≤ ∑ p ∈ omegaSubFinset M, dissTerm a aDot b bDot c p.1 := Finset.sum_le_sum_of_subset hsub
      _ = ∑ q ∈ omegaLe M, dissTerm a aDot b bDot c q :=
            sum_omegaSubFinset M (dissTerm a aDot b bDot c)
      _ ≤ ⨆ K : ℕ, ∑ q ∈ omegaLe K, dissTerm a aDot b bDot c q :=
            le_iSup (fun K : ℕ ↦ ∑ q ∈ omegaLe K, dissTerm a aDot b bDot c q) M
  · rw [← sum_omegaSubFinset M (dissTerm a aDot b bDot c)]
    exact le_iSup (fun s : Finset Omega ↦ ∑ p ∈ s, dissTerm a aDot b bDot c p.1)
      (omegaSubFinset M)

/-! ### Exact Free-Energy Dissipation for Strictly Positive Truncated Solutions -/

private lemma hasDerivAt_mul_log_div_sub_one {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ u * (Real.log (u / q) - 1)) (Real.log (x / q)) x := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / q) (1 / q) x := (hasDerivAt_id x).div_const q
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (u / q)) ((x / q)⁻¹ * (1 / q)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log (div_pos hx hq).ne').comp x hdiv
  have hsub : HasDerivAt (fun u : ℝ ↦ Real.log (u / q) - 1) ((x / q)⁻¹ * (1 / q) - 0) x :=
    hlog.sub (hasDerivAt_const x (1 : ℝ))
  have hmul := (hasDerivAt_id x).mul hsub
  have hfun : (id * fun u : ℝ ↦ Real.log (u / q) - 1) =
      fun u : ℝ ↦ u * (Real.log (u / q) - 1) := rfl
  have hder : 1 * (Real.log (x / q) - 1) + id x * ((x / q)⁻¹ * (1 / q) - 0) =
      Real.log (x / q) := by
    dsimp only [id]; field_simp [hx.ne', hq.ne']; ring
  rwa [hfun, hder] at hmul

private lemma TruncatedSolution.inXPlus_ed {a aDot b bDot c0N : ℕ × ℕ → ℝ} {N : ℕ}
    (sol : TruncatedSolution a aDot b bDot N c0N) {t : ℝ} (ht : 0 ≤ t) :
    InXPlus (sol.c t) := by
  have hsupp : ∀ w : ℕ × ℕ → ℝ, Summable (fun p : Omega ↦ w p.1 * sol.c t p.1) := fun w ↦
    summable_of_ne_finset_zero (s := omegaSubFinset N) fun p hp ↦ by
      have hnot : p.1 ∉ omegaLe N := fun hle ↦
        hp (mem_omegaSubFinset_iff.mpr (mem_omegaLe_iff.mp hle).2)
      rw [sol.support t p.1 hnot, mul_zero]
  exact ⟨fun p _ ↦ sol.nonneg t ht p, hsupp (fun p ↦ (p.1 : ℝ)), hsupp (fun p ↦ (p.2 : ℝ))⟩

private lemma TruncatedSolution.freeEnergy_eq_sum {a aDot b bDot Q c0N : ℕ × ℕ → ℝ} {N : ℕ}
    (sol : TruncatedSolution a aDot b bDot N c0N) (t : ℝ) :
    freeEnergy Q (sol.c t) =
      ∑ p ∈ omegaLe N, sol.c t p * (Real.log (sol.c t p / Q p) - 1) := by
  rw [freeEnergy_def, tsum_eq_sum (s := omegaSubFinset N) (fun p hp ↦ by
    have hnot : p.1 ∉ omegaLe N := fun hle ↦
      hp (mem_omegaSubFinset_iff.mpr (mem_omegaLe_iff.mp hle).2)
    rw [sol.support t p.1 hnot, zero_mul]),
    sum_omegaSubFinset N (fun p ↦ sol.c t p * (Real.log (sol.c t p / Q p) - 1))]

private lemma mem_omegaLe_shifts {N : ℕ} (hN : 2 ≤ N) {q : ℕ × ℕ} (hq : q ∈ omegaLe (N - 1)) :
    q ∈ omegaLe N ∧ (q.1 + 1, q.2) ∈ omegaLe N ∧ (q.1, q.2 + 1) ∈ omegaLe N ∧
      (1, 0) ∈ omegaLe N ∧ (0, 1) ∈ omegaLe N := by
  rw [mem_omegaLe_iff] at hq
  exact ⟨mem_omegaLe_iff.mpr ⟨hq.1, by omega⟩, mem_omegaLe_iff.mpr ⟨by omega, by omega⟩,
    mem_omegaLe_iff.mpr ⟨by omega, by omega⟩, mem_omegaLe_iff.mpr ⟨by omega, by omega⟩,
    mem_omegaLe_iff.mpr ⟨by omega, by omega⟩⟩

private lemma continuousOn_scalarLogDiss {u v : ℝ → ℝ} {s : Set ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (hu_pos : ∀ τ ∈ s, 0 < u τ) (hv_pos : ∀ τ ∈ s, 0 < v τ) :
    ContinuousOn (fun τ ↦ (u τ - v τ) * Real.log (u τ / v τ)) s :=
  (hu.sub hv).mul
    ((hu.div hv fun τ hτ ↦ (hv_pos τ hτ).ne').log
      fun τ hτ ↦ (div_pos (hu_pos τ hτ) (hv_pos τ hτ)).ne')

private noncomputable def truncDissReal (a aDot b bDot : ℕ × ℕ → ℝ) (N : ℕ)
    (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑ q ∈ omegaLe (N - 1),
    (fluxR a b c q *
        Real.log ((a q * c (1, 0) * c q) / (b (q.1 + 1, q.2) * c (q.1 + 1, q.2))) +
      fluxS aDot bDot c q *
        Real.log ((aDot q * c (0, 1) * c q) / (bDot (q.1, q.2 + 1) * c (q.1, q.2 + 1))))

private lemma TruncatedSolution.hasDerivAt_freeEnergy {a aDot b bDot Q c0N : ℕ × ℕ → ℝ} {N : ℕ}
    (hN : 2 ≤ N)
    (hPos : ∀ p ∈ Omega, 0 < a p ∧ 0 < aDot p ∧ 0 < b (p.1 + 1, p.2) ∧ 0 < bDot (p.1, p.2 + 1))
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (sol : TruncatedSolution a aDot b bDot N c0N)
    (hc0_pos : ∀ p ∈ omegaLe N, 0 < c0N p) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ freeEnergy Q (sol.c τ)) (-truncDissReal a aDot b bDot N (sol.c t)) t := by
  have hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧
      0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) := fun p hp ↦
    ⟨(hPos p hp).1.le, (hPos p hp).2.1.le, (hPos p hp).2.2.1.le, (hPos p hp).2.2.2.le⟩
  obtain ⟨hQpos, hQ10, hQ01, hDB_eq⟩ := satisfiesDetailedBalance_def.mp hDB
  have hcp_pos : ∀ p ∈ omegaLe N, 0 < sol.c t p :=
    fun p hp ↦ sol.strictPos hN hRates hc0_pos ht hp
  let gLog : ℕ × ℕ → ℝ := fun p ↦ Real.log (sol.c t p / Q p)
  have hd_sum : HasDerivAt
      (fun τ ↦ ∑ p ∈ omegaLe N, sol.c τ p * (Real.log (sol.c τ p / Q p) - 1))
      (∑ p ∈ omegaLe N, gLog p * truncRHS a aDot b bDot N (sol.c t) p) t := by
    refine HasDerivAt.fun_sum fun p hp ↦ ?_
    have hd_s := hasDerivAt_mul_log_div_sub_one
      (hQpos p (mem_Omega_of_mem_omegaLe hp)) (hcp_pos p hp)
    exact hd_s.comp t (sol.hasDerivAt t ht p hp)
  rw [show (fun τ ↦ freeEnergy Q (sol.c τ)) =
      fun τ ↦ ∑ p ∈ omegaLe N, sol.c τ p * (Real.log (sol.c τ p / Q p) - 1) from
    funext sol.freeEnergy_eq_sum]
  convert hd_sum using 1
  rw [sum_omegaLe_mul_truncRHS a aDot b bDot hN gLog (sol.c t), truncDissReal,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq_om := mem_Omega_of_mem_omegaLe hq
  obtain ⟨hqN, hqR, hqS, h10N, h01N⟩ := mem_omegaLe_shifts hN hq
  obtain ⟨haq, haDotq, _, _⟩ := hPos q hq_om
  obtain ⟨hb_eq, hbDot_eq⟩ := hDB_eq q hq_om
  have hc10 := hcp_pos _ h10N; have hc01 := hcp_pos _ h01N
  have hcq := hcp_pos _ hqN; have hcqR := hcp_pos _ hqR; have hcqS := hcp_pos _ hqS
  have hQq := hQpos q hq_om
  have hQqR := hQpos (q.1 + 1, q.2) (succ_fst_mem_Omega q)
  have hQqS := hQpos (q.1, q.2 + 1) (succ_snd_mem_Omega q)
  have hratioR : (a q * sol.c t (1, 0) * sol.c t q) /
        (b (q.1 + 1, q.2) * sol.c t (q.1 + 1, q.2)) =
      (sol.c t (1, 0) * (sol.c t q / Q q)) / (sol.c t (q.1 + 1, q.2) / Q (q.1 + 1, q.2)) := by
    rw [hb_eq]; field_simp [haq.ne', hQq.ne', hQqR.ne', hcqR.ne']
  have hratioS : (aDot q * sol.c t (0, 1) * sol.c t q) /
        (bDot (q.1, q.2 + 1) * sol.c t (q.1, q.2 + 1)) =
      (sol.c t (0, 1) * (sol.c t q / Q q)) / (sol.c t (q.1, q.2 + 1) / Q (q.1, q.2 + 1)) := by
    rw [hbDot_eq]; field_simp [haDotq.ne', hQq.ne', hQqS.ne', hcqS.ne']
  have hlogR : delr gLog (q.1 + 1, q.2) - gLog (1, 0) =
      -Real.log ((a q * sol.c t (1, 0) * sol.c t q) /
        (b (q.1 + 1, q.2) * sol.c t (q.1 + 1, q.2))) := by
    rw [delr_succ_fst gLog hq_om, hratioR,
      Real.log_div (mul_pos hc10 (div_pos hcq hQq)).ne' (div_pos hcqR hQqR).ne',
      Real.log_mul hc10.ne' (div_pos hcq hQq).ne']
    dsimp only [gLog]; rw [hQ10, div_one]; ring
  have hlogS : dels gLog (q.1, q.2 + 1) - gLog (0, 1) =
      -Real.log ((aDot q * sol.c t (0, 1) * sol.c t q) /
        (bDot (q.1, q.2 + 1) * sol.c t (q.1, q.2 + 1))) := by
    rw [dels_succ_snd gLog hq_om, hratioS,
      Real.log_div (mul_pos hc01 (div_pos hcq hQq)).ne' (div_pos hcqS hQqS).ne',
      Real.log_mul hc01.ne' (div_pos hcq hQq).ne']
    dsimp only [gLog]; rw [hQ01, div_one]; ring
  rw [hlogR, hlogS]; ring

private lemma TruncatedSolution.freeEnergy_dissipation_identity
    {a aDot b bDot Q c0N : ℕ × ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hPos : ∀ p ∈ Omega, 0 < a p ∧ 0 < aDot p ∧ 0 < b (p.1 + 1, p.2) ∧ 0 < bDot (p.1, p.2 + 1))
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (sol : TruncatedSolution a aDot b bDot N c0N)
    (hc0_pos : ∀ p ∈ omegaLe N, 0 < c0N p)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    freeEnergy Q (sol.c t₂) ≤ freeEnergy Q (sol.c t₁) ∧
      ∫⁻ τ in Set.Icc t₁ t₂, ∑ q ∈ omegaLe (N - 1), dissTerm a aDot b bDot (sol.c τ) q =
        ENNReal.ofReal (freeEnergy Q (sol.c t₁) - freeEnergy Q (sol.c t₂)) := by
  have hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧
      0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) := fun p hp ↦
    ⟨(hPos p hp).1.le, (hPos p hp).2.1.le, (hPos p hp).2.2.1.le, (hPos p hp).2.2.2.le⟩
  have hcp_pos : ∀ τ : ℝ, 0 ≤ τ → ∀ p ∈ omegaLe N, 0 < sol.c τ p :=
    fun τ hτ p hp ↦ sol.strictPos hN hRates hc0_pos hτ hp
  have hcont_c : ∀ p ∈ omegaLe N, ContinuousOn (fun τ ↦ sol.c τ p) (Set.Icc t₁ t₂) :=
    fun p hp τ hτ ↦ (sol.hasDerivAt τ (ht₁.trans hτ.1) p hp).continuousAt.continuousWithinAt
  have hcont_diss : ContinuousOn (fun τ ↦ truncDissReal a aDot b bDot N (sol.c τ))
      (Set.Icc t₁ t₂) := by
    refine continuousOn_sum_finset_ed (omegaLe (N - 1)) fun q hq ↦ ?_
    obtain ⟨hqN, hqR, hqS, h10N, h01N⟩ := mem_omegaLe_shifts hN hq
    obtain ⟨haq, haDotq, hbq, hbDotq⟩ := hPos q (mem_Omega_of_mem_omegaLe hq)
    exact (continuousOn_scalarLogDiss
        ((continuousOn_const.mul (hcont_c _ h10N)).mul (hcont_c _ hqN))
        (continuousOn_const.mul (hcont_c _ hqR))
        (fun τ hτ ↦ mul_pos (mul_pos haq (hcp_pos τ (ht₁.trans hτ.1) _ h10N))
          (hcp_pos τ (ht₁.trans hτ.1) _ hqN))
        (fun τ hτ ↦ mul_pos hbq (hcp_pos τ (ht₁.trans hτ.1) _ hqR))).add
      (continuousOn_scalarLogDiss
        ((continuousOn_const.mul (hcont_c _ h01N)).mul (hcont_c _ hqN))
        (continuousOn_const.mul (hcont_c _ hqS))
        (fun τ hτ ↦ mul_pos (mul_pos haDotq (hcp_pos τ (ht₁.trans hτ.1) _ h01N))
          (hcp_pos τ (ht₁.trans hτ.1) _ hqN))
        (fun τ hτ ↦ mul_pos hbDotq (hcp_pos τ (ht₁.trans hτ.1) _ hqS)))
  have hterm_eq : ∀ τ : ℝ, 0 ≤ τ → ∀ q ∈ omegaLe (N - 1),
      0 ≤ fluxR a b (sol.c τ) q *
          Real.log ((a q * sol.c τ (1, 0) * sol.c τ q) /
            (b (q.1 + 1, q.2) * sol.c τ (q.1 + 1, q.2))) ∧
      0 ≤ fluxS aDot bDot (sol.c τ) q *
          Real.log ((aDot q * sol.c τ (0, 1) * sol.c τ q) /
            (bDot (q.1, q.2 + 1) * sol.c τ (q.1, q.2 + 1))) ∧
      ENNReal.ofReal (fluxR a b (sol.c τ) q *
          Real.log ((a q * sol.c τ (1, 0) * sol.c τ q) /
            (b (q.1 + 1, q.2) * sol.c τ (q.1 + 1, q.2))) +
        fluxS aDot bDot (sol.c τ) q *
          Real.log ((aDot q * sol.c τ (0, 1) * sol.c τ q) /
            (bDot (q.1, q.2 + 1) * sol.c τ (q.1, q.2 + 1)))) =
        dissTerm a aDot b bDot (sol.c τ) q := fun τ hτ q hq ↦ by
    obtain ⟨hqN, hqR, hqS, h10N, h01N⟩ := mem_omegaLe_shifts hN hq
    obtain ⟨haq, haDotq, hbq, hbDotq⟩ := hPos q (mem_Omega_of_mem_omegaLe hq)
    have hxR := mul_pos (mul_pos haq (hcp_pos τ hτ _ h10N)) (hcp_pos τ hτ _ hqN)
    have hyR := mul_pos hbq (hcp_pos τ hτ _ hqR)
    have hxS := mul_pos (mul_pos haDotq (hcp_pos τ hτ _ h01N)) (hcp_pos τ hτ _ hqN)
    have hyS := mul_pos hbDotq (hcp_pos τ hτ _ hqS)
    have hnnR := scalar_logDiss_nonneg hxR hyR
    have hnnS := scalar_logDiss_nonneg hxS hyS
    rw [fluxR_apply, fluxS_apply]
    refine ⟨hnnR, hnnS, ?_⟩
    rw [ENNReal.ofReal_add hnnR hnnS, dissTerm, logDissKernel_of_pos hxR hyR,
      logDissKernel_of_pos hxS hyS]
  have hdiss_nn : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ truncDissReal a aDot b bDot N (sol.c τ) := fun τ hτ ↦
    Finset.sum_nonneg fun q hq ↦ add_nonneg (hterm_eq τ hτ q hq).1 (hterm_eq τ hτ q hq).2.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂
    (fun τ hτ ↦
      (sol.hasDerivAt_freeEnergy hN hPos hDB hc0_pos
        (ht₁.trans hτ.1)).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ sol.hasDerivAt_freeEnergy hN hPos hDB hc0_pos (ht₁.trans hτ.1.le))
    (hcont_diss.neg.intervalIntegrable_of_Icc ht₁₂)
  change ∫ τ in t₁..t₂, -(truncDissReal a aDot b bDot N (sol.c τ)) =
    freeEnergy Q (sol.c t₂) - freeEnergy Q (sol.c t₁) at hftc
  rw [intervalIntegral.integral_neg] at hftc
  have hint_eq : ∫ τ in t₁..t₂, truncDissReal a aDot b bDot N (sol.c τ) =
      freeEnergy Q (sol.c t₁) - freeEnergy Q (sol.c t₂) := by linarith
  have hint_nn : 0 ≤ ∫ τ in t₁..t₂, truncDissReal a aDot b bDot N (sol.c τ) :=
    intervalIntegral.integral_nonneg ht₁₂ fun τ hτ ↦ hdiss_nn τ (ht₁.trans hτ.1)
  refine ⟨by linarith, ?_⟩
  rw [← hint_eq, intervalIntegral.integral_of_le ht₁₂, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcont_diss.integrableOn_Icc
      (Filter.Eventually.mp (MeasureTheory.ae_restrict_mem measurableSet_Icc)
        (Filter.Eventually.of_forall fun τ hτ ↦ hdiss_nn τ (ht₁.trans hτ.1)))]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc ?_
  intro τ hτ
  dsimp only [truncDissReal]
  rw [ENNReal.ofReal_sum_of_nonneg fun q hq ↦
    add_nonneg (hterm_eq τ (ht₁.trans hτ.1) q hq).1 (hterm_eq τ (ht₁.trans hτ.1) q hq).2.1]
  exact Finset.sum_congr rfl fun q hq ↦ ((hterm_eq τ (ht₁.trans hτ.1) q hq).2.2).symm

/-! ### Superlinear Weight Growth and Strictly Positive Initial Perturbations -/

private lemma superlinear_weight_le_pow_three {g : ℕ → ℝ}
    (hg1 : g 1 = 1) (hg_inc : ∀ n : ℕ, 1 ≤ n → 1 ≤ g (n + 1) - g n)
    (hg_growth : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (g (n + 1) - g n) ≤ 2 * g n) :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ (3 : ℝ) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨by linarith [hg1], by linarith [hg1, show (3 : ℝ) ^ 1 = 3 by norm_num]⟩
  | succ m hm ih =>
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdiff_nn : 0 ≤ g (m + 1) - g m := by linarith [hg_inc m hm]
    have hdiff_le : g (m + 1) - g m ≤ (m : ℝ) * (g (m + 1) - g m) :=
      le_mul_of_one_le_left hdiff_nn hm1
    have hstep : g (m + 1) ≤ 3 * g m := by linarith [hg_growth m hm]
    exact ⟨by linarith [ih.1, hg_inc m hm],
      calc g (m + 1) ≤ 3 * g m := hstep
        _ ≤ 3 * (3 : ℝ) ^ m := mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = (3 : ℝ) ^ (m + 1) := by ring⟩

private lemma summable_half_pow_omega :
    Summable (fun p : Omega ↦ (1 / 2 : ℝ) ^ (p.1.1 + p.1.2)) := by
  refine summable_omega_of_radial (g := fun n ↦ (1 / 2 : ℝ) ^ n) (fun _ _ ↦ by positivity) ?_
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have h0 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact (h1.add h0).congr fun n ↦ by push_cast; ring

/-! ### Entropy Dissipation Inequality and Relative-Entropy Corollaries -/

private lemma pass_dissipation_of_truncated {a aDot b bDot Q c0 : ℕ × ℕ → ℝ}
    {c0N : ℕ → ℕ × ℕ → ℝ} {φ : ℕ → ℕ} {c : ℝ → ℕ × ℕ → ℝ}
    (hPos : ∀ p ∈ Omega, 0 < a p ∧ 0 < aDot p ∧ 0 < b (p.1 + 1, p.2) ∧ 0 < bDot (p.1, p.2 + 1))
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (hRoot : HasRootBounds Q) (hφ : StrictMono φ)
    (sol : ∀ k, TruncatedSolution a aDot b bDot (k + 2) (c0N k))
    (hc0N_pos : ∀ k : ℕ, ∀ p ∈ omegaLe (k + 2), 0 < c0N k p)
    (hSol : IsGlobalMildSolution a aDot b bDot c0 c)
    (hStrictPos : ∀ t > 0, ∀ p ∈ Omega, 0 < c t p)
    (hUnif : ∀ T ≥ 0, ∀ p ∈ Omega,
      TendstoUniformlyOn (fun k t ↦ (sol (φ k)).c t p) (fun t ↦ c t p) atTop (Set.Icc 0 T))
    (hNorm : ∀ t ≥ 0,
      Tendsto (fun k ↦ bdNorm (fun p ↦ (sol (φ k)).c t p - c t p)) atTop (nhds 0))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    freeEnergy Q (c t₂) ≤ freeEnergy Q (c t₁) ∧
      ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≤
        ENNReal.ofReal (freeEnergy Q (c t₁) - freeEnergy Q (c t₂)) := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  have hc_t₁ : InXPlus (c t₁) := hSol.2.1 t₁ (by simp [ht₁])
  have hc_t₂ : InXPlus (c t₂) := hSol.2.1 t₂ (by simp [ht₂])
  have hV₁ : Tendsto (fun k ↦ freeEnergy Q ((sol (φ k)).c t₁)) atTop
      (nhds (freeEnergy Q (c t₁))) :=
    tendsto_freeEnergy_of_bdNorm hRoot (fun k ↦ (sol (φ k)).inXPlus_ed ht₁) hc_t₁ (hNorm t₁ ht₁)
  have hV₂ : Tendsto (fun k ↦ freeEnergy Q ((sol (φ k)).c t₂)) atTop
      (nhds (freeEnergy Q (c t₂))) :=
    tendsto_freeEnergy_of_bdNorm hRoot (fun k ↦ (sol (φ k)).inXPlus_ed ht₂) hc_t₂ (hNorm t₂ ht₂)
  have hk_id : ∀ k : ℕ,
      freeEnergy Q ((sol (φ k)).c t₂) ≤ freeEnergy Q ((sol (φ k)).c t₁) ∧
      ∫⁻ τ in Set.Icc t₁ t₂, ∑ q ∈ omegaLe (φ k + 1), dissTerm a aDot b bDot ((sol (φ k)).c τ) q =
        ENNReal.ofReal
          (freeEnergy Q ((sol (φ k)).c t₁) - freeEnergy Q ((sol (φ k)).c t₂)) := fun k ↦
    (sol (φ k)).freeEnergy_dissipation_identity (by omega : 2 ≤ φ k + 2) hPos hDB
      (hc0N_pos (φ k)) ht₁ ht₁₂
  have hV_le : freeEnergy Q (c t₂) ≤ freeEnergy Q (c t₁) :=
    le_of_tendsto_of_tendsto hV₂ hV₁ (Filter.Eventually.of_forall fun k ↦ (hk_id k).1)
  refine ⟨hV_le, ?_⟩
  have hRHS_lim : Tendsto
      (fun k ↦ ENNReal.ofReal
        (freeEnergy Q ((sol (φ k)).c t₁) - freeEnergy Q ((sol (φ k)).c t₂)))
      atTop (nhds (ENNReal.ofReal (freeEnergy Q (c t₁) - freeEnergy Q (c t₂)))) :=
    ENNReal.tendsto_ofReal (hV₁.sub hV₂)
  have hCont_c : ∀ p ∈ Omega, ContinuousOn (fun τ ↦ c τ p) (Set.Icc t₁ t₂) := fun p hp ↦ by
    have hc := (isMildSolution_def.mp hSol).2.2.2.1 p hp
    rw [timeDom_top] at hc
    exact hc.mono fun τ hτ ↦ ht₁.trans hτ.1
  have hCont_k : ∀ k : ℕ, ∀ p ∈ Omega,
      ContinuousOn (fun τ ↦ (sol (φ k)).c τ p) (Set.Ioc t₁ t₂) := fun k p _ ↦ by
    by_cases hpN : p ∈ omegaLe (φ k + 2)
    · exact fun τ hτ ↦
        ((sol (φ k)).hasDerivAt τ (ht₁.trans hτ.1.le) p hpN).continuousAt.continuousWithinAt
    · exact continuousOn_const.congr fun τ _ ↦ (sol (φ k)).support τ p hpN
  have hM_bound : ∀ M : ℕ,
      ∫⁻ τ in Set.Icc t₁ t₂, ∑ q ∈ omegaLe M, dissTerm a aDot b bDot (c τ) q ≤
        ENNReal.ofReal (freeEnergy Q (c t₁) - freeEnergy Q (c t₂)) := fun M ↦ by
    have hpt_lim : ∀ τ ∈ Set.Ioc t₁ t₂,
        Tendsto (fun k ↦ ∑ q ∈ omegaLe M, dissTerm a aDot b bDot ((sol (φ k)).c τ) q)
          atTop (nhds (∑ q ∈ omegaLe M, dissTerm a aDot b bDot (c τ) q)) := fun τ hτ ↦ by
      have hτ_pos : 0 < τ := lt_of_le_of_lt ht₁ hτ.1
      have hτ_Icc : τ ∈ Set.Icc 0 t₂ := ⟨hτ_pos.le, hτ.2⟩
      have hlim_p : ∀ p ∈ Omega, Tendsto (fun k ↦ (sol (φ k)).c τ p) atTop (nhds (c τ p)) :=
        fun p hp ↦ (hUnif t₂ ht₂ p hp).tendsto_at hτ_Icc
      refine tendsto_sum_finset_ennreal (omegaLe M) fun q hq ↦ ?_
      have hq_om := mem_Omega_of_mem_omegaLe hq
      obtain ⟨haq, haDotq, hbq, hbDotq⟩ := hPos q hq_om
      have hR := tendsto_logDissKernel_of_pos
        (mul_pos (mul_pos haq (hStrictPos τ hτ_pos _ one_zero_mem_Omega))
          (hStrictPos τ hτ_pos q hq_om))
        (mul_pos hbq (hStrictPos τ hτ_pos _ (succ_fst_mem_Omega q)))
        ((tendsto_const_nhds.mul (hlim_p _ one_zero_mem_Omega)).mul (hlim_p q hq_om))
        (tendsto_const_nhds.mul (hlim_p _ (succ_fst_mem_Omega q)))
      have hS := tendsto_logDissKernel_of_pos
        (mul_pos (mul_pos haDotq (hStrictPos τ hτ_pos _ zero_one_mem_Omega))
          (hStrictPos τ hτ_pos q hq_om))
        (mul_pos hbDotq (hStrictPos τ hτ_pos _ (succ_snd_mem_Omega q)))
        ((tendsto_const_nhds.mul (hlim_p _ zero_one_mem_Omega)).mul (hlim_p q hq_om))
        (tendsto_const_nhds.mul (hlim_p _ (succ_snd_mem_Omega q)))
      exact hR.add hS
    have hfatou := MeasureTheory.lintegral_liminf_le'
      (μ := MeasureTheory.volume.restrict (Set.Ioc t₁ t₂))
      (f := fun k τ ↦ ∑ q ∈ omegaLe M, dissTerm a aDot b bDot ((sol (φ k)).c τ) q)
      (u := atTop) fun k ↦ aemeasurable_sum_dissTerm_restrict measurableSet_Ioc (hCont_k k) M
    have hlhs : ∫⁻ τ in Set.Icc t₁ t₂, ∑ q ∈ omegaLe M, dissTerm a aDot b bDot (c τ) q =
        ∫⁻ τ in Set.Ioc t₁ t₂,
          Filter.liminf (fun k ↦ ∑ q ∈ omegaLe M, dissTerm a aDot b bDot ((sol (φ k)).c τ) q)
            atTop := by
      rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
      exact MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
        (hpt_lim τ hτ).liminf_eq.symm
    have hev_le : ∀ᶠ k in atTop,
        (∫⁻ τ in Set.Ioc t₁ t₂, ∑ q ∈ omegaLe M, dissTerm a aDot b bDot ((sol (φ k)).c τ) q) ≤
          ENNReal.ofReal
            (freeEnergy Q ((sol (φ k)).c t₁) - freeEnergy Q ((sol (φ k)).c t₂)) := by
      filter_upwards [Filter.eventually_ge_atTop M] with k hk
      have hφk : M ≤ φ k + 1 := le_trans hk (le_trans (hφ.id_le k) (Nat.le_succ _))
      have hsub : omegaLe M ⊆ omegaLe (φ k + 1) := fun q hq ↦
        mem_omegaLe_iff.mpr ⟨(mem_omegaLe_iff.mp hq).1, (mem_omegaLe_iff.mp hq).2.trans hφk⟩
      rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc, ← (hk_id k).2]
      exact MeasureTheory.lintegral_mono fun τ ↦ Finset.sum_le_sum_of_subset hsub
    calc
      ∫⁻ τ in Set.Icc t₁ t₂, ∑ q ∈ omegaLe M, dissTerm a aDot b bDot (c τ) q
          ≤ Filter.liminf
              (fun k ↦ ∫⁻ τ in Set.Ioc t₁ t₂,
                ∑ q ∈ omegaLe M, dissTerm a aDot b bDot ((sol (φ k)).c τ) q) atTop := by
            rw [hlhs]; exact hfatou
      _ ≤ Filter.liminf
            (fun k ↦ ENNReal.ofReal
              (freeEnergy Q ((sol (φ k)).c t₁) - freeEnergy Q ((sol (φ k)).c t₂))) atTop :=
            Filter.liminf_le_liminf hev_le
      _ = ENNReal.ofReal (freeEnergy Q (c t₁) - freeEnergy Q (c t₂)) := hRHS_lim.liminf_eq
  have hmono_M : Monotone
      (fun (M : ℕ) (τ : ℝ) ↦ ∑ q ∈ omegaLe M, dissTerm a aDot b bDot (c τ) q) :=
    fun M₁ M₂ hM τ ↦ Finset.sum_le_sum_of_subset fun q hq ↦
      mem_omegaLe_iff.mpr ⟨(mem_omegaLe_iff.mp hq).1, (mem_omegaLe_iff.mp hq).2.trans hM⟩
  have heq_sup : (∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)) =
      ⨆ M : ℕ, ∫⁻ τ in Set.Icc t₁ t₂, ∑ q ∈ omegaLe M, dissTerm a aDot b bDot (c τ) q := by
    simp only [dissipation_eq_iSup_omegaLe]
    exact MeasureTheory.lintegral_iSup'
      (fun M ↦ aemeasurable_sum_dissTerm_restrict measurableSet_Icc hCont_c M)
      (Filter.Eventually.of_forall fun τ M₁ M₂ hM ↦ hmono_M hM τ)
  rw [heq_sup]
  exact iSup_le hM_bound

/-- **Entropy dissipation inequality**: under sublinear strictly positive coagulation rates,
strictly positive fragmentation rates satisfying detailed balance with a root-bounded partition
function $Q$, and initial datum $c^0 \in X^+$ with non-zero Type I and Type II monomer masses,
there exists a global mild solution $c$ on $[0, \infty)$ that is strictly positive on
$(0, \infty) \times \Omega$ and satisfies
$V(c(t_2)) + \int_{t_1}^{t_2} D(c(\tau))\,\mathrm{d}\tau \le V(c(t_1))$ for all
$0 \le t_1 \le t_2$. -/
theorem entropyInequality {a aDot b bDot Q c0 : ℕ × ℕ → ℝ}
    (hCoag : HasSublinearCoag a aDot)
    (hPos : ∀ p ∈ Omega, 0 < a p ∧ 0 < aDot p ∧ 0 < b (p.1 + 1, p.2) ∧ 0 < bDot (p.1, p.2 + 1))
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (hRoot : HasRootBounds Q) (hc0 : InXPlus c0)
    (hρ : typeIMass c0 ≠ 0) (hσ : typeIIMass c0 ≠ 0) :
    ∃ c : ℝ → ℕ × ℕ → ℝ,
      IsGlobalMildSolution a aDot b bDot c0 c ∧
      (∀ t > 0, ∀ p ∈ Omega, 0 < c t p) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        freeEnergy Q (c t₂) ≤ freeEnergy Q (c t₁) ∧
        ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≤
          ENNReal.ofReal (freeEnergy Q (c t₁) - freeEnergy Q (c t₂))) := by
  have hρ_pos : 0 < typeIMass c0 := lt_of_le_of_ne (typeIMass_nonneg hc0) hρ.symm
  have hσ_pos : 0 < typeIIMass c0 := lt_of_le_of_ne (typeIIMass_nonneg hc0) hσ.symm
  have hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) :=
    fun p hp ↦ ⟨(hPos p hp).2.2.1.le, (hPos p hp).2.2.2.le⟩
  have hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧
      0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) := fun p hp ↦
    ⟨(hPos p hp).1.le, (hPos p hp).2.1.le, (hPos p hp).2.2.1.le, (hPos p hp).2.2.2.le⟩
  obtain ⟨g, hg1, hg_inc, hg_growth, hg_super, hg_sum⟩ := exists_superlinear_weight hc0
  have hg_pow := superlinear_weight_le_pow_three hg1 hg_inc hg_growth
  let c0N : ℕ → ℕ × ℕ → ℝ := fun k p ↦
    c0 p + (1 / ((k + 1 : ℕ) : ℝ)) * (1 / 6 : ℝ) ^ (p.1 + p.2)
  have hc0N_pos : ∀ k : ℕ, ∀ p ∈ omegaLe (k + 2), 0 < c0N k p := fun k p hp ↦
    add_pos_of_nonneg_of_pos (hc0.nonneg (mem_Omega_of_mem_omegaLe hp)) (by positivity)
  have hc0N_lim : ∀ p ∈ Omega, Tendsto (fun k ↦ c0N k p) atTop (nhds (c0 p)) := fun p _ ↦ by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ by push_cast; rfl
    simpa only [c0N, zero_mul, add_zero] using
      tendsto_const_nhds.add (hinv.mul_const ((1 / 6 : ℝ) ^ (p.1 + p.2)))
  have hsol_k : ∀ k : ℕ, ∃ s : TruncatedSolution a aDot b bDot (k + 2) (c0N k), True := fun k ↦
    let ⟨s⟩ := exists_truncatedSolution (by omega : 2 ≤ k + 2) hRates
      (fun p hp ↦ (hc0N_pos k p hp).le)
    ⟨s, trivial⟩
  choose sol _ using hsol_k
  let G₀ : ℝ := (∑' p : Omega, g (p.1.1 + p.1.2) * c0 p.1) +
    ∑' p : Omega, (1 / 2 : ℝ) ^ (p.1.1 + p.1.2)
  have hG₀ : ∀ k : ℕ, ∑ p ∈ omegaLe (k + 2), g (p.1 + p.2) * c0N k p ≤ G₀ := fun k ↦ by
    have hsplit : ∑ p ∈ omegaLe (k + 2), g (p.1 + p.2) * c0N k p =
        (∑ p ∈ omegaLe (k + 2), g (p.1 + p.2) * c0 p) +
          ∑ p ∈ omegaLe (k + 2),
            g (p.1 + p.2) * ((1 / ((k + 1 : ℕ) : ℝ)) * (1 / 6 : ℝ) ^ (p.1 + p.2)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c0N]; ring
    have h1 : ∑ p ∈ omegaLe (k + 2), g (p.1 + p.2) * c0 p ≤
        ∑' p : Omega, g (p.1.1 + p.1.2) * c0 p.1 := by
      rw [← sum_omegaSubFinset (k + 2) (fun p ↦ g (p.1 + p.2) * c0 p)]
      exact hg_sum.sum_le_tsum (omegaSubFinset (k + 2)) fun p _ ↦
        mul_nonneg (hg_pow _ (mem_Omega_iff.mp p.2)).1 (hc0.nonneg p.2)
    have hinv_le : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity)
    have h2 : ∑ p ∈ omegaLe (k + 2),
          g (p.1 + p.2) * ((1 / ((k + 1 : ℕ) : ℝ)) * (1 / 6 : ℝ) ^ (p.1 + p.2)) ≤
        ∑' p : Omega, (1 / 2 : ℝ) ^ (p.1.1 + p.1.2) := by
      calc
        ∑ p ∈ omegaLe (k + 2),
            g (p.1 + p.2) * ((1 / ((k + 1 : ℕ) : ℝ)) * (1 / 6 : ℝ) ^ (p.1 + p.2))
            ≤ ∑ p ∈ omegaLe (k + 2), (1 / 2 : ℝ) ^ (p.1 + p.2) :=
              Finset.sum_le_sum fun p hp ↦ by
                have hp1 := (mem_omegaLe_iff.mp hp).1
                have hm1 := mul_le_mul_of_nonneg_right hinv_le
                  (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) (p.1 + p.2))
                rw [one_mul] at hm1
                calc
                  g (p.1 + p.2) * ((1 / ((k + 1 : ℕ) : ℝ)) * (1 / 6 : ℝ) ^ (p.1 + p.2))
                      ≤ g (p.1 + p.2) * (1 / 6 : ℝ) ^ (p.1 + p.2) :=
                        mul_le_mul_of_nonneg_left hm1 (hg_pow _ hp1).1
                  _ ≤ (3 : ℝ) ^ (p.1 + p.2) * (1 / 6 : ℝ) ^ (p.1 + p.2) :=
                        mul_le_mul_of_nonneg_right (hg_pow _ hp1).2 (by positivity)
                  _ = (1 / 2 : ℝ) ^ (p.1 + p.2) := by rw [← mul_pow]; norm_num
        _ = ∑ p ∈ omegaSubFinset (k + 2), (1 / 2 : ℝ) ^ (p.1.1 + p.1.2) :=
              (sum_omegaSubFinset (k + 2) (fun p ↦ (1 / 2 : ℝ) ^ (p.1 + p.2))).symm
        _ ≤ ∑' p : Omega, (1 / 2 : ℝ) ^ (p.1.1 + p.1.2) :=
              summable_half_pow_omega.sum_le_tsum (omegaSubFinset (k + 2))
                fun _ _ ↦ by positivity
    rw [hsplit]; exact add_le_add h1 h2
  obtain ⟨φ, hφ, c, hSol, hUnif, hNorm⟩ :=
    exists_subseq_isGlobalMildSolution_of_truncated hCoag hb hc0
      (N := fun k ↦ k + 2) (fun k ↦ by omega) (Filter.tendsto_add_atTop_nat 2)
      (fun k p hp ↦ (hc0N_pos k p hp).le) hc0N_lim sol
      (by norm_num : (0 : ℝ) ≤ 2) hg1 hg_inc hg_growth hg_super hG₀
  have hStrictPos := strictPos_of_isMildSolution hCoag hPos hSol hρ_pos hσ_pos
  exact ⟨c, hSol, hStrictPos, fun _ _ ht₁ ht₁₂ ↦
    pass_dissipation_of_truncated hPos hDB hRoot hφ sol hc0N_pos hSol hStrictPos hUnif hNorm
      ht₁ ht₁₂⟩

/-- **Interval-integral reformulation of the free-energy dissipation inequality**: for any global
mild solution $c$ satisfying $V(c(t_2)) \le V(c(t_1))$ and
$\int_{[t_1, t_2]} D(c(\tau))\,\mathrm{d}\tau \le \mathrm{ofReal}(V(c(t_1)) - V(c(t_2)))$, the
integrated dissipation is finite and both the Lebesgue `.toReal` integral and the Bochner interval
integral satisfy $V(c(t_2)) + \int_{t_1}^{t_2} D(c(\tau))\,\mathrm{d}\tau \le V(c(t_1))$. -/
theorem entropyInequality_intervalIntegral {a aDot b bDot Q c0 : ℕ × ℕ → ℝ}
    {c : ℝ → ℕ × ℕ → ℝ} (hSol : IsGlobalMildSolution a aDot b bDot c0 c)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hV : freeEnergy Q (c t₂) ≤ freeEnergy Q (c t₁))
    (hDiss : ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≤
      ENNReal.ofReal (freeEnergy Q (c t₁) - freeEnergy Q (c t₂))) :
    ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≠ ⊤ ∧
      freeEnergy Q (c t₂) +
        (∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)).toReal ≤
          freeEnergy Q (c t₁) ∧
      freeEnergy Q (c t₂) + ∫ τ in t₁..t₂, (dissipation a aDot b bDot (c τ)).toReal ≤
        freeEnergy Q (c t₁) := by
  have hFin : ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≠ ⊤ :=
    (hDiss.trans_lt ENNReal.ofReal_lt_top).ne
  have htoReal : (∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)).toReal ≤
      freeEnergy Q (c t₁) - freeEnergy Q (c t₂) := by
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDiss
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hV)] at hm
  have hMeas := aemeasurable_dissipation_Icc_ed hSol ht₁ (t₂ := t₂)
  have hint_eq : (∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)).toReal =
      ∫ τ in t₁..t₂, (dissipation a aDot b bDot (c τ)).toReal := by
    rw [← MeasureTheory.integral_toReal hMeas (MeasureTheory.ae_lt_top' hMeas hFin),
      MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht₁₂]
  exact ⟨hFin, by linarith, by rw [← hint_eq]; linarith⟩

/-- **Mass-conserving difference identity between relative entropy and free energy**: along any
global mild solution under sublinear non-negative coagulation and non-negative fragmentation, for
any $(z, w) \in \mathcal{E}$ with $z, w > 0$ and any $t_1, t_2 \ge 0$,
$H[c(t_1) \mid \bar{c}^{z,w}] - H[c(t_2) \mid \bar{c}^{z,w}] = V(c(t_1)) - V(c(t_2))$. -/
theorem relEntropy_equil_sub_eq_freeEnergy_sub {a aDot b bDot Q c0 : ℕ × ℕ → ℝ}
    {c : ℝ → ℕ × ℕ → ℝ} (hCoag : HasSublinearCoag a aDot)
    (hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (hRoot : HasRootBounds Q) (hSol : IsGlobalMildSolution a aDot b bDot c0 c)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (hzw : (z, w) ∈ regionOfExistence Q)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    relEntropy (c t₁) (equil Q z w) - relEntropy (c t₂) (equil Q z w) =
      freeEnergy Q (c t₁) - freeEnergy Q (c t₂) := by
  have hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧
      0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) := fun p hp ↦
    ⟨(hCoag.1 p hp).1, (hCoag.1 p hp).2, (hb p hp).1, (hb p hp).2⟩
  have hdom₁ : t₁ ∈ timeDom ⊤ := by simp [ht₁]
  have hdom₂ : t₂ ∈ timeDom ⊤ := by simp [ht₂]
  rw [relEntropy_equil_eq hRoot (hSol.2.1 t₁ hdom₁) hz hw hzw,
    relEntropy_equil_eq hRoot (hSol.2.1 t₂ hdom₂) hz hw hzw,
    typeIMass_eq_of_isMildSolution hSol hRates hdom₁,
    typeIMass_eq_of_isMildSolution hSol hRates hdom₂,
    typeIIMass_eq_of_isMildSolution hSol hRates hdom₁,
    typeIIMass_eq_of_isMildSolution hSol hRates hdom₂]
  ring

/-- **Relative-entropy dissipation and monotonicity**: for any global mild solution $c$ satisfying
the free-energy dissipation inequality and any $(z, w) \in \mathcal{E}$ with $z, w > 0$, the
relative entropy $t \mapsto H[c(t) \mid \bar{c}^{z,w}]$ is antitone on $[0, \infty)$ and controls
both the Lebesgue and Bochner integrals of $D(c(\tau))$ on every interval
$[t_1, t_2] \subseteq [0, \infty)$. -/
theorem entropyInequality_relEntropy {a aDot b bDot Q c0 : ℕ × ℕ → ℝ}
    {c : ℝ → ℕ × ℕ → ℝ} (hCoag : HasSublinearCoag a aDot)
    (hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1))
    (hRoot : HasRootBounds Q) (hSol : IsGlobalMildSolution a aDot b bDot c0 c)
    (hEnt : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      freeEnergy Q (c t₂) ≤ freeEnergy Q (c t₁) ∧
      ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≤
        ENNReal.ofReal (freeEnergy Q (c t₁) - freeEnergy Q (c t₂)))
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (hzw : (z, w) ∈ regionOfExistence Q) :
    AntitoneOn (fun t ↦ relEntropy (c t) (equil Q z w)) (Set.Ici 0) ∧
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≠ ⊤ ∧
        ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≤
          ENNReal.ofReal
            (relEntropy (c t₁) (equil Q z w) - relEntropy (c t₂) (equil Q z w)) ∧
        relEntropy (c t₂) (equil Q z w) +
          (∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)).toReal ≤
            relEntropy (c t₁) (equil Q z w) ∧
        relEntropy (c t₂) (equil Q z w) +
          ∫ τ in t₁..t₂, (dissipation a aDot b bDot (c τ)).toReal ≤
            relEntropy (c t₁) (equil Q z w) := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_, fun t₁ t₂ ht₁ ht₁₂ ↦ ?_⟩
  · have hsub := relEntropy_equil_sub_eq_freeEnergy_sub hCoag hb hRoot hSol hz hw hzw ht₁ ht₂
    have hV := (hEnt t₁ t₂ ht₁ ht₁₂).1
    linarith
  · obtain ⟨hV, hDiss⟩ := hEnt t₁ t₂ ht₁ ht₁₂
    obtain ⟨hFin, htoR, hint⟩ := entropyInequality_intervalIntegral hSol ht₁ ht₁₂ hV hDiss
    have hsub := relEntropy_equil_sub_eq_freeEnergy_sub hCoag hb hRoot hSol hz hw hzw
      ht₁ (ht₁.trans ht₁₂)
    exact ⟨hFin, hsub ▸ hDiss, by linarith, by linarith⟩

/-- **Existence of a strictly positive global mild solution dissipating relative entropy**: under
sublinear strictly positive coagulation rates, strictly positive fragmentation rates satisfying
detailed balance with a root-bounded partition function $Q$, and initial datum $c^0 \in X^+$ with
non-zero Type I and Type II monomer masses, there exists a strictly positive global mild solution
$c$ on $[0, \infty)$ whose relative entropy against $\bar{c}^{z,w}$ is antitone on $[0, \infty)$
and dominates the integrated dissipation on every $[t_1, t_2] \subseteq [0, \infty)$ for all
$(z, w) \in \mathcal{E}$ with $z, w > 0$. -/
theorem exists_mild_solution_relEntropy {a aDot b bDot Q c0 : ℕ × ℕ → ℝ}
    (hCoag : HasSublinearCoag a aDot)
    (hPos : ∀ p ∈ Omega, 0 < a p ∧ 0 < aDot p ∧ 0 < b (p.1 + 1, p.2) ∧ 0 < bDot (p.1, p.2 + 1))
    (hDB : SatisfiesDetailedBalance a aDot b bDot Q)
    (hRoot : HasRootBounds Q) (hc0 : InXPlus c0)
    (hρ : typeIMass c0 ≠ 0) (hσ : typeIIMass c0 ≠ 0) :
    ∃ c : ℝ → ℕ × ℕ → ℝ,
      IsGlobalMildSolution a aDot b bDot c0 c ∧
      (∀ t > 0, ∀ p ∈ Omega, 0 < c t p) ∧
      ∀ z w : ℝ, 0 < z → 0 < w → (z, w) ∈ regionOfExistence Q →
        AntitoneOn (fun t ↦ relEntropy (c t) (equil Q z w)) (Set.Ici 0) ∧
        ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
          ∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ) ≠ ⊤ ∧
          relEntropy (c t₂) (equil Q z w) +
            (∫⁻ τ in Set.Icc t₁ t₂, dissipation a aDot b bDot (c τ)).toReal ≤
              relEntropy (c t₁) (equil Q z w) ∧
          relEntropy (c t₂) (equil Q z w) +
            ∫ τ in t₁..t₂, (dissipation a aDot b bDot (c τ)).toReal ≤
              relEntropy (c t₁) (equil Q z w) := by
  obtain ⟨c, hSol, hStrictPos, hEnt⟩ := entropyInequality hCoag hPos hDB hRoot hc0 hρ hσ
  have hb : ∀ p ∈ Omega, 0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) :=
    fun p hp ↦ ⟨(hPos p hp).2.2.1.le, (hPos p hp).2.2.2.le⟩
  refine ⟨c, hSol, hStrictPos, fun z w hz hw hzw ↦ ?_⟩
  obtain ⟨hAnti, hInt⟩ := entropyInequality_relEntropy hCoag hb hRoot hSol hEnt hz hw hzw
  exact ⟨hAnti, fun t₁ t₂ ht₁ ht₁₂ ↦
    let ⟨hFin, _, htoR, hint⟩ := hInt t₁ t₂ ht₁ ht₁₂
    ⟨hFin, htoR, hint⟩⟩

end Papers.arxiv_2609_29891
