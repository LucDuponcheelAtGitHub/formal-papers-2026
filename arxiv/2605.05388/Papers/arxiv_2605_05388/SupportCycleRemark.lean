module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2605_05388.Defs
public import Papers.arxiv_2605_05388.HybridSequence
public import Papers.arxiv_2605_05388.RhoConstant

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2605_05388.CirculationDecomposition
import Papers.arxiv_2605_05388.FiniteSupportEfronStein
import Papers.arxiv_2605_05388.ProductMultilinearity

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Remark 1: Support-Cycle-Length Bounds, Exchangeable Constant 1, and Witnesses

Formalizes Remark 1 (`Efron-Stein.tex`, lines 199--205) of
*The Efron-Stein inequality for identically distributed pairs* (Jnaneshwar Baslingker and Bálint
Virág, `arXiv:2605.05388`), including:

1. Support-cycle-length bounds replacing $k_i$ by the maximal simple directed cycle length in the
   support digraph of $(X_i, Y_i)$.
2. Recovery of the classical Efron--Stein constant $1$ for finite-support independent exchangeable
   pairs via 2-cycle decomposition (`exists_two_cycle_measure_decomp_of_symmetric`).
3. A compiling counterexample showing that an exchangeable and independent pair on `Fin 3` can
   have a simple directed cycle of length `3` in its support digraph, together with a non-vacuity
   witness for `efronStein_finiteSupport` on non-exchangeable 3-cycle shifts.

## Main declarations

* `Papers.arxiv_2605_05388.efronStein_finiteSupport_complex_of_supportCycleLen_le`,
  `Papers.arxiv_2605_05388.efronStein_finiteSupport_complex_of_supportCycleLen_le_sup_div_two`,
  `Papers.arxiv_2605_05388.efronStein_finiteSupport_of_supportCycleLen_le`,
  `Papers.arxiv_2605_05388.efronStein_finiteSupport_of_supportCycleLen_le_sup_div_two`:
  Remark 1 bounds replacing $k_i$ by the maximal simple directed cycle length in the support of
  $(X_i, Y_i)$.
* `Papers.arxiv_2605_05388.efronStein_finiteSupport_complex_exchangeable_const_one`,
  `Papers.arxiv_2605_05388.efronStein_finiteSupport_exchangeable_const_one`:
  recovery of the classical Efron--Stein constant $1$ for finite-support independent exchangeable
  pairs.
* `Papers.arxiv_2605_05388.exists_exchangeable_and_indep_fin3_support_cycle_length_three`:
  counterexample showing that an exchangeable and independent pair on `Fin 3` can have a simple
  directed cycle of length `3` in its support digraph, refuting the literal claim in Remark 1.
* `Papers.arxiv_2605_05388.exists_finiteSupport_threeCycle_witness`:
  non-vacuity witness for `Papers.arxiv_2605_05388.efronStein_finiteSupport` on `Fin 2 → Fin 3`
  with non-exchangeable 3-cycle shifts.

## Source correspondence

* `Efron-Stein.tex`:
  - Remark 1 (lines 199--205):
    `Papers.arxiv_2605_05388.efronStein_finiteSupport_of_supportCycleLen_le`,
    `Papers.arxiv_2605_05388.efronStein_finiteSupport_of_supportCycleLen_le_sup_div_two`,
    `Papers.arxiv_2605_05388.efronStein_finiteSupport_exchangeable_const_one`.

## Formalization Notes

* In `Efron-Stein.tex` (Remark 1, lines 204--205), it is claimed
  that when each pair $(X_i, Y_i)$ is exchangeable (or independent), the maximal cycle length in the
  support of $(X_i, Y_i)$ is at most $2$. In fact, any exchangeable or independent pair supported on
  all pairs of a set of size at least $3$ (such as i.i.d. uniform variables on `Fin 3`) contains
  directed cycles of length $3$ in its support; what holds is the existence of a convex
  decomposition of the joint law into simple cycles of length at most $2$
  (`Papers.arxiv_2605_05388.exists_two_cycle_measure_decomp_of_symmetric`), which suffices for
  `Papers.arxiv_2605_05388.efronStein_finiteSupport_exchangeable_const_one`. See
  `Papers.arxiv_2605_05388.exists_exchangeable_and_indep_fin3_support_cycle_length_three`.
* Because each coordinate pair is supported almost surely on a finite set $S_i$, boundedness of
  $f$ on $\prod_i S_i$ is automatic; accordingly, the theorems in this module omit global
  boundedness on the ambient product space $\prod_i \alpha_i$ and require only `Measurable f`.
-/

public section

namespace Papers.arxiv_2605_05388

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section SupportCycleRemark

private def mapSimpleCycle {S T : Type*} (f : S → T) (hf : Function.Injective f)
    (c : SimpleCycle S) : SimpleCycle T where
  verts := c.verts.map f
  nonempty := by simp [c.nonempty]
  nodup := c.nodup.map hf

private lemma mapSimpleCycle_len {S T : Type*} (f : S → T) (hf : Function.Injective f)
    (c : SimpleCycle S) : (mapSimpleCycle f hf c).len = c.len := by
  rw [SimpleCycle.len_def, SimpleCycle.len_def]
  exact List.length_map f

private lemma mapSimpleCycle_vertex {S T : Type*} (f : S → T) (hf : Function.Injective f)
    (c : SimpleCycle S) (k : Fin (mapSimpleCycle f hf c).len) :
    (mapSimpleCycle f hf c).vertex k = f (c.vertex (k.cast (mapSimpleCycle_len f hf c))) := by
  rw [SimpleCycle.vertex_def, SimpleCycle.vertex_def]
  simp only [mapSimpleCycle, List.getElem_map]
  rfl

private lemma mapSimpleCycle_nextVertex {S T : Type*} (f : S → T) (hf : Function.Injective f)
    (c : SimpleCycle S) (k : Fin (mapSimpleCycle f hf c).len) :
    (mapSimpleCycle f hf c).nextVertex k =
      f (c.nextVertex (k.cast (mapSimpleCycle_len f hf c))) := by
  rw [SimpleCycle.nextVertex_def, SimpleCycle.nextVertex_def]
  simp only [mapSimpleCycle, List.getElem_map, SimpleCycle.len_def, List.length_map]
  rfl

private lemma exists_cycle_decomp_of_supportCycleLen_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    (hsupp : ∀ i, ∃ S : Finset (α i), ∀ᵐ ω ∂P, X i ω ∈ S) {m : Fin n → ℕ}
    (hcyc : ∀ i (c : SimpleCycle (α i)),
      (∀ k : Fin c.len, 0 < P.real {ω | X i ω = c.vertex k ∧ Y i ω = c.nextVertex k}) →
        c.len ≤ m i) :
    ∀ i, ∃ (S : Finset (α i)) (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle (↥S)),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, (c r).len ≤ m i) ∧
      P.map (fun ω ↦ (X i ω, Y i ω)) =
        (∑ r : Fin R, ENNReal.ofReal (w r) • (c r).measure).map
          (Prod.map Subtype.val Subtype.val) := by
  intro i
  obtain ⟨S, hS⟩ := hsupp i
  obtain ⟨μS, hμS_prob, hμS_marg, hμS_push, hμS_real, _⟩ :=
    exists_finset_measure_bridge (hX i) (hY i) (hident i) hS
  obtain ⟨R, w, c, hw_pos, hw_sum, hμS_eq, hpos⟩ :=
    exists_convex_cycle_measure_decomp_of_map_fst_eq_map_snd μS hμS_marg
  refine ⟨S, R, w, c, fun r ↦ (hw_pos r).le, hw_sum, fun r ↦ ?_, ?_⟩
  · let c' := mapSimpleCycle Subtype.val Subtype.coe_injective (c r)
    have hlen : c'.len = (c r).len := mapSimpleCycle_len _ _ _
    rw [← hlen]
    refine hcyc i c' fun k ↦ ?_
    have hk_eq : {ω | X i ω = c'.vertex k ∧ Y i ω = c'.nextVertex k} =
        {ω | X i ω = ((c r).vertex (k.cast hlen)).1 ∧
          Y i ω = ((c r).nextVertex (k.cast hlen)).1} := by
      simp only [c', mapSimpleCycle_vertex, mapSimpleCycle_nextVertex]
    rw [hk_eq, ← hμS_real]
    exact hpos r (k.cast hlen)
  · rw [hμS_push, hμS_eq]

/-- **Complex Remark 1 bound via support cycle lengths**: if each `X i` has finite almost-sure
support and every simple directed cycle in the support digraph
`{(x, y) | 0 < P.real {ω | X i ω = x ∧ Y i ω = y}}` has length at most `m i`, then the complex
Efron--Stein inequality holds with constant `rhoConst m`. -/
theorem efronStein_finiteSupport_complex_of_supportCycleLen_le {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hsupp : ∀ i, ∃ S : Finset (α i), ∀ᵐ ω ∂P, X i ω ∈ S) {m : Fin n → ℕ}
    (hcyc : ∀ i (c : SimpleCycle (α i)),
      (∀ k : Fin c.len, 0 < P.real {ω | X i ω = c.vertex k ∧ Y i ω = c.nextVertex k}) →
        c.len ≤ m i)
    {f : (∀ i, α i) → ℂ} (hf_meas : Measurable f) :
    ∫ ω, ‖hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω‖ ^ 2 ∂P ≤
      rhoConst m * ∑ i : Fin n,
        ∫ ω, ‖hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω‖ ^ 2 ∂P :=
  efronStein_finiteSupport_complex_of_cycleLen_le hX hY hind
    (exists_cycle_decomp_of_supportCycleLen_le hX hY hident hsupp fun i c hc ↦ hcyc i c hc)
    hf_meas

/-- **Upper-bound form of `efronStein_finiteSupport_complex_of_supportCycleLen_le`**:
replaces $\rho(m)$ by $\max_i m_i / 2$. -/
theorem efronStein_finiteSupport_complex_of_supportCycleLen_le_sup_div_two {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hsupp : ∀ i, ∃ S : Finset (α i), ∀ᵐ ω ∂P, X i ω ∈ S) {m : Fin n → ℕ}
    (hcyc : ∀ i (c : SimpleCycle (α i)),
      (∀ k : Fin c.len, 0 < P.real {ω | X i ω = c.vertex k ∧ Y i ω = c.nextVertex k}) →
        c.len ≤ m i)
    {f : (∀ i, α i) → ℂ} (hf_meas : Measurable f) :
    ∫ ω, ‖hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω‖ ^ 2 ∂P ≤
      ((↑(Finset.univ.sup m) : ℝ) / 2) * ∑ i : Fin n,
        ∫ ω, ‖hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω‖ ^ 2 ∂P :=
  efronStein_finiteSupport_complex_of_cycleLen_le_sup_div_two hX hY hind
    (exists_cycle_decomp_of_supportCycleLen_le hX hY hident hsupp fun i c hc ↦ hcyc i c hc)
    hf_meas

/-- **Real Remark 1 bound via support cycle lengths**: if each `X i` has finite almost-sure
support and every simple directed cycle in the support digraph
`{(x, y) | 0 < P.real {ω | X i ω = x ∧ Y i ω = y}}` has length at most `m i`, then the real
Efron--Stein inequality holds with constant `rhoConst m`. -/
theorem efronStein_finiteSupport_of_supportCycleLen_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hsupp : ∀ i, ∃ S : Finset (α i), ∀ᵐ ω ∂P, X i ω ∈ S) {m : Fin n → ℕ}
    (hcyc : ∀ i (c : SimpleCycle (α i)),
      (∀ k : Fin c.len, 0 < P.real {ω | X i ω = c.vertex k ∧ Y i ω = c.nextVertex k}) →
        c.len ≤ m i)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      rhoConst m * ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P :=
  efronStein_finiteSupport_of_cycleLen_le hX hY hind
    (exists_cycle_decomp_of_supportCycleLen_le hX hY hident hsupp fun i c hc ↦ hcyc i c hc)
    hf_meas

/-- **Upper-bound form of `efronStein_finiteSupport_of_supportCycleLen_le`**:
replaces $\rho(m)$ by $\max_i m_i / 2$. -/
theorem efronStein_finiteSupport_of_supportCycleLen_le_sup_div_two {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hsupp : ∀ i, ∃ S : Finset (α i), ∀ᵐ ω ∂P, X i ω ∈ S) {m : Fin n → ℕ}
    (hcyc : ∀ i (c : SimpleCycle (α i)),
      (∀ k : Fin c.len, 0 < P.real {ω | X i ω = c.vertex k ∧ Y i ω = c.nextVertex k}) →
        c.len ≤ m i)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      ((↑(Finset.univ.sup m) : ℝ) / 2) * ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P :=
  efronStein_finiteSupport_of_cycleLen_le_sup_div_two hX hY hind
    (exists_cycle_decomp_of_supportCycleLen_le hX hY hident hsupp fun i c hc ↦ hcyc i c hc)
    hf_meas

private lemma exists_two_cycle_decomp_of_exchangeable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hexch : ∀ i, IsExchangeablePair (X i) (Y i) P)
    (hsupp : ∀ i, ∃ S : Finset (α i), ∀ᵐ ω ∂P, X i ω ∈ S) :
    ∀ i, ∃ (S : Finset (α i)) (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle (↥S)),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, (c r).len ≤ 2) ∧
      P.map (fun ω ↦ (X i ω, Y i ω)) =
        (∑ r : Fin R, ENNReal.ofReal (w r) • (c r).measure).map
          (Prod.map Subtype.val Subtype.val) := by
  intro i
  obtain ⟨S, hS⟩ := hsupp i
  obtain ⟨μS, hμS_prob, _, hμS_push, _, hμS_swap⟩ :=
    exists_finset_measure_bridge (hexch i).aemeasurable_fst (hexch i).aemeasurable_snd
      (hexch i).identDistrib hS
  obtain ⟨R, w, c, hw_pos, hw_sum, hlen, hμS_eq, _⟩ :=
    exists_two_cycle_measure_decomp_of_symmetric μS (hμS_swap (hexch i))
  exact ⟨S, R, w, c, fun r ↦ (hw_pos r).le, hw_sum, hlen, by rw [hμS_push, hμS_eq]⟩

/-- **Complex Efron--Stein constant `1` for finite-support independent exchangeable pairs**:
via 2-cycle decomposition (`exists_two_cycle_measure_decomp_of_symmetric`) and
`rhoConst_const_two_eq_one`, any mutually independent family of finite-support exchangeable pairs
satisfies the complex Efron--Stein inequality with constant `1`. -/
theorem efronStein_finiteSupport_complex_exchangeable_const_one {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hexch : ∀ i, IsExchangeablePair (X i) (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hsupp : ∀ i, ∃ S : Finset (α i), ∀ᵐ ω ∂P, X i ω ∈ S)
    {f : (∀ i, α i) → ℂ} (hf_meas : Measurable f) :
    ∫ ω, ‖hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω‖ ^ 2 ∂P ≤
      ∑ i : Fin n,
        ∫ ω, ‖hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω‖ ^ 2 ∂P := by
  rcases n with _ | n
  · simp [Fin.last]
  · have hmain := efronStein_finiteSupport_complex_of_cycleLen_le
      (fun i ↦ (hexch i).aemeasurable_fst) (fun i ↦ (hexch i).aemeasurable_snd) hind
      (exists_two_cycle_decomp_of_exchangeable hexch hsupp) hf_meas
    rwa [rhoConst_const_two_eq_one, one_mul] at hmain

private lemma complex_ofReal_hybridInterp_sq {n : ℕ} {Ω : Type*} {α : Fin n → Type*}
    (f : (∀ i, α i) → ℝ) (X Y : ∀ i, Ω → α i) (s t : Fin (n + 1)) (ω : Ω) :
    ‖hybridInterp (fun x ↦ (f x : ℂ)) X Y s ω - hybridInterp (fun x ↦ (f x : ℂ)) X Y t ω‖ ^ 2 =
      (hybridInterp f X Y s ω - hybridInterp f X Y t ω) ^ 2 := by
  simp only [hybridInterp_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Efron--Stein constant `1` for finite-support independent exchangeable pairs**:
recovers the classical Efron--Stein constant `1` for measurable real-valued functions. -/
theorem efronStein_finiteSupport_exchangeable_const_one {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {X Y : ∀ i, Ω → α i} (hexch : ∀ i, IsExchangeablePair (X i) (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hsupp : ∀ i, ∃ S : Finset (α i), ∀ᵐ ω ∂P, X i ω ∈ S)
    {f : (∀ i, α i) → ℝ} (hf_meas : Measurable f) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P := by
  let fC : (∀ i, α i) → ℂ := fun x ↦ (f x : ℂ)
  have hfC_meas : Measurable fC := Complex.continuous_ofReal.measurable.comp hf_meas
  have hC_complex := efronStein_finiteSupport_complex_exchangeable_const_one hexch hind hsupp
    hfC_meas
  simpa only [fC, complex_ofReal_hybridInterp_sq] using hC_complex

/-- **Compiling counterexample to the literal support-cycle-length claim in Remark 1**:
taking `P = uniformOn Set.univ` on `Fin 3 × Fin 3` and the single pair `(X 0, Y 0) = (ω.1, ω.2)`,
the pair is both exchangeable (`IsExchangeablePair (X 0) (Y 0) P`) and independent
(`IndepFun (X 0) (Y 0) P` and `iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P`), yet the simple cycle
`[0, 1, 2]` of length `3` has strictly positive probability on every directed edge in the support of
`(X 0, Y 0)`, contradicting the literal claim in lines 204--205 that the maximal cycle length in the
support is at most `2`. -/
theorem exists_exchangeable_and_indep_fin3_support_cycle_length_three :
    ∃ (P : Measure (Fin 3 × Fin 3)) (X Y : Fin 1 → (Fin 3 × Fin 3) → Fin 3)
      (c : SimpleCycle (Fin 3)),
      P = uniformOn Set.univ ∧
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, Measurable (Y i)) ∧
      (∀ ω, X 0 ω = ω.1 ∧ Y 0 ω = ω.2) ∧
      IsExchangeablePair (X 0) (Y 0) P ∧
      IndepFun (X 0) (Y 0) P ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      c.len = 3 ∧
      (∀ k : Fin c.len, 0 < P.real {ω | X 0 ω = c.vertex k ∧ Y 0 ω = c.nextVertex k}) := by
  let P : Measure (Fin 3 × Fin 3) := uniformOn Set.univ
  let X : Fin 1 → (Fin 3 × Fin 3) → Fin 3 := fun _ ω ↦ ω.1
  let Y : Fin 1 → (Fin 3 × Fin 3) → Fin 3 := fun _ ω ↦ ω.2
  let c : SimpleCycle (Fin 3) := ⟨[0, 1, 2], by decide, by decide⟩
  have hX : ∀ i, Measurable (X i) := fun _ ↦ measurable_fst
  have hY : ∀ i, Measurable (Y i) := fun _ ↦ measurable_snd
  have hexch : IsExchangeablePair (X 0) (Y 0) P := by
    rw [isExchangeablePair_iff]
    refine ⟨((hX 0).prodMk (hY 0)).aemeasurable, ((hY 0).prodMk (hX 0)).aemeasurable, ?_⟩
    have hswap_mp : MeasurePreserving Prod.swap P P :=
      bijective_measurePreserving_uniformOn Prod.swap_bijective
    change P.map id = P.map Prod.swap
    rw [Measure.map_id, hswap_mp.map_eq]
  have hP_sing : ∀ a b : Fin 3, P {(a, b)} = (9 : ℝ≥0∞)⁻¹ := fun a b ↦ by
    simp [P, uniformOn_univ]
  have hind0 : IndepFun (X 0) (Y 0) P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map (hX 0).aemeasurable (hY 0).aemeasurable).2 ?_
    change P.map id = (P.map Prod.fst).prod (P.map Prod.snd)
    rw [Measure.map_id, Measure.ext_iff_singleton]
    rintro ⟨a, b⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.map_apply measurable_fst (measurableSet_singleton a),
      Measure.map_apply measurable_snd (measurableSet_singleton b)]
    have hpre1 : Prod.fst ⁻¹' ({a} : Set (Fin 3)) =
        ⋃ y ∈ (Finset.univ : Finset (Fin 3)), {(a, y)} := by
      ext ⟨u, v⟩; simp [eq_comm]
    have hpre2 : Prod.snd ⁻¹' ({b} : Set (Fin 3)) =
        ⋃ x ∈ (Finset.univ : Finset (Fin 3)), {(x, b)} := by
      ext ⟨u, v⟩; simp [eq_comm]
    rw [hpre1, measure_biUnion_finset (fun y₁ _ y₂ _ hy ↦ by simp [hy])
          (fun y _ ↦ measurableSet_singleton _),
        hpre2, measure_biUnion_finset (fun x₁ _ x₂ _ hx ↦ by simp [hx])
          (fun x _ ↦ measurableSet_singleton _)]
    simp_rw [hP_sing]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Set.singleton_prod_singleton, hP_sing a b,
      show (9 : ℝ≥0∞) = 3 * 3 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    simp only [Nat.cast_ofNat]
    rw [← mul_assoc (3 : ℝ≥0∞) 3⁻¹ 3⁻¹, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hindPairs : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := iIndepFun.of_subsingleton
  have hc_len : c.len = 3 := by rw [SimpleCycle.len_def]; decide
  have hpos : ∀ k : Fin c.len, 0 < P.real {ω | X 0 ω = c.vertex k ∧ Y 0 ω = c.nextVertex k} := by
    intro k
    have hset : {ω : Fin 3 × Fin 3 | X 0 ω = c.vertex k ∧ Y 0 ω = c.nextVertex k} =
        {(c.vertex k, c.nextVertex k)} := by
      ext ⟨u, v⟩
      simp [X, Y, Prod.ext_iff]
    rw [hset, measureReal_def, hP_sing]
    norm_num
  exact ⟨P, X, Y, c, rfl, inferInstance, hX, hY, fun _ ↦ ⟨rfl, rfl⟩,
    hexch, hind0, hindPairs, hc_len, hpos⟩

/-- **Non-vacuity witness for `efronStein_finiteSupport`**:
on `Fin 2 → Fin 3` with product uniform measure, taking `X i ω = ω i` and the non-exchangeable
3-cycle shifts `Y i ω = (X i ω + 1) mod 3`, the pairs `(X i, Y i)` are identically distributed and
mutually independent across `i`, not exchangeable, and satisfy `efronStein_finiteSupport` with
`k = ![3, 3]` and exact values `2 / 9 ≤ rhoConst ![3, 3] * (4 / 9)` for
`f x = if x 0 = 0 ∧ x 1 = 0 then 1 else 0`. -/
theorem exists_finiteSupport_threeCycle_witness :
    ∃ (P : Measure (Fin 2 → Fin 3)) (X Y : Fin 2 → (Fin 2 → Fin 3) → Fin 3)
      (f : (Fin 2 → Fin 3) → ℝ),
      P = (Measure.pi fun _ : Fin 2 ↦ uniformOn (Set.univ : Set (Fin 3))) ∧
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, Measurable (Y i)) ∧
      (∀ i ω, X i ω = ω i ∧ Y i ω = ⟨((X i ω).val + 1) % 3, Nat.mod_lt _ (by decide)⟩) ∧
      (∀ i, IdentDistrib (X i) (Y i) P P) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i, ¬ IsExchangeablePair (X i) (Y i) P) ∧
      Measurable f ∧
      (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧
      (∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P = 2 / 9) ∧
      (∑ i : Fin 2,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P = 4 / 9) ∧
      (∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
        rhoConst (![3, 3] : Fin 2 → ℕ) * ∑ i : Fin 2,
          ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P) := by
  let μ : Fin 2 → Measure (Fin 3) := fun _ ↦ uniformOn (Set.univ : Set (Fin 3))
  let P : Measure (Fin 2 → Fin 3) := Measure.pi μ
  let X : Fin 2 → (Fin 2 → Fin 3) → Fin 3 := fun i ω ↦ ω i
  let shift : Fin 3 → Fin 3 := fun a ↦ ⟨(a.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let Y : Fin 2 → (Fin 2 → Fin 3) → Fin 3 := fun i ω ↦ shift (ω i)
  let f : (Fin 2 → Fin 3) → ℝ := fun x ↦ if x 0 = 0 ∧ x 1 = 0 then 1 else 0
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hY : ∀ i, Measurable (Y i) := fun i ↦ measurable_of_countable (Y i)
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C := ⟨1, fun x ↦ by dsimp [f]; split_ifs <;> norm_num⟩
  have hshift_bij : Function.Bijective shift := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun b ↦ ⟨(b.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
    · intro a; apply Fin.ext; fin_cases a <;> decide
    · intro b; apply Fin.ext; fin_cases b <;> decide
  have hident : ∀ i, IdentDistrib (X i) (Y i) P P := fun i ↦ by
    refine ⟨(hX i).aemeasurable, (hY i).aemeasurable, ?_⟩
    have hmp := measurePreserving_eval μ i
    have hshift_mp : MeasurePreserving shift (μ i) (μ i) :=
      bijective_measurePreserving_uniformOn hshift_bij
    change P.map (X i) = P.map (shift ∘ X i)
    rw [← Measure.map_map (measurable_of_countable shift) (hX i), hmp.map_eq, hshift_mp.map_eq]
  have hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    iIndepFun_pi (X := fun (_ : Fin 2) (a : Fin 3) ↦ (a, shift a))
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
  have hnot_exch : ∀ i, ¬ IsExchangeablePair (X i) (Y i) P := by
    intro i hi
    have hmap := hi.map_eq
    have h1 := congrArg (fun m : Measure (Fin 3 × Fin 3) ↦ m {((0 : Fin 3), (1 : Fin 3))}) hmap
    have hL : (P.map (fun ω ↦ (X i ω, Y i ω))) {((0 : Fin 3), (1 : Fin 3))} = (3 : ℝ≥0∞)⁻¹ := by
      have hcomp : (fun ω ↦ (X i ω, Y i ω)) = (fun a : Fin 3 ↦ (a, shift a)) ∘ X i := rfl
      rw [hcomp, ← Measure.map_map (measurable_of_countable _) (hX i),
        (measurePreserving_eval μ i).map_eq,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hpre : (fun a : Fin 3 ↦ (a, shift a)) ⁻¹' {((0 : Fin 3), (1 : Fin 3))} =
          {(0 : Fin 3)} := by
        ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, shift]
        fin_cases a <;> decide
      rw [hpre, show μ i = uniformOn Set.univ from rfl, uniformOn_univ, Measure.count_singleton,
        Fintype.card_fin]
      norm_num
    have hR : (P.map (fun ω ↦ (Y i ω, X i ω))) {((0 : Fin 3), (1 : Fin 3))} = 0 := by
      have hcomp : (fun ω ↦ (Y i ω, X i ω)) = (fun a : Fin 3 ↦ (shift a, a)) ∘ X i := rfl
      rw [hcomp, ← Measure.map_map (measurable_of_countable _) (hX i),
        (measurePreserving_eval μ i).map_eq,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hpre : (fun a : Fin 3 ↦ (shift a, a)) ⁻¹' {((0 : Fin 3), (1 : Fin 3))} = ∅ := by
        ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, shift]
        fin_cases a <;> decide
      rw [hpre, measure_empty]
    rw [hL, hR] at h1
    norm_num at h1
  have hsupp : ∀ i : Fin 2, ∃ S : Finset (Fin 3), S.card ≤ (![3, 3] : Fin 2 → ℕ) i ∧
      ∀ᵐ ω ∂P, X i ω ∈ S := fun i ↦
    ⟨Finset.univ, by fin_cases i <;> decide, ae_of_all P fun _ ↦ Finset.mem_univ _⟩
  have hES := efronStein_finiteSupport (fun i ↦ (hX i).aemeasurable)
    (fun i ↦ (hY i).aemeasurable) hident hind hsupp hf_meas
  have hP_eval : ∀ g : (Fin 2 → Fin 3) → ℝ,
      ∫ ω, g ω ∂P = (9 : ℝ)⁻¹ * ∑ ω : Fin 2 → Fin 3, g ω := by
    intro g
    have heq : P = Measure.pi fun _ : Fin 2 ↦ uniformOn (Set.univ : Set (Fin 3)) := rfl
    rw [heq, integral_pi_uniformOn_fin (fun _ ↦ 3) (fun _ ↦ by omega)]
    norm_num
  have hLHS : ∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P = 2 / 9 := by
    rw [hP_eval]
    have hsum : ∑ ω : Fin 2 → Fin 3,
        (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 = 2 := by
      rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _
        (fun p : Fin 3 × Fin 3 ↦
          ((if p.1 = 0 ∧ p.2 = 0 then (1 : ℝ) else 0) -
           (if shift p.1 = 0 ∧ shift p.2 = 0 then (1 : ℝ) else 0)) ^ 2)]
      · simp [Fintype.sum_prod_type, Fin.sum_univ_three, shift]; norm_num
      · intro ω; simp [f, X, Y, finTwoArrowEquiv]
    rw [hsum]
    norm_num
  have hRHS : ∑ i : Fin 2,
      ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P = 4 / 9 := by
    rw [Fin.sum_univ_two, hP_eval, hP_eval]
    have h0 : ∑ ω : Fin 2 → Fin 3,
        (hybridInterp f X Y (0 : Fin 2).succ ω -
          hybridInterp f X Y (0 : Fin 2).castSucc ω) ^ 2 = 2 := by
      rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _
        (fun p : Fin 3 × Fin 3 ↦
          ((if p.1 = 0 ∧ shift p.2 = 0 then (1 : ℝ) else 0) -
           (if shift p.1 = 0 ∧ shift p.2 = 0 then (1 : ℝ) else 0)) ^ 2)]
      · simp [Fintype.sum_prod_type, Fin.sum_univ_three, shift]; norm_num
      · intro ω; simp [hybridInterp_apply, hybridCoord_apply, f, X, Y, finTwoArrowEquiv]
    have h1 : ∑ ω : Fin 2 → Fin 3,
        (hybridInterp f X Y (1 : Fin 2).succ ω -
          hybridInterp f X Y (1 : Fin 2).castSucc ω) ^ 2 = 2 := by
      rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _
        (fun p : Fin 3 × Fin 3 ↦
          ((if p.1 = 0 ∧ p.2 = 0 then (1 : ℝ) else 0) -
           (if p.1 = 0 ∧ shift p.2 = 0 then (1 : ℝ) else 0)) ^ 2)]
      · simp [Fintype.sum_prod_type, Fin.sum_univ_three, shift]; norm_num
      · intro ω; simp [hybridInterp_apply, hybridCoord_apply, f, X, Y, finTwoArrowEquiv]
    rw [h0, h1]
    norm_num
  exact ⟨P, X, Y, f, rfl, inferInstance, hX, hY, fun i ω ↦ ⟨rfl, rfl⟩,
    hident, hind, hnot_exch, hf_meas, hf_bdd, hLHS, hRHS, hES⟩

end SupportCycleRemark

end Papers.arxiv_2605_05388
