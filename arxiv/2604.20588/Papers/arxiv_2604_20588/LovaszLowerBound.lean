module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji Ho Bae, "A resolution of Erdős Problem
   #190 via Erdős-Lovász, BCT, and Baker-Harman-Pintz", arXiv:2604.20588,
   https://arxiv.org/abs/2604.20588. Original paper copyright (c) 2026 Ji Ho Bae, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.CanonicalArithProg
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Pigeonhole Reduction, Symmetric Lovász Local Lemma, and Erdős–Lovász Lower Bound

This module formalizes the combinatorial and probabilistic prerequisites from Section 2.1 and
Section 2.2 of `arXiv:2604.20588`, all proved strictly under standard Lean axioms:

1. **Anti-van der Waerden and canonical Ramsey reductions**: `antiVanDerWaerden_ge_self`
   (`\aw([n], k) ≥ k` for `k ≤ n`) and `canonicalVanDerWaerden_ge_vanDerWaerden`
   (`H(k) ≥ W(k - 1, k)` for `k ≥ 2`).
2. **Symmetric Lovász Local Lemma**: `symmetric_lovasz_local_lemma` (via
   `ProbabilityTheory.symmetric_lovasz_local_lemma_exp_pos`) and its finite-index formulation
   `symmetric_lovasz_local_lemma_fin`.
3. **Erdős–Lovász lower bound on `W(r, k)`**: `erdos_lovasz_vanDerWaerden_lower_of_seven_le`
   (`W(r, k) - 1 ≥ r^(k - 1) / (16 * k)` uniformly for `r ≥ 2`, `k ≥ 7`) and
   `erdos_lovasz_vanDerWaerden_lower` (`k₁ = 10` as stated in the main theorem).

## Source correspondence

- `erdos_190_proof.tex` (`arXiv:2604.20588`):
  - `\label{subsec:ext}` (pigeonhole remark): `antiVanDerWaerden_ge_self`.
  - `\label{cor:jlmr-to-W}`: `canonicalVanDerWaerden_ge_vanDerWaerden`.
  - `\label{lem:LLL}`, `\label{eq:lll-cond}`: `symmetric_lovasz_local_lemma`,
    `symmetric_lovasz_local_lemma_fin`.
  - `\label{thm:EL}`, `\label{eq:EL}`, `\label{eq:EL-verify}`, `\label{rem:EL-constant}`,
    `\label{rem:EL-uniform}`: `erdos_lovasz_vanDerWaerden_lower_of_seven_le`,
    `erdos_lovasz_vanDerWaerden_lower`, `exists_erdos_lovasz_threshold`.
-/

public section

namespace Papers.arxiv_2604_20588

open Finset MeasureTheory ProbabilityTheory

/-! ### 1. Pigeonhole Reductions -/

/-- For every `n ≥ k`, `\aw([n], k) ≥ k`: any surjective coloring with fewer than `k` colors
cannot assign `k` distinct colors to a `k`-term progression. -/
theorem antiVanDerWaerden_ge_self {n k : ℕ} (hnk : k ≤ n) :
    k ≤ Nat.antiVanDerWaerden n k :=
  Nat.le_antiVanDerWaerden hnk

/-- **Pigeonhole reduction `H(k) ≥ W(k - 1, k)`**: for every `k ≥ 2`, a `(k - 1)`-coloring of
`[W(k - 1, k) - 1]` with no monochromatic `k`-AP also avoids rainbow `k`-APs, forcing
`H(k) ≥ W(k - 1, k)`. -/
theorem canonicalVanDerWaerden_ge_vanDerWaerden {k : ℕ} (hk : 2 ≤ k) :
    Nat.vanDerWaerden (k - 1) k ≤ Nat.canonicalVanDerWaerden k :=
  Nat.vanDerWaerden_pred_le_canonicalVanDerWaerden hk

/-! ### 2. Symmetric Lovász Local Lemma -/

/-- **Symmetric Lovász Local Lemma** (event dependency digraph form): if every event `A i` for
`i ∈ J` has `P.real (A i) ≤ p`, has out-degree at most `d` in `J`, and `e * p * (d + 1) ≤ 1`,
then `0 < P.real (⋂ i ∈ J, (A i)ᶜ)`. -/
theorem symmetric_lovasz_local_lemma {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {p : ℝ} {d : ℕ}
    (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (D.outNeighborFinsetIn J i).card ≤ d)
    (hcrit : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    0 < P.real (⋂ i ∈ J, (A i)ᶜ) :=
  symmetric_lovasz_local_lemma_exp_pos hD hp hdeg hcrit

/-- **Symmetric Lovász Local Lemma** (`Fin n`-indexed formulation): if events `A 0, ..., A (n - 1)`
in a probability space satisfy `P.real (A i) ≤ p` and each `A i` is mutually independent of all
other events outside a neighborhood `N i` of cardinality at most `d`, and `e * p * (d + 1) ≤ 1`,
then `0 < P.real (⋂ i : Fin n, (A i)ᶜ)`. -/
theorem symmetric_lovasz_local_lemma_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {A : Fin n → Set Ω} {p : ℝ} {d : ℕ}
    (hA : ∀ i, MeasurableSet (A i)) (hp : ∀ i, P.real (A i) ≤ p)
    (N : Fin n → Finset (Fin n)) (hN_card : ∀ i, (N i).card ≤ d)
    (hN_indep : ∀ i, Indep (MeasurableSpace.generateFrom {A i})
      (MeasurableSpace.generateFrom (A '' {j | j ≠ i ∧ j ∉ N i})) P)
    (hcrit : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    0 < P.real (⋂ i : Fin n, (A i)ᶜ) := by
  let D : Digraph (Fin n) := ⟨fun i j ↦ j ∈ N i⟩
  have hD : IsEventDependencyDigraph D A P := ⟨hA, hN_indep⟩
  have hdeg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (D.outNeighborFinsetIn Finset.univ i).card ≤ d :=
    fun i _ ↦ by
      have hsub : D.outNeighborFinsetIn Finset.univ i ⊆ N i := fun j hj ↦
        (Digraph.mem_outNeighborFinsetIn.mp hj).2.2
      exact (Finset.card_le_card hsub).trans (hN_card i)
  have hpos := symmetric_lovasz_local_lemma hD (fun i _ ↦ hp i) hdeg hcrit
  simpa [Set.iInter_coe_set] using hpos

/-! ### 3. Erdős–Lovász Lower Bound on `W(r, k)` -/

private lemma isProbabilityMeasure_uniform_fin {r : ℕ} (hr : 1 ≤ r) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin r))) := by
  have hr0 : 0 < r := hr
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hr0.ne') (ENNReal.natCast_ne_top r)

private lemma uniform_fin_real_singleton {r : ℕ} (i : Fin r) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin r)) {i}).toReal = 1 / (r : ℝ) := by
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private lemma ap_coords_inj {k N a d : ℕ} (hd : 0 < d) (hlast : a + (k - 1) * d < N) :
    Function.Injective (fun u : Fin k ↦
      (⟨a + u.1 * d,
        lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a) hlast⟩ :
        Fin N)) := by
  intro u v huv
  have heq : a + u.1 * d = a + v.1 * d := congrArg Fin.val huv
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq))

private lemma measureReal_monoAPEvent_eq {r k N : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (a d : ℕ) (hd : 0 < d) (hlast : a + (k - 1) * d < N) :
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin r))
    let P : Measure (Fin N → Fin r) := Measure.pi (fun _ : Fin N ↦ μ)
    let pts : Fin k → Fin N := fun u ↦
      ⟨a + u.1 * d,
        lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a) hlast⟩
    let E : Set (Fin N → Fin r) := {c | ∃ i : Fin r, ∀ u : Fin k, c (pts u) = i}
    P.real E = 1 / (r : ℝ) ^ (k - 1) := by
  intro μ P pts E
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_fin (by omega)
  have _ : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun (fun (v : Fin N) (c : Fin N → Fin r) ↦ c v) P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hpts_inj : Function.Injective pts := ap_coords_inj hd hlast
  let Ei : Fin r → Set (Fin N → Fin r) := fun i ↦ {c | ∀ u : Fin k, c (pts u) = i}
  have hE_eq : E = ⋃ i : Fin r, Ei i := by ext c; simp [E, Ei]
  have hdisj : Pairwise (fun i j ↦ Disjoint (Ei i) (Ei j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro c hci hcj
    let u0 : Fin k := ⟨0, by omega⟩
    exact hij ((hci u0).symm.trans (hcj u0))
  have hmeas : ∀ i : Fin r, MeasurableSet (Ei i) := fun i ↦ by
    change MeasurableSet {c : Fin N → Fin r | ∀ u : Fin k, c (pts u) = i}
    rw [show {c : Fin N → Fin r | ∀ u : Fin k, c (pts u) = i} =
        ⋂ u : Fin k, (fun c : Fin N → Fin r ↦ c (pts u)) ⁻¹' ({i} : Set (Fin r)) by
      ext c; simp]
    exact MeasurableSet.iInter fun u ↦ (measurableSet_singleton i).preimage (measurable_pi_apply _)
  have hEi_real : ∀ i : Fin r, P.real (Ei i) = (1 / (r : ℝ)) ^ k := by
    intro i
    let S : Finset (Fin N) := Finset.univ.image pts
    have hEi_inter : Ei i = ⋂ v ∈ S, (fun c : Fin N → Fin r ↦ c v) ⁻¹' ({i} : Set (Fin r)) := by
      ext c
      simp only [Ei, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        S, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hc v ⟨u, hu⟩ ↦ hu ▸ hc u, fun hc u ↦ hc (pts u) ⟨u, rfl⟩⟩
    have hP_Ei : P (Ei i) = ∏ v ∈ S, P ((fun c : Fin N → Fin r ↦ c v) ⁻¹' ({i} : Set (Fin r))) := by
      rw [hEi_inter]
      exact hind.measure_inter_preimage_eq_mul S (fun _ _ ↦ measurableSet_singleton i)
    have hmarg : ∀ v : Fin N,
        P ((fun c : Fin N → Fin r ↦ c v) ⁻¹' ({i} : Set (Fin r))) = μ {i} := by
      intro v
      rw [← Measure.map_apply (measurable_pi_apply v) (measurableSet_singleton i),
        (measurePreserving_eval (fun _ : Fin N ↦ μ) v).map_eq]
    have hS_card : S.card = k := by
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
    rw [measureReal_def, hP_Ei, ENNReal.toReal_prod]
    calc
      ∏ v ∈ S, (P ((fun c : Fin N → Fin r ↦ c v) ⁻¹' ({i} : Set (Fin r)))).toReal
        = ∏ _v ∈ S, (1 / (r : ℝ)) := by
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            rw [hmarg v, uniform_fin_real_singleton]
      _ = (1 / (r : ℝ)) ^ k := by rw [Finset.prod_const, hS_card]
  rw [hE_eq, measureReal_iUnion_fintype hdisj hmeas]
  simp_rw [hEi_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkm : k = 1 + (k - 1) := by omega
  conv_lhs => rw [hkm, pow_add, pow_one, one_div_pow]
  field_simp [hr_ne]

private lemma card_inter_ap_le_two_mul {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N)
    (J : Finset (Fin N × Fin N))
    (hJ : ∀ q ∈ J, 0 < q.2.1 ∧ q.1.1 + (k - 1) * q.2.1 < N)
    (S : Fin N × Fin N → Set (Fin N))
    (hS : ∀ q, S q = {v : Fin N | ∃ u : Fin k, v.1 = q.1.1 + u.1 * q.2.1})
    (D : Digraph (Fin N × Fin N))
    (hD : ∀ p q, D.Adj p q ↔ ¬ Disjoint (S p) (S q))
    (p : Fin N × Fin N) :
    (D.outNeighborFinsetIn J p).card ≤ 2 * k * N := by
  classical
  let Dset : Finset ℕ := Finset.Icc 1 ((N - 1) / (k - 1))
  let T : Finset (Fin k × Fin k × ℕ) :=
    (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)) ×ˢ Dset
  let f : Fin k × Fin k × ℕ → Fin N × Fin N := fun t ↦
    (⟨(p.1.1 + t.1.1 * p.2.1 - t.2.1.1 * t.2.2) % N, Nat.mod_lt _ hN⟩,
      ⟨t.2.2 % N, Nat.mod_lt _ hN⟩)
  have hsub : D.outNeighborFinsetIn J p ⊆ T.image f := by
    intro q hq
    rw [Digraph.mem_outNeighborFinsetIn, hD] at hq
    obtain ⟨hqJ, _, hnd⟩ := hq
    obtain ⟨hqd_pos, hqlast⟩ := hJ q hqJ
    have hkd_le : (k - 1) * q.2.1 ≤ N - 1 := by omega
    have hq_div : q.2.1 ≤ (N - 1) / (k - 1) := by
      exact (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mpr (by rw [Nat.mul_comm]; exact hkd_le)
    have hq_lt_N : q.2.1 < N := by
      have : q.2.1 ≤ (k - 1) * q.2.1 := Nat.le_mul_of_pos_left q.2.1 (by omega)
      omega
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨x, hxSp, hxSq⟩ := hnd
    rw [hS] at hxSp hxSq
    obtain ⟨u, hux⟩ := hxSp
    obtain ⟨u', hu'x⟩ := hxSq
    refine Finset.mem_image.mpr ⟨(u, u', q.2.1), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hqd_pos, hq_div⟩⟩⟩, ?_⟩
    have hq1_lt : q.1.1 < N := q.1.2
    have hcalc : p.1.1 + u.1 * p.2.1 - u'.1 * q.2.1 = q.1.1 := by
      have : q.1.1 + u'.1 * q.2.1 = p.1.1 + u.1 * p.2.1 := hu'x.symm.trans hux
      omega
    ext
    · change (p.1.1 + u.1 * p.2.1 - u'.1 * q.2.1) % N = q.1.1
      rw [hcalc, Nat.mod_eq_of_lt hq1_lt]
    · change q.2.1 % N = q.2.1
      rw [Nat.mod_eq_of_lt hq_lt_N]
  have hDset_card : Dset.card = (N - 1) / (k - 1) := by
    simp [Dset, Nat.card_Icc]
  have hk_bound : k * ((N - 1) / (k - 1)) ≤ 2 * N := by
    have hk2 : k ≤ 2 * (k - 1) := by omega
    have hdiv : (k - 1) * ((N - 1) / (k - 1)) ≤ N - 1 := Nat.mul_div_le (N - 1) (k - 1)
    calc
      k * ((N - 1) / (k - 1)) ≤ 2 * (k - 1) * ((N - 1) / (k - 1)) :=
        Nat.mul_le_mul_right _ hk2
      _ = 2 * ((k - 1) * ((N - 1) / (k - 1))) := by ring
      _ ≤ 2 * (N - 1) := Nat.mul_le_mul_left 2 hdiv
      _ ≤ 2 * N := by omega
  calc
    (D.outNeighborFinsetIn J p).card ≤ (T.image f).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ = k * (k * ((N - 1) / (k - 1))) := by
        simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin, hDset_card]
    _ ≤ k * (2 * N) := Nat.mul_le_mul_left k hk_bound
    _ = 2 * k * N := by ring

private lemma two_pow_pred_ge_eight_mul {k : ℕ} (hk : 7 ≤ k) : 8 * k ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ ((k + 1) - 1) = 2 * 2 ^ (k - 1) := by
      have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
      rw [hk1, pow_succ']
    omega

private lemma erdos_lovasz_avoidance {r k N : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hcrit : Real.exp 1 * (1 / (r : ℝ) ^ (k - 1)) * ((2 * k * N : ℕ) : ℝ) +
      Real.exp 1 * (1 / (r : ℝ) ^ (k - 1)) ≤ 1) :
    ¬ Nat.IsArithProgRamsey N (fun _ : Fin r ↦ k) := by
  classical
  let μ : Measure (Fin r) := Measure.uniformOfFinset (Finset.univ : Finset (Fin r))
  let P : Measure (Fin N → Fin r) := Measure.pi (fun _ : Fin N ↦ μ)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_fin (by omega)
  have _ : IsProbabilityMeasure P := inferInstance
  let Ξ : Fin N → (Fin N → Fin r) → Fin r := fun v c ↦ c v
  have hΞ_meas : ∀ v : Fin N, Measurable (Ξ v) := fun v ↦ measurable_pi_apply v
  have hΞ_indep : iIndepFun Ξ P := iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  let J : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p : Fin N × Fin N ↦ 0 < p.2.1 ∧ p.1.1 + (k - 1) * p.2.1 < N
  let S : Fin N × Fin N → Set (Fin N) :=
    fun p ↦ {v : Fin N | ∃ u : Fin k, v.1 = p.1.1 + u.1 * p.2.1}
  let A : Fin N × Fin N → Set (Fin N → Fin r) :=
    fun p ↦ {c : Fin N → Fin r |
      ∃ i : Fin r, ∀ u : Fin k, ∀ hu : p.1.1 + u.1 * p.2.1 < N,
        c ⟨p.1.1 + u.1 * p.2.1, hu⟩ = i}
  have hA_supp : ∀ p : Fin N × Fin N,
      MeasurableSet[TauCeti.Probability.blockSigma Ξ (S p)] (A p) := by
    intro p
    let m := TauCeti.Probability.blockSigma Ξ (S p)
    have hset : A p = ⋃ i : Fin r, ⋂ (u : Fin k), ⋂ (hu : p.1.1 + u.1 * p.2.1 < N),
        (Ξ ⟨p.1.1 + u.1 * p.2.1, hu⟩) ⁻¹' ({i} : Set (Fin r)) := by
      ext c; simp [A, Ξ]
    rw [hset]
    refine @MeasurableSet.iUnion _ _ m _ _ (fun i ↦ ?_)
    refine @MeasurableSet.iInter _ _ m _ _ (fun u ↦ ?_)
    refine @MeasurableSet.iInter _ _ m _ _ (fun hu ↦ ?_)
    have hv : (⟨p.1.1 + u.1 * p.2.1, hu⟩ : Fin N) ∈ S p := ⟨u, rfl⟩
    exact (measurableSet_singleton i).preimage
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Ξ) hv)
  let D : Digraph (Fin N × Fin N) := ⟨fun p q ↦ ¬ Disjoint (S p) (S q)⟩
  have hD : IsEventDependencyDigraph D A P :=
    isEventDependencyDigraph_of_blockSigma hΞ_meas hΞ_indep S hA_supp
      (fun _ _ _ hnd ↦ hnd)
  have hdeg : ∀ p ∈ J, (D.outNeighborFinsetIn J p).card ≤ 2 * k * N := fun p _ ↦
    card_inter_ap_le_two_mul hk hN J (fun q hq ↦ (Finset.mem_filter.mp hq).2)
      S (fun _ ↦ rfl) D (fun _ _ ↦ Iff.rfl) p
  have hp : ∀ p ∈ J, P.real (A p) ≤ 1 / (r : ℝ) ^ (k - 1) := by
    intro p hpJ
    have hp_spec := (Finset.mem_filter.mp hpJ).2
    have hpts_lt : ∀ u : Fin k, p.1.1 + u.1 * p.2.1 < N := fun u ↦
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right p.2.1 (by omega)) p.1.1)
        hp_spec.2
    have hA_eq : A p = {c : Fin N → Fin r |
        ∃ i : Fin r, ∀ u : Fin k, c ⟨p.1.1 + u.1 * p.2.1, hpts_lt u⟩ = i} := by
      ext c; simp only [A, Set.mem_ofPred_eq]
      exact ⟨fun ⟨i, hc⟩ ↦ ⟨i, fun u ↦ hc u (hpts_lt u)⟩,
        fun ⟨i, hc⟩ ↦ ⟨i, fun u _ ↦ hc u⟩⟩
    rw [hA_eq]
    exact (measureReal_monoAPEvent_eq hr hk p.1.1 p.2.1 hp_spec.1 hp_spec.2).le
  have hcrit' : Real.exp 1 * (1 / (r : ℝ) ^ (k - 1)) * (((2 * k * N : ℕ) : ℝ) + 1) ≤ 1 := by
    linarith
  have hpos : 0 < P.real (⋂ p ∈ J, (A p)ᶜ) :=
    symmetric_lovasz_local_lemma hD hp hdeg hcrit'
  have hne : (⋂ p ∈ J, (A p)ᶜ).Nonempty := by
    by_contra hempty
    exact lt_irrefl 0 ((Set.not_nonempty_iff_eq_empty.mp hempty ▸ hpos : 0 < P.real ∅).trans_eq
      measureReal_empty)
  obtain ⟨c, hc⟩ := hne
  rw [Nat.not_isArithProgRamsey_iff]
  refine ⟨c, ?_⟩
  rintro ⟨i, a, d, hd, hu⟩
  obtain ⟨h0, _⟩ := hu 0 (lt_of_lt_of_le zero_lt_two hk)
  obtain ⟨hlast, _⟩ := hu (k - 1) (by dsimp only; omega)
  have ha_lt : a < N := by simpa using h0
  have hd_lt : d < N := by
    have hmul : d ≤ (k - 1) * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  let p : Fin N × Fin N := (⟨a, ha_lt⟩, ⟨d, hd_lt⟩)
  have hpJ : p ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hd, hlast⟩
  have hc_not : c ∉ A p := Set.mem_iInter₂.mp hc p hpJ
  refine hc_not ⟨i, fun u _ ↦ ?_⟩
  exact (hu u.1 (lt_of_lt_of_le u.2 le_rfl)).2

/-- **Sharpened Erdős–Lovász lower bound (`k₁ = 7`, Remark `rem:EL-constant`)**: for every
`r ≥ 2` and every `k ≥ 7`, `W(r, k) - 1 ≥ r^(k - 1) / (16 * k)`. -/
theorem erdos_lovasz_vanDerWaerden_lower_of_seven_le {r k : ℕ} (hr : 2 ≤ r) (hk : 7 ≤ k) :
    (r : ℝ) ^ (k - 1) / (16 * (k : ℝ)) ≤ ((Nat.vanDerWaerden r k - 1 : ℕ) : ℝ) := by
  let N : ℕ := r ^ (k - 1) / (8 * k)
  have hpow_ge_two : 2 ^ (k - 1) ≤ r ^ (k - 1) := Nat.pow_le_pow_left hr (k - 1)
  have hpow_ge_8k : 8 * k ≤ r ^ (k - 1) := le_trans (two_pow_pred_ge_eight_mul hk) hpow_ge_two
  have hpow_ge_64 : 64 ≤ r ^ (k - 1) :=
    le_trans (by norm_num : 64 ≤ 2 ^ 6)
      ((Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ k - 1)).trans hpow_ge_two)
  have hN_pos : 1 ≤ N := Nat.div_pos hpow_ge_8k (Nat.mul_pos (by norm_num) (by omega))
  have h2kN_le : (2 * k * N : ℝ) ≤ (r : ℝ) ^ (k - 1) / 4 := by
    have hnat : 4 * (2 * k * N) ≤ r ^ (k - 1) := by
      have hdiv := Nat.mul_div_le (r ^ (k - 1)) (8 * k)
      calc
        4 * (2 * k * N) = 8 * k * (r ^ (k - 1) / (8 * k)) := by ring
        _ ≤ r ^ (k - 1) := hdiv
    have hreal : (4 * (2 * k * N) : ℝ) ≤ (r : ℝ) ^ (k - 1) := by exact_mod_cast hnat
    linarith
  have hone_le : (1 : ℝ) ≤ (r : ℝ) ^ (k - 1) / 64 := by
    have hreal : (64 : ℝ) ≤ (r : ℝ) ^ (k - 1) := by exact_mod_cast hpow_ge_64
    linarith
  have hrpow_pos : (0 : ℝ) < (r : ℝ) ^ (k - 1) := by positivity
  have hcrit : Real.exp 1 * (1 / (r : ℝ) ^ (k - 1)) * ((2 * k * N : ℕ) : ℝ) +
      Real.exp 1 * (1 / (r : ℝ) ^ (k - 1)) ≤ 1 := by
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsum : ((2 * k * N : ℕ) : ℝ) + 1 ≤ (17 / 64 : ℝ) * (r : ℝ) ^ (k - 1) := by
      push_cast
      linarith
    calc
      Real.exp 1 * (1 / (r : ℝ) ^ (k - 1)) * ((2 * k * N : ℕ) : ℝ) +
          Real.exp 1 * (1 / (r : ℝ) ^ (k - 1))
        = Real.exp 1 * ((((2 * k * N : ℕ) : ℝ) + 1) / (r : ℝ) ^ (k - 1)) := by ring
      _ ≤ Real.exp 1 * ((17 / 64 : ℝ) * (r : ℝ) ^ (k - 1) / (r : ℝ) ^ (k - 1)) := by
          gcongr
      _ = Real.exp 1 * (17 / 64 : ℝ) := by
          have : (r : ℝ) ^ (k - 1) ≠ 0 := hrpow_pos.ne'
          field_simp
      _ ≤ 2.7182818286 * (17 / 64 : ℝ) := by linarith
      _ ≤ 1 := by norm_num
  have hnot : ¬ Nat.IsArithProgRamsey N (fun _ : Fin r ↦ k) :=
    erdos_lovasz_avoidance hr (by omega) hN_pos hcrit
  have hlt : N < Nat.vanDerWaerden r k := Nat.lt_vanDerWaerden_iff.mpr hnot
  have hN_le_W : N ≤ Nat.vanDerWaerden r k - 1 := Nat.le_sub_one_of_lt hlt
  have hpow_le_16kN : r ^ (k - 1) ≤ 16 * k * N := by
    have h8k_pos : 0 < 8 * k := Nat.mul_pos (by norm_num) (by omega)
    have hlt_succ : r ^ (k - 1) < (N + 1) * (8 * k) := by
      have hmod := Nat.mod_lt (r ^ (k - 1)) h8k_pos
      have hdiv := Nat.div_add_mod (r ^ (k - 1)) (8 * k)
      dsimp only [N]
      have hmul : (r ^ (k - 1) / (8 * k) + 1) * (8 * k) =
          8 * k * (r ^ (k - 1) / (8 * k)) + 8 * k := by ring
      omega
    have hN2 : N + 1 ≤ 2 * N := by omega
    nlinarith
  have hreal_bound : (r : ℝ) ^ (k - 1) / (16 * (k : ℝ)) ≤ (N : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : ((r ^ (k - 1) : ℕ) : ℝ) ≤ ((16 * k * N : ℕ) : ℝ) := by exact_mod_cast hpow_le_16kN
    simpa [Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using this
  exact hreal_bound.trans (by exact_mod_cast hN_le_W)

/-- **Erdős–Lovász lower bound on `W(r, k)`** (`k₁ = 10` as stated in `thm:EL`): for every `r ≥ 2`
and every `k ≥ 10`, `W(r, k) - 1 ≥ r^(k - 1) / (16 * k)`, uniformly in `r`. -/
theorem erdos_lovasz_vanDerWaerden_lower {r k : ℕ} (hr : 2 ≤ r) (hk : 10 ≤ k) :
    (r : ℝ) ^ (k - 1) / (16 * (k : ℝ)) ≤ ((Nat.vanDerWaerden r k - 1 : ℕ) : ℝ) :=
  erdos_lovasz_vanDerWaerden_lower_of_seven_le hr (by omega)

/-- Existential threshold form of `thm:EL`: there exists an absolute constant `k₁ ≥ 2` (namely
`k₁ = 10`) such that `W(r, k) - 1 ≥ r^(k - 1) / (16 * k)` for all `r ≥ 2` and `k ≥ k₁`. -/
theorem exists_erdos_lovasz_threshold :
    ∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∀ r k : ℕ, 2 ≤ r → k₁ ≤ k →
      (r : ℝ) ^ (k - 1) / (16 * (k : ℝ)) ≤ ((Nat.vanDerWaerden r k - 1 : ℕ) : ℝ) :=
  ⟨10, by omega, fun _ _ hr hk ↦ erdos_lovasz_vanDerWaerden_lower hr hk⟩

end Papers.arxiv_2604_20588
