module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento Rosales, Egor Maximenko,
   Dionisio Manuel Tun Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo
   Leon Morales, "Geometric Classification of Biased Quantum Capacity via Harmonic Translation",
   arXiv:2603.22336 (v1), https://arxiv.org/abs/2603.22336. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.MDSDefect
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2603_22336.CayleyCapacity
public import Papers.arxiv_2603_22336.Defs
public import Papers.arxiv_2603_22336.NonlinearSeparation
public import Papers.arxiv_2603_22336.SpectralCodes

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Papers.arxiv_2603_22336.CatQubitOrbits
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Cat-Qubit Noise Model and Logical Capacity under Phase-Biased Hardware

Formalization of Section 8 of `arXiv:2603.22336v1` under standard Lean axioms:
1. **Uniform phase noise**: Cayley difference set `Ω - Ω = E_{2t}`, adjacency `0 < d_H(x, y) ≤ 2t`,
   independent-set distance characterization `d_H ≥ 2t + 1`, and `K_max(E_t) = α(G) = A_2(n, 2t+1)`
   (`catQubit_uniform_cayley`, `catQubit_harmonic_capacity`).
2. **Nonlinear separation, threshold polynomial, and exact binary capacities**:
   `catQubit_nonlinear_separation`, `catQubitThresholdProb`, `catQubit_threshold_prob`, and sharp
   identities `A_2(8, 3) = 20` (`maxHammingCodeCard_two_eight_three`) and `A_2(16, 6) = 256`
   (`maxHammingCodeCard_two_sixteen_six`).
3. **Correlated nearest-neighbor phase noise**: `corrPhaseErrors`, exact `n = 8` difference-set
   size `96`, weight counts `(8, 28, 40, 20)`, `D_corr ⊂ E_4 \ {0}` (`96 < 162`), `96`-regularity on
   `256` vertices, and `α(G_corr) = 9` (`corrIndepWitness`, `cayleyNoiseGraph_corr_eight_indepNum`,
   `catQubit_correlated_eight`).
4. **Regime transition and logical-capacity synthesis**: `corrCollapseSubspace = span {e_0,e_1,e_2}`
   giving algebraic bound `≤ 32` vs exact `9 < 16 < 20` (`catQubit_regime_transition`) and the main
   synthesis theorem (`catQubit_logical_capacity`).

## Main declarations
* `catQubit_uniform_adj`, `catQubit_uniform_isIndepSet`, `catQubit_uniform_indepNum`,
  `catQubit_uniform_cayley`, `catQubit_harmonic_capacity`
* `catQubit_nonlinear_separation`, `catQubitThresholdProb`, `catQubitThresholdProb_def`,
  `catQubit_threshold_prob`
* `maxHammingCodeCard_two_eight_three`, `maxUniformPhaseCapacity_zmod2_eight_one`,
  `maxHammingCodeCard_two_sixteen_six`
* `corrPhaseErrors`, `corrPhaseErrors_def`, `cayleyNoiseGraph_isRegularOfDegree`,
  `catQubit_correlated_noise`, `fin256EquivWord`, `corrIndepWitness`,
  `cayleyNoiseGraph_corr_eight_indepNum`, `catQubit_correlated_eight`
* `corrCollapseSubspace`, `catQubit_regime_transition`, `catQubit_logical_capacity`

## Source correspondence
* `main_quantum.tex` (`arXiv:2603.22336v1`, Section 8):
  * Lemma 8.1: `catQubit_uniform_cayley`
  * Remark 8.2: `catQubit_harmonic_capacity`
  * Lemma 8.3: `catQubit_nonlinear_separation`
  * Remark 8.4: `catQubitThresholdProb`, `catQubit_threshold_prob`
  * Lemma 8.5: `corrPhaseErrors`, `catQubit_correlated_noise`,
    `corrIndepWitness`, `cayleyNoiseGraph_corr_eight_indepNum`, `catQubit_correlated_eight`
  * Remark 8.6: `corrCollapseSubspace`, `catQubit_regime_transition`
  * Theorem 8.7: `catQubit_logical_capacity`

## Formalization notes
* In Remark 8.6 (`arXiv:2603.22336v1`), prose states `E_2 \ {0}` contains no
  subspace of positive dimension, whereas `span {e_0}` (`dim = 1`) and `span {e_0, e_1}` (`dim = 2`)
  lie in `E_2`; rather, `E_2 \ {0}` contains no `3`-dimensional subspace while `D_corr` contains
  `span {e_0, e_1, e_2}` (`e_0 + e_1 + e_2` has weight `3`).
* In Theorem 8.7 (`arXiv:2603.22336v1`), the table lists `(16, 2)` with
  `d = 6`, `B_2(16, 6) = 128`, `A_2(16, 6) = 256` (matching Section 4.3 where Nordstrom–Robinson
  achieves `t = 2` correction with margin `d = 6 > 5`, whereas at `d = 5` one has
  `B_2(16, 5) = A_2(16, 5) = 256`).
-/

public section

namespace Papers.arxiv_2603_22336

open scoped BigOperators Pointwise

/-- Local `LocallyFinite` instance for `cayleyNoiseGraph Ω` over a finite field `F`. -/
noncomputable local instance instLocallyFiniteCayleyNoiseGraph {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (Ω : Finset (Fin n → F)) : (cayleyNoiseGraph Ω).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

/-! ### 1. Uniform Cat-Qubit Phase Noise (Lemma 8.1, Remark 8.2) -/

/-- Adjacency in `cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)` (Lemma 8.1(ii)).
-/
theorem catQubit_uniform_adj (n t : ℕ) (x y : Fin n → ZMod 2) :
    (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)).Adj x y ↔
      0 < hammingDist x y ∧ hammingDist x y ≤ 2 * t := by
  have hd : hammingDist x y = hammingNorm (x - y) := by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add]
  rw [cayleyNoiseGraph_adj, noiseDiffSet_def, hammingBall_zero_sub_hammingBall_zero,
    Set.mem_sdiff, Finset.mem_coe, TauCeti.mem_hammingBall, hammingDist_zero_left,
    Set.mem_singleton_iff, sub_eq_zero, ← hd]
  exact ⟨fun ⟨hne, hle, _⟩ ↦ ⟨hammingDist_pos.mpr hne, hle⟩,
    fun ⟨hpos, hle⟩ ↦ ⟨hammingDist_pos.mp hpos, hle, hammingDist_pos.mp hpos⟩⟩

/-- Independent-set characterization under uniform binary phase noise (Lemma 8.1(iii)). -/
theorem catQubit_uniform_isIndepSet (n t : ℕ) (S : Finset (Fin n → ZMod 2)) :
    (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)).IsIndepSet
        (S : Set (Fin n → ZMod 2)) ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * t + 1 ≤ hammingDist x y := by
  rw [← corrects_phaseErrorFamily_iff_isIndepSet, corrects_uniform_iff_pairwise_dist]

/-- Exact independence number `α(G) = A_2(n, 2t + 1)` (Lemma 8.1(iv)). -/
theorem catQubit_uniform_indepNum (n t : ℕ) :
    (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)).indepNum =
      TauCeti.maxHammingCodeCard 2 n (2 * t + 1) := by
  rw [← cor_exact_capacity_identity, ← maxUniformPhaseCapacity_def,
    maxUniformPhaseCapacity_eq_maxHammingCodeCard, ZMod.card 2]

/-- **Cayley-graph structure under uniform cat-qubit phase noise** (Lemma 8.1). -/
theorem catQubit_uniform_cayley (n t : ℕ) :
    ((TauCeti.hammingBall (0 : Fin n → ZMod 2) t : Set (Fin n → ZMod 2)) -
        (TauCeti.hammingBall (0 : Fin n → ZMod 2) t : Set (Fin n → ZMod 2))) =
      (TauCeti.hammingBall (0 : Fin n → ZMod 2) (2 * t) : Set (Fin n → ZMod 2)) ∧
    (∀ x y : Fin n → ZMod 2,
      (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)).Adj x y ↔
        0 < hammingDist x y ∧ hammingDist x y ≤ 2 * t) ∧
    (∀ S : Finset (Fin n → ZMod 2),
      (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)).IsIndepSet
          (S : Set (Fin n → ZMod 2)) ↔
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * t + 1 ≤ hammingDist x y) ∧
    (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)).indepNum =
      TauCeti.maxHammingCodeCard 2 n (2 * t + 1) :=
  ⟨hammingBall_zero_sub_hammingBall_zero (ZMod 2) n t, catQubit_uniform_adj n t,
    catQubit_uniform_isIndepSet n t, catQubit_uniform_indepNum n t⟩

/-- **Connection with the harmonic framework** (Remark 8.2). -/
theorem catQubit_harmonic_capacity (n t : ℕ) :
    maxUniformPhaseCapacity (ZMod 2) n t =
      (cayleyNoiseGraph (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)).indepNum := by
  rw [maxUniformPhaseCapacity_def, cor_exact_capacity_identity]

/-! ### 2. Nonlinear Separation and Thresholds (Lemma 8.3, Remark 8.4) -/

/-- **Separation between affine and nonlinear spectral supports** (Lemma 8.3). -/
theorem catQubit_nonlinear_separation (n t : ℕ) :
    (∀ (S : Finset (Fin n → ZMod 2)) (d : ℕ),
      2 * t + 1 ≤ d → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y) →
        Corrects (fourierSupportCode S)
          (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → ZMod 2) t))) ∧
    (TauCeti.maxLinearCodeCard (ZMod 2) n (2 * t + 1) <
        TauCeti.maxHammingCodeCard 2 n (2 * t + 1) →
      ∃ S : Finset (Fin n → ZMod 2),
        S.Nonempty ∧
        Corrects (fourierSupportCode S)
          (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)) ∧
        ∀ S_aff : Finset (Fin n → ZMod 2),
          IsAffineSupport S_aff →
          Corrects (fourierSupportCode S_aff)
            (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)) →
          Module.finrank ℂ (fourierSupportCode S_aff) <
            Module.finrank ℂ (fourierSupportCode S)) := by
  refine ⟨fun S d hd hS ↦ (corrects_uniform_iff_pairwise_dist S).mpr
    fun x hx y hy hne ↦ hd.trans (hS x hx y hy hne), fun hsep ↦ ?_⟩
  have hsep' : TauCeti.maxLinearCodeCard (ZMod 2) n (2 * t + 1) <
      TauCeti.maxHammingCodeCard (Fintype.card (ZMod 2)) n (2 * t + 1) := by rwa [ZMod.card 2]
  obtain ⟨S, hne, hcorr, hgt⟩ := strict_dimensional_separation hsep'
  refine ⟨S, hne, hcorr, fun S_aff hAff hAff_corr ↦ ?_⟩
  rw [fourierSupportCode_finrank, fourierSupportCode_finrank]
  exact hgt S_aff hAff hAff_corr

/-- Independent binary phase-flip threshold probability polynomial `P_corr(n, t, p)`
(Remark 8.4 and Theorem 8.7(iii)). -/
def catQubitThresholdProb (n t : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

theorem catQubitThresholdProb_def (n t : ℕ) (p : ℝ) :
    catQubitThresholdProb n t p =
      ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
  unfold catQubitThresholdProb; rfl

private lemma card_filter_hammingNorm_zmod_two (n j : ℕ) :
    (Finset.univ.filter fun e : Fin n → ZMod 2 ↦ hammingNorm e = j).card = n.choose j := by
  by_cases hjn : j ≤ n
  · have hpow : ((Finset.univ : Finset (Fin n)).powersetCard j).card = n.choose j := by simp
    rw [← hpow]; symm
    refine Finset.card_bij (fun (A : Finset (Fin n)) _ i ↦ if i ∈ A then (1 : ZMod 2) else 0)
      (fun A hA ↦ ?_) (fun A₁ _ A₂ _ heq ↦ ?_) (fun e he ↦ ?_)
    · rw [Finset.mem_powersetCard] at hA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsupp : (Finset.univ.filter fun i : Fin n ↦ (if i ∈ A then (1 : ZMod 2) else 0) ≠ 0) =
          A := by ext i; simp
      exact (congrArg Finset.card hsupp).trans hA.2
    · ext i; have hi := congrFun heq i
      by_cases h1 : i ∈ A₁ <;> by_cases h2 : i ∈ A₂ <;> simp [h1, h2] at hi ⊢
    · refine ⟨Finset.univ.filter fun i : Fin n ↦ e i ≠ 0,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp he).2⟩, ?_⟩
      ext i; have h01 : e i = 0 ∨ e i = 1 := by generalize e i = a; revert a; decide
      rcases h01 with hi | hi <;> simp [hi]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _; have hle : hammingNorm e ≤ n := by simpa using hammingNorm_le_card_fintype (x := e)
    omega

/-- **Threshold preservation** (Remark 8.4 and Theorem 8.7(iii)). -/
theorem catQubit_threshold_prob (n t : ℕ) (p : ℝ) :
    ((∑ e ∈ TauCeti.hammingBall (0 : Fin n → ZMod 2) t,
        p ^ hammingNorm e * (1 - p) ^ (n - hammingNorm e)) = catQubitThresholdProb n t p) ∧
    (0 ≤ p → p ≤ 1 → 0 ≤ catQubitThresholdProb n t p ∧ catQubitThresholdProb n t p ≤ 1) ∧
    (∀ S : Finset (Fin n → ZMod 2),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * t + 1 ≤ hammingDist x y) →
        Corrects (fourierSupportCode S)
          (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → ZMod 2) t))) := by
  have hsum : ∀ m r : ℕ, (∑ e ∈ TauCeti.hammingBall (0 : Fin m → ZMod 2) r,
      p ^ hammingNorm e * (1 - p) ^ (m - hammingNorm e)) = catQubitThresholdProb m r p :=
    fun m r ↦ by
      rw [catQubitThresholdProb_def,
        ← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin m → ZMod 2 ↦ hammingNorm e)
          (fun e he ↦ by
            rw [TauCeti.mem_hammingBall, hammingDist_zero_left] at he
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le he))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < r + 1 := Finset.mem_range.mp hj
      have hfib : ((TauCeti.hammingBall (0 : Fin m → ZMod 2) r).filter
          fun e ↦ hammingNorm e = j) =
          Finset.univ.filter fun e : Fin m → ZMod 2 ↦ hammingNorm e = j := by
        ext e
        simp only [Finset.mem_filter, TauCeti.mem_hammingBall, hammingDist_zero_left,
          Finset.mem_univ, true_and]
        omega
      rw [hfib, Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]]
      rw [Finset.sum_const, card_filter_hammingNorm_zmod_two, nsmul_eq_mul, mul_assoc]
  refine ⟨hsum n t, fun hp0 hp1 ↦ ?_, fun S hS ↦ (corrects_uniform_iff_pairwise_dist S).mpr hS⟩
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  refine ⟨by rw [catQubitThresholdProb_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  rw [← hsum n t]
  calc (∑ e ∈ TauCeti.hammingBall (0 : Fin n → ZMod 2) t,
          p ^ hammingNorm e * (1 - p) ^ (n - hammingNorm e))
      ≤ ∑ e ∈ TauCeti.hammingBall (0 : Fin n → ZMod 2) n,
          p ^ hammingNorm e * (1 - p) ^ (n - hammingNorm e) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun e _ ↦ TauCeti.mem_hammingBall.mpr
          (by rw [hammingDist_zero_left]; simpa using hammingNorm_le_card_fintype (x := e)))
          (fun _ _ _ ↦ by positivity)
    _ = (p + (1 - p)) ^ n := by
        rw [hsum n n, catQubitThresholdProb_def, add_pow]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 1 := by ring

/-! ### 3. Correlated Nearest-Neighbor Phase Noise (Lemma 8.5) -/

/-- Nearest-neighbor correlated phase-error family
`Ω_corr = {0} ∪ {e_i} ∪ {e_i + e_{(i + 1) mod n}}` on a periodic `n`-qubit ring (Lemma 8.5). -/
def corrPhaseErrors (n : ℕ) : Finset (Fin n → ZMod 2) :=
  {0} ∪ Finset.univ.image (fun i : Fin n ↦ Pi.single i (1 : ZMod 2)) ∪
    Finset.univ.image (fun i : Fin n ↦
      Pi.single i (1 : ZMod 2) +
        Pi.single (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin n) (1 : ZMod 2))

theorem corrPhaseErrors_def (n : ℕ) :
    corrPhaseErrors n =
      {0} ∪ Finset.univ.image (fun i : Fin n ↦ Pi.single i (1 : ZMod 2)) ∪
        Finset.univ.image (fun i : Fin n ↦
          Pi.single i (1 : ZMod 2) +
            Pi.single (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin n)
              (1 : ZMod 2)) := by
  unfold corrPhaseErrors; rfl

theorem corrPhaseErrors_subset_hammingBall (n : ℕ) :
    corrPhaseErrors n ⊆ TauCeti.hammingBall (0 : Fin n → ZMod 2) 2 := by
  intro ω hω; rw [TauCeti.mem_hammingBall, hammingDist_zero_left]
  rw [corrPhaseErrors_def, Finset.mem_union, Finset.mem_union] at hω
  rcases hω with (h0 | h1) | h2
  · rw [Finset.mem_singleton.mp h0, hammingNorm_zero]; omega
  · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    refine (Finset.card_le_card (t := {i}) fun j hj ↦ ?_).trans (by simp)
    rw [Finset.mem_singleton]; by_contra hji
    exact (Finset.mem_filter.mp hj).2 (Pi.single_eq_of_ne hji 1)
  · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
    let i' : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
    refine (Finset.card_le_card (t := {i, i'}) fun j hj ↦ ?_).trans (Finset.card_insert_le i {i'})
    rw [Finset.mem_insert, Finset.mem_singleton]; by_contra hne; push Not at hne
    exact (Finset.mem_filter.mp hj).2
      (by rw [Pi.add_apply, Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2, add_zero])

/-- Every additive Cayley noise graph `cayleyNoiseGraph Ω` is `|D_Ω|`-regular. -/
theorem cayleyNoiseGraph_isRegularOfDegree {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (Ω : Finset (Fin n → F)) :
    (cayleyNoiseGraph Ω).IsRegularOfDegree (noiseDiffSet Ω).ncard := by
  classical
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Set.ncard_coe_finset ((cayleyNoiseGraph Ω).neighborFinset x),
    SimpleGraph.coe_neighborFinset]
  refine Set.ncard_congr (fun y _ ↦ x - y) (fun y hy ↦ ((cayleyNoiseGraph_adj Ω x y).mp hy).2)
    (fun _ _ _ _ heq ↦ sub_right_inj.mp heq) (fun d hd ↦ ⟨x - d, ?_, sub_sub_cancel x d⟩)
  rw [SimpleGraph.mem_neighborSet, cayleyNoiseGraph_adj, sub_sub_cancel]
  exact ⟨fun h ↦ (mem_noiseDiffSet_iff.mp hd).1 (sub_eq_self.mp h.symm), hd⟩

/-- General `n`-qubit correlated phase-noise structure (Lemma 8.5(i)–(iii)). -/
theorem catQubit_correlated_noise (n : ℕ) :
    noiseDiffSet (corrPhaseErrors n) ⊆
      noiseDiffSet (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2) ∧
    noiseDiffSet (corrPhaseErrors n) ⊆
      (TauCeti.hammingBall (0 : Fin n → ZMod 2) 4 : Set (Fin n → ZMod 2)) \ {0} ∧
    (cayleyNoiseGraph (corrPhaseErrors n)).IsRegularOfDegree
      (noiseDiffSet (corrPhaseErrors n)).ncard ∧
    maxPhaseCapacity (ZMod 2) n (corrPhaseErrors n) =
      (cayleyNoiseGraph (corrPhaseErrors n)).indepNum := by
  have hsub : noiseDiffSet (corrPhaseErrors n) ⊆
      noiseDiffSet (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2) :=
    fun _ hd ↦ by
      rcases mem_noiseDiffSet_iff.mp hd with ⟨hd0, a, ha, b, hb, rfl⟩
      exact mem_noiseDiffSet_iff.mpr ⟨hd0, a, corrPhaseErrors_subset_hammingBall n ha,
        b, corrPhaseErrors_subset_hammingBall n hb, rfl⟩
  have he4 : noiseDiffSet (TauCeti.hammingBall (0 : Fin n → ZMod 2) 2) =
      (TauCeti.hammingBall (0 : Fin n → ZMod 2) 4 : Set (Fin n → ZMod 2)) \ {0} := by
    rw [noiseDiffSet_def, hammingBall_zero_sub_hammingBall_zero]
  exact ⟨hsub, he4 ▸ hsub, cayleyNoiseGraph_isRegularOfDegree _,
    cor_exact_capacity_identity (ZMod 2) n (corrPhaseErrors n)⟩

/-! ### 4. Bitmask Branch-and-Bound for `α(G_corr) = 9` at `n = 8` -/

private def bitAt (m b : ℕ) : Bool := ((m / (2 ^ b)) &&& 1) == 1

private lemma bitAt_eq_testBit (m b : ℕ) : bitAt m b = m.testBit b := by
  unfold bitAt Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ b) with h | h <;> simp [h]

private def allPow : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, f => f base
  | d + 1, base, f => allPow d base f && allPow d (base + 2 ^ d) f

private lemma allPow_iff (d : ℕ) :
    ∀ (base : ℕ) {f : ℕ → Bool}, allPow d base f = true ↔ ∀ i < 2 ^ d, f (base + i) = true := by
  induction d with
  | zero =>
    intro base f; simp only [allPow, pow_zero]
    exact ⟨fun h i hi ↦ by obtain rfl : i = 0 := (by omega); rwa [Nat.add_zero],
      fun h ↦ by simpa using h 0 zero_lt_one⟩
  | succ d ih =>
    intro base f; simp only [allPow, Bool.and_eq_true, ih, pow_succ']
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ h i (by omega), fun i hi ↦ ?_⟩⟩
    · by_cases hlt : i < 2 ^ d
      · exact h1 i hlt
      · have h2' := h2 (i - 2 ^ d) (by omega)
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)] at h2'
    · simpa [Nat.add_assoc] using h (2 ^ d + i) (by omega)

private lemma allPow8_iff {f : ℕ → Bool} : allPow 8 0 f = true ↔ ∀ i < 256, f i = true := by
  simpa using allPow_iff 8 0 (f := f)

private def countPow : ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, base, p => cond (p base) 1 0
  | d + 1, base, p => countPow d base p + countPow d (base + 2 ^ d) p

private lemma card_filter_Ico_eq_countPow (d : ℕ) :
    ∀ (base : ℕ) (p : ℕ → Bool),
      ((Finset.Ico base (base + 2 ^ d)).filter fun k ↦ p k = true).card = countPow d base p := by
  induction d with
  | zero =>
    intro base p; rw [show Finset.Ico base (base + 2 ^ 0) = {base} by simp, Finset.filter_singleton]
    cases hp : p base <;> simp [countPow, hp]
  | succ d ih =>
    intro base p
    have hsplit : Finset.Ico base (base + 2 ^ (d + 1)) =
        Finset.Ico base (base + 2 ^ d) ∪ Finset.Ico (base + 2 ^ d) (base + 2 ^ d + 2 ^ d) := by
      rw [show base + 2 ^ (d + 1) = base + 2 ^ d + 2 ^ d by rw [pow_succ']; ring]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih, ih, countPow]

/-- Binary decoding of `m : Fin 256` into `Fin 8 → ZMod 2`. -/
def fin256ToWord (m : Fin 256) : Fin 8 → ZMod 2 := fun i ↦ cond (bitAt m.1 i.1) 1 0

/-- Binary encoding of `x : Fin 8 → ZMod 2` into `Fin 256`. -/
def wordToFin256 (x : Fin 8 → ZMod 2) : Fin 256 :=
  ⟨(if x 0 = 1 then 1 else 0) + (if x 1 = 1 then 2 else 0) +
    (if x 2 = 1 then 4 else 0) + (if x 3 = 1 then 8 else 0) +
    (if x 4 = 1 then 16 else 0) + (if x 5 = 1 then 32 else 0) +
    (if x 6 = 1 then 64 else 0) + (if x 7 = 1 then 128 else 0), by split_ifs <;> omega⟩

private lemma wordToFin256_fin256ToWord (m : Fin 256) : wordToFin256 (fin256ToWord m) = m := by
  have hall : allPow 8 0 (fun k ↦
      (if h : k < 256 then (wordToFin256 (fin256ToWord ⟨k, h⟩)).1 else 0) == k) = true := by decide
  have hm := beq_iff_eq.mp ((allPow8_iff.mp hall) m.1 m.2)
  simp only [m.2, ↓reduceDIte] at hm; exact Fin.ext hm

private lemma fin256ToWord_wordToFin256 (x : Fin 8 → ZMod 2) :
    fin256ToWord (wordToFin256 x) = x := by
  obtain ⟨m, rfl⟩ := ((Fintype.bijective_iff_injective_and_card fin256ToWord).mpr
    ⟨Function.LeftInverse.injective wordToFin256_fin256ToWord, by simp [ZMod.card]⟩).2 x
  rw [wordToFin256_fin256ToWord]

/-- Computable canonical equivalence `Fin 256 ≃ (Fin 8 → ZMod 2)`. -/
def fin256EquivWord : Fin 256 ≃ (Fin 8 → ZMod 2) :=
  ⟨fin256ToWord, wordToFin256, wordToFin256_fin256ToWord, fin256ToWord_wordToFin256⟩

@[simp] theorem fin256EquivWord_apply (m : Fin 256) : fin256EquivWord m = fin256ToWord m := by
  unfold fin256EquivWord; rfl

@[simp] theorem fin256EquivWord_symm_apply (x : Fin 8 → ZMod 2) :
    fin256EquivWord.symm x = wordToFin256 x := by
  unfold fin256EquivWord; rfl

private def xorFin256 (a b : Fin 256) : Fin 256 :=
  ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 8) a.2 b.2⟩

@[simp]
private lemma xorFin256_val (a b : Fin 256) : (xorFin256 a b).1 = a.1 ^^^ b.1 := rfl

private lemma nat_eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun n : ℕ ↦ n.testBit i) h
  rw [Nat.testBit_xor, Nat.zero_testBit] at hi
  cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp [h1, h2] at hi ⊢

private lemma fin256ToWord_xor (a b : Fin 256) :
    fin256ToWord (xorFin256 a b) = fin256ToWord a - fin256ToWord b := by
  ext i
  simp only [fin256ToWord, xorFin256_val, Pi.sub_apply, bitAt_eq_testBit, Nat.testBit_xor]
  cases a.1.testBit i.1 <;> cases b.1.testBit i.1 <;> decide

private def popcount8 (m : ℕ) : ℕ :=
  cond (bitAt m 0) 1 0 + cond (bitAt m 1) 1 0 + cond (bitAt m 2) 1 0 + cond (bitAt m 3) 1 0 +
  cond (bitAt m 4) 1 0 + cond (bitAt m 5) 1 0 + cond (bitAt m 6) 1 0 + cond (bitAt m 7) 1 0

private lemma hammingNorm_fin256ToWord (m : Fin 256) :
    hammingNorm (fin256ToWord m) = popcount8 m.1 := by
  have hall : allPow 8 0 (fun k ↦
      (if h : k < 256 then hammingNorm (fin256ToWord ⟨k, h⟩) else 0) == popcount8 k) = true := by
    decide
  have hm := beq_iff_eq.mp ((allPow8_iff.mp hall) m.1 m.2)
  simpa [m.2] using hm

private lemma ncard_set_fin256EquivWord (P : (Fin 8 → ZMod 2) → Prop) (p : ℕ → Bool)
    (hp : ∀ m : Fin 256, P (fin256EquivWord m) ↔ p m.1 = true) :
    {x : Fin 8 → ZMod 2 | P x}.ncard = countPow 8 0 p := by
  rw [← card_filter_Ico_eq_countPow 8 0 p, show Finset.Ico 0 (0 + 2 ^ 8) = Finset.range 256 by simp,
    ← Set.ncard_coe_finset]; symm
  refine Set.ncard_congr (fun k hk ↦ fin256EquivWord ⟨k, Finset.mem_range.mp
    (Finset.mem_filter.mp hk).1⟩) (fun k hk ↦ (hp ⟨k, Finset.mem_range.mp
      (Finset.mem_filter.mp hk).1⟩).mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ heq ↦ congrArg Fin.val (fin256EquivWord.injective heq)) (fun x hx ↦ ?_)
  let m := fin256EquivWord.symm x
  have hmx : fin256EquivWord m = x := fin256EquivWord.apply_symm_apply x
  exact ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr m.2, (hp m).mp (hmx.symm ▸ hx)⟩, hmx⟩

private def corrOmegaNats : List ℕ :=
  [0, 1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 129]

private lemma mem_noiseDiffSet_corr_eight_iff_testBit (m : Fin 256) :
    fin256EquivWord m ∈ noiseDiffSet (corrPhaseErrors 8) ↔ corrDiffMask.testBit m.1 = true := by
  have hall : allPow 8 0 (fun k ↦
      (corrOmegaNats.any fun a ↦ corrOmegaNats.any fun b ↦ (a != b) && ((a ^^^ b) == k)) ==
        bitAt corrDiffMask k) = true := by rw [corrDiffMask_def]; decide
  have heq_om : corrPhaseErrors 8 =
      ([0, 1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 129] :
        List (Fin 256)).toFinset.map fin256EquivWord.toEmbedding := by decide
  rw [← bitAt_eq_testBit, ← beq_iff_eq.mp ((allPow8_iff.mp hall) m.1 m.2), List.any_eq_true,
    mem_noiseDiffSet_iff, heq_om, show (0 : Fin 8 → ZMod 2) = fin256EquivWord 0 by decide,
    fin256EquivWord.injective.ne_iff]
  have hmap : ([0, 1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192,
      129] : List (Fin 256)).map Fin.val = corrOmegaNats := by decide
  have hmem : ∀ a : Fin 256, a ∈ ([0, 1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192,
      129] : List (Fin 256)).toFinset ↔ a.1 ∈ corrOmegaNats := fun a ↦ by
    rw [List.mem_toFinset, ← hmap, List.mem_map]
    exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ Fin.ext hba ▸ hb⟩
  have hlt : ∀ a ∈ corrOmegaNats, a < 256 := by decide
  constructor
  · rintro ⟨hm0, _, hx, _, hy, hdiff⟩
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩; rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hxor : xorFin256 a b = m := fin256EquivWord.injective
      ((fin256ToWord_xor a b).trans hdiff)
    have hab : a.1 ≠ b.1 := fun h ↦ hm0 (by rw [← hxor]; exact Fin.ext (by simp [h, Nat.xor_self]))
    exact ⟨a.1, (hmem a).mp ha, List.any_eq_true.mpr ⟨b.1, (hmem b).mp hb,
      Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hab, beq_iff_eq.mpr (congrArg Fin.val hxor)⟩⟩⟩
  · rintro ⟨a, ha, hb_any⟩
    rcases List.any_eq_true.mp hb_any with ⟨b, hb, hand⟩
    obtain ⟨hab, hxor⟩ := Bool.and_eq_true_iff.mp hand
    let fa : Fin 256 := ⟨a, hlt a ha⟩; let fb : Fin 256 := ⟨b, hlt b hb⟩
    refine ⟨fun h0 ↦ (bne_iff_ne.mp hab) (nat_eq_of_xor_eq_zero
        ((beq_iff_eq.mp hxor).trans (congrArg Fin.val h0))),
      fin256EquivWord fa, Finset.mem_map.mpr ⟨fa, (hmem fa).mpr ha, rfl⟩,
      fin256EquivWord fb, Finset.mem_map.mpr ⟨fb, (hmem fb).mpr hb, rfl⟩,
      (fin256ToWord_xor fa fb).symm.trans (congrArg fin256EquivWord (Fin.ext (beq_iff_eq.mp hxor)))⟩

/-- Explicit 9-element independent set `{0, 21, 42, 91, 124, 142, 183, 201, 227}` in
`cayleyNoiseGraph (corrPhaseErrors 8)` (Lemma 8.5(iv)). -/
def corrIndepWitness : Finset (Fin 8 → ZMod 2) :=
  ([0, 21, 42, 91, 124, 142, 183, 201, 227] : List (Fin 256)).toFinset.map
    fin256EquivWord.toEmbedding

theorem corrIndepWitness_card : corrIndepWitness.card = 9 := by
  rw [corrIndepWitness, Finset.card_map]; decide

theorem corrIndepWitness_isIndepSet :
    (cayleyNoiseGraph (corrPhaseErrors 8)).IsIndepSet
      (corrIndepWitness : Set (Fin 8 → ZMod 2)) := by
  have hchk : ([0, 21, 42, 91, 124, 142, 183, 201, 227] : List ℕ).all (fun a ↦
      ([0, 21, 42, 91, 124, 142, 183, 201, 227] : List ℕ).all (fun b ↦
        (a == b) || !bitAt corrDiffMask (a ^^^ b))) = true := by rw [corrDiffMask_def]; decide
  intro x hx y hy hne hadj
  rw [Finset.mem_coe, corrIndepWitness, Finset.mem_map] at hx hy
  rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
  have hab : a.1 ≠ b.1 := fun h ↦ hne (congrArg _ (Fin.ext h))
  rcases (cayleyNoiseGraph_adj (corrPhaseErrors 8) _ _).mp hadj with ⟨_, hdiff⟩
  have hsub : fin256EquivWord.toEmbedding a - fin256EquivWord.toEmbedding b =
      fin256EquivWord (xorFin256 a b) := (fin256ToWord_xor a b).symm
  rw [hsub, mem_noiseDiffSet_corr_eight_iff_testBit, ← bitAt_eq_testBit, xorFin256_val] at hdiff
  rw [List.mem_toFinset] at ha hb
  have hmap : ([0, 21, 42, 91, 124, 142, 183, 201, 227] : List (Fin 256)).map Fin.val =
      [0, 21, 42, 91, 124, 142, 183, 201, 227] := by decide
  have ha_n : a.1 ∈ ([0, 21, 42, 91, 124, 142, 183, 201, 227] : List ℕ) :=
    hmap ▸ List.mem_map.mpr ⟨a, ha, rfl⟩
  have hb_n : b.1 ∈ ([0, 21, 42, 91, 124, 142, 183, 201, 227] : List ℕ) :=
    hmap ▸ List.mem_map.mpr ⟨b, hb, rfl⟩
  have h2 := (List.all_eq_true.mp ((List.all_eq_true.mp hchk) a.1 ha_n)) b.1 hb_n
  simp [hab, hdiff] at h2

/-- Exact independence number `(cayleyNoiseGraph (corrPhaseErrors 8)).indepNum = 9`
(Lemma 8.5(iv)). -/
theorem cayleyNoiseGraph_corr_eight_indepNum :
    (cayleyNoiseGraph (corrPhaseErrors 8)).indepNum = 9 := by
  refine le_antisymm ?_ (corrIndepWitness_card ▸ corrIndepWitness_isIndepSet.card_le_indepNum)
  obtain ⟨S, hS⟩ := (cayleyNoiseGraph (corrPhaseErrors 8)).exists_isNIndepSet_indepNum
  rw [← hS.card_eq, ← Finset.card_map fin256EquivWord.symm.toEmbedding]
  refine card_le_nine_of_indep_corrDiffMask _ fun a ha b hb hab ↦ ?_
  rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩; rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h ↦ hab (congrArg _ h)
  by_contra hbit
  let m : Fin 256 := xorFin256 (fin256EquivWord.symm x) (fin256EquivWord.symm y)
  have hm_word : fin256EquivWord m = x - y := by
    change fin256ToWord (xorFin256 (wordToFin256 x) (wordToFin256 y)) = x - y
    rw [fin256ToWord_xor, fin256ToWord_wordToFin256, fin256ToWord_wordToFin256]
  have hbit_m : corrDiffMask.testBit m.1 = true := by
    simpa [m] using Bool.eq_true_of_not_eq_false hbit
  exact hS.isIndepSet hx hy hxy ((cayleyNoiseGraph_adj _ x y).mpr ⟨hxy, hm_word ▸
    (mem_noiseDiffSet_corr_eight_iff_testBit m).mpr hbit_m⟩)

/-- **Capacity under correlated phase noise at `n = 8`** (Lemma 8.5). -/
theorem catQubit_correlated_eight :
    (noiseDiffSet (corrPhaseErrors 8)).ncard = 96 ∧
    {d ∈ noiseDiffSet (corrPhaseErrors 8) | hammingNorm d = 1}.ncard = 8 ∧
    {d ∈ noiseDiffSet (corrPhaseErrors 8) | hammingNorm d = 2}.ncard = 28 ∧
    {d ∈ noiseDiffSet (corrPhaseErrors 8) | hammingNorm d = 3}.ncard = 40 ∧
    {d ∈ noiseDiffSet (corrPhaseErrors 8) | hammingNorm d = 4}.ncard = 20 ∧
    noiseDiffSet (corrPhaseErrors 8) ⊂
      noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 2) ∧
    (noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 2)).ncard = 162 ∧
    Fintype.card (Fin 8 → ZMod 2) = 256 ∧
    (cayleyNoiseGraph (corrPhaseErrors 8)).IsRegularOfDegree 96 ∧
    maxPhaseCapacity (ZMod 2) 8 (corrPhaseErrors 8) =
      (cayleyNoiseGraph (corrPhaseErrors 8)).indepNum ∧
    (cayleyNoiseGraph (corrPhaseErrors 8)).indepNum = 9 ∧
    maxPhaseCapacity (ZMod 2) 8 (corrPhaseErrors 8) = 9 := by
  have hc96 : (noiseDiffSet (corrPhaseErrors 8)).ncard = 96 := by
    change {d : Fin 8 → ZMod 2 | d ∈ noiseDiffSet (corrPhaseErrors 8)}.ncard = 96
    rw [ncard_set_fin256EquivWord _ (fun k ↦ bitAt corrDiffMask k) (fun m ↦ by
      rw [mem_noiseDiffSet_corr_eight_iff_testBit, bitAt_eq_testBit]), corrDiffMask_def]
    decide
  have hw : ∀ w : ℕ, {d ∈ noiseDiffSet (corrPhaseErrors 8) | hammingNorm d = w}.ncard =
      countPow 8 0 (fun k ↦ bitAt corrDiffMask k && (popcount8 k == w)) := fun w ↦
    ncard_set_fin256EquivWord _ _ fun m ↦ by
      rw [mem_noiseDiffSet_corr_eight_iff_testBit, bitAt_eq_testBit,
        fin256EquivWord_apply, hammingNorm_fin256ToWord, Bool.and_eq_true, beq_iff_eq]
  have hc162 : (noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 2)).ncard = 162 := by
    change {d : Fin 8 → ZMod 2 |
      d ∈ noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 2)}.ncard = 162
    rw [ncard_set_fin256EquivWord _ (fun k ↦ (k != 0) && (popcount8 k).ble 4) (fun m ↦ by
      rw [noiseDiffSet_def, hammingBall_zero_sub_hammingBall_zero, Set.mem_sdiff, Finset.mem_coe,
        TauCeti.mem_hammingBall, hammingDist_zero_left, Set.mem_singleton_iff,
        fin256EquivWord_apply, hammingNorm_fin256ToWord, Bool.and_eq_true, bne_iff_ne, Nat.ble_eq,
        and_comm]
      refine and_congr_left fun _ ↦ ?_
      rw [show (0 : Fin 8 → ZMod 2) = fin256ToWord 0 by decide, ← fin256EquivWord_apply,
        ← fin256EquivWord_apply, not_congr fin256EquivWord.injective.eq_iff, Fin.ext_iff,
        Fin.val_zero])]; decide
  obtain ⟨hsub, _, hreg, hcap⟩ := catQubit_correlated_noise 8
  have hssub : noiseDiffSet (corrPhaseErrors 8) ⊂
      noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 2) :=
    lt_of_le_of_ne hsub fun heq ↦ by rw [heq, hc162] at hc96; omega
  rw [hc96] at hreg; have hind := cayleyNoiseGraph_corr_eight_indepNum
  exact ⟨hc96, (hw 1).trans (by rw [corrDiffMask_def]; decide),
    (hw 2).trans (by rw [corrDiffMask_def]; decide),
    (hw 3).trans (by rw [corrDiffMask_def]; decide),
    (hw 4).trans (by rw [corrDiffMask_def]; decide), hssub, hc162, by simp [ZMod.card],
    hreg, hcap, hind, hcap.trans hind⟩

/-! ### 5. Exact Binary Uniform Capacities `A_2(8, 3) = 20` and `A_2(16, 6) = 256` -/

private def sgnZ2 (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private def dotZ2 (u v : Fin 9 → ZMod 2) : ℤ := ∑ j : Fin 9, sgnZ2 (u j) * sgnZ2 (v j)

/-- Exact classical nonlinear packing capacity `A_2(8, 3) = 20` (achieved by `julinCode8`). -/
theorem maxHammingCodeCard_two_eight_three : TauCeti.maxHammingCodeCard 2 8 3 = 20 := by
  refine le_antisymm ?_ twenty_le_maxHammingCodeCard_two_eight_three
  obtain ⟨C₀, hC₀, hcard₀⟩ := TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard 2 8 3
  rw [← hcard₀]; by_contra hgt
  obtain ⟨C₁, hsub₁, hcard₁⟩ := Finset.exists_subset_card_eq (by omega : 21 ≤ C₀.card)
  have hfin2_inj : ∀ a b : Fin 2, ((a.1 : ℕ) : ZMod 2) = ((b.1 : ℕ) : ZMod 2) → a = b := by decide
  have hz2_self : ∀ s : ZMod 2, s + s = 0 := by decide
  have heven_cases : ∀ d : Fin 10, (d.1 : ZMod 2) = 0 → 3 ≤ d.1 →
      d.1 = 4 ∨ d.1 = 6 ∨ d.1 = 8 := by decide
  let ext9 : (Fin 8 → Fin 2) → (Fin 9 → ZMod 2) := fun x ↦
    Fin.snoc (fun i ↦ ((x i).1 : ZMod 2)) (∑ i : Fin 8, ((x i).1 : ZMod 2))
  have hext_inj : Function.Injective ext9 := fun x y hxy ↦ funext fun i ↦ by
    have hi := congrFun hxy i.castSucc
    dsimp only [ext9] at hi
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hi
    exact hfin2_inj (x i) (y i) hi
  let S : Finset (Fin 9 → ZMod 2) := C₁.image ext9
  have hScard : S.card = 21 := by rw [Finset.card_image_of_injective _ hext_inj, hcard₁]
  have hpar : ∀ u ∈ S, ∑ j : Fin 9, u j = 0 := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rw [Fin.sum_univ_castSucc]
    dsimp only [ext9]
    simp_rw [Fin.snoc_castSucc]
    rw [Fin.snoc_last]
    exact hz2_self (∑ i : Fin 8, ((x i).1 : ZMod 2))
  have hdistS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      hammingDist u v = 4 ∨ hammingDist u v = 6 ∨ hammingDist u v = 8 := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hge3 : 3 ≤ hammingDist (ext9 x) (ext9 y) := (hC₀ x (hsub₁ hx) y (hsub₁ hy)
      fun h ↦ huv (congrArg _ h)).trans (by
      unfold hammingDist
      rw [← Finset.card_map Fin.castSuccEmb]
      refine Finset.card_le_card fun j hj ↦ ?_
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, fun heq ↦ hi.2 ?_⟩
      dsimp only [ext9] at heq
      rw [show Fin.castSuccEmb i = i.castSucc from rfl, Fin.snoc_castSucc,
        Fin.snoc_castSucc] at heq
      exact hfin2_inj (x i) (y i) heq)
    have hmod : ((hammingDist (ext9 x) (ext9 y) : ℕ) : ZMod 2) = 0 := by
      have h1 : ∀ a b : ZMod 2, (if a ≠ b then (1 : ZMod 2) else 0) = a - b := by decide
      rw [hammingDist, Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, h1, Finset.sum_sub_distrib,
        hpar _ hu, hpar _ hv, sub_self]
    have hle9 : hammingDist (ext9 x) (ext9 y) < 10 := by
      have h := hammingDist_le_card_fintype (x := ext9 x) (y := ext9 y); simp at h; omega
    exact heven_cases ⟨hammingDist (ext9 x) (ext9 y), hle9⟩ hmod hge3
  have hdot : ∀ u v : Fin 9 → ZMod 2, dotZ2 u v = 9 - 2 * (hammingDist u v : ℤ) := fun u v ↦ by
    have h1 : ∀ a b : ZMod 2, sgnZ2 a * sgnZ2 b = 1 - 2 * (if a ≠ b then (1 : ℤ) else 0) := by
      decide
    simp_rw [dotZ2, h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hammingDist, Finset.card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; simp
  have hub : ∑ u ∈ S, ∑ v ∈ S, (dotZ2 u v + 3) * (dotZ2 u v - 1) ≤ 2688 := by
    calc ∑ u ∈ S, ∑ v ∈ S, (dotZ2 u v + 3) * (dotZ2 u v - 1)
        ≤ ∑ _u ∈ S, (128 : ℤ) := Finset.sum_le_sum fun u hu ↦ by
          rw [← Finset.sum_erase_add _ _ hu, hdot u u, hammingDist_self]
          have hsub32 : ∑ v ∈ S.erase u, (dotZ2 u v + 3) * (dotZ2 u v - 1) ≤
              ((S.erase u).filter (fun v ↦ hammingDist u v = 8)).card * (32 : ℤ) := by
            rw [← Finset.sum_filter_add_sum_filter_not (S.erase u) (fun v ↦ hammingDist u v = 8)]
            have h0 : ∑ v ∈ (S.erase u).filter (fun v ↦ ¬hammingDist u v = 8),
                (dotZ2 u v + 3) * (dotZ2 u v - 1) = 0 := Finset.sum_eq_zero fun v hv ↦ by
              obtain ⟨hvE, hvn8⟩ := Finset.mem_filter.mp hv
              obtain ⟨hvu, hvS⟩ := Finset.mem_erase.mp hvE
              rcases hdistS u hu v hvS hvu.symm with h4 | h6 | h8
              · rw [hdot, h4]; norm_num
              · rw [hdot, h6]; norm_num
              · exact absurd h8 hvn8
            have h32_term : ∀ v ∈ (S.erase u).filter (fun v ↦ hammingDist u v = 8),
                (dotZ2 u v + 3) * (dotZ2 u v - 1) = 32 := fun v hv ↦ by
              rw [hdot, (Finset.mem_filter.mp hv).2]; norm_num
            have h32 : ∑ v ∈ (S.erase u).filter (fun v ↦ hammingDist u v = 8),
                (dotZ2 u v + 3) * (dotZ2 u v - 1) =
                ((S.erase u).filter (fun v ↦ hammingDist u v = 8)).card * (32 : ℤ) := by
              rw [Finset.sum_congr rfl h32_term, Finset.sum_const, nsmul_eq_mul]
            linarith
          have hle1 : ((S.erase u).filter (fun v ↦ hammingDist u v = 8)).card ≤ 1 :=
            Finset.card_le_one.mpr fun v hv w hw ↦ by
              by_contra hvw
              obtain ⟨hvE, hv8⟩ := Finset.mem_filter.mp hv
              obtain ⟨hwE, hw8⟩ := Finset.mem_filter.mp hw
              let u' : Fin 9 → ZMod 2 := fun j ↦ 1 - u j
              have hcomp : ∀ z : Fin 9 → ZMod 2, hammingDist u' z + hammingDist u z = 9 :=
                fun z ↦ by
                  have hc : ∀ a b : ZMod 2,
                      (if 1 - a ≠ b then 1 else 0) + (if a ≠ b then 1 else 0) = 1 := by decide
                  simp only [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib, u', hc]
                  simp
              have htri := hammingDist_triangle v u' w
              rw [hammingDist_comm v u'] at htri
              rcases hdistS v (Finset.mem_of_mem_erase hvE) w (Finset.mem_of_mem_erase hwE) hvw
                with hd | hd | hd <;> linarith [hcomp v, hcomp w]
          have hle1' : (((S.erase u).filter (fun v ↦ hammingDist u v = 8)).card : ℤ) ≤ 1 := by
            exact_mod_cast hle1
          have hdiag96 : ((9 - 2 * ((0 : ℕ) : ℤ) + 3) * (9 - 2 * ((0 : ℕ) : ℤ) - 1)) = 96 := by
            norm_num
          rw [hdiag96]; linarith
      _ = 2688 := by rw [Finset.sum_const, hScard]; norm_num
  have hodd_sq : ∀ f : (Fin 9 → ZMod 2) → ZMod 2, 1 ≤ (∑ u ∈ S, sgnZ2 (f u)) ^ 2 := fun f ↦ by
    have hrw : ∀ a : ZMod 2, sgnZ2 a = 1 - 2 * (if a = 0 then 0 else 1) := by decide
    have hne : ∑ u ∈ S, sgnZ2 (f u) ≠ 0 := by
      simp_rw [hrw, Finset.sum_sub_distrib, Finset.sum_const, hScard, ← Finset.mul_sum,
        nsmul_eq_mul, mul_one]; omega
    have habs : 1 ≤ |∑ u ∈ S, sgnZ2 (f u)| := Int.one_le_abs hne
    nlinarith [sq_abs (∑ u ∈ S, sgnZ2 (f u))]
  have h1 : 9 ≤ ∑ u ∈ S, ∑ v ∈ S, dotZ2 u v := by
    have heq : ∑ j : Fin 9, (∑ u ∈ S, sgnZ2 (u j)) ^ 2 = ∑ u ∈ S, ∑ v ∈ S, dotZ2 u v := by
      calc ∑ j : Fin 9, (∑ u ∈ S, sgnZ2 (u j)) ^ 2
          = ∑ j : Fin 9, ∑ u ∈ S, ∑ v ∈ S, sgnZ2 (u j) * sgnZ2 (v j) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        _ = ∑ u ∈ S, ∑ j : Fin 9, ∑ v ∈ S, sgnZ2 (u j) * sgnZ2 (v j) := Finset.sum_comm
        _ = ∑ u ∈ S, ∑ v ∈ S, dotZ2 u v := Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    rw [← heq]; calc (9 : ℤ) = ∑ _j : Fin 9, 1 := by decide
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hodd_sq (fun u ↦ u j)
  have h2 : 4041 ≤ ∑ u ∈ S, ∑ v ∈ S, (dotZ2 u v) ^ 2 := by
    have heq : ∑ j : Fin 9, ∑ k : Fin 9, (∑ u ∈ S, sgnZ2 (u j) * sgnZ2 (u k)) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, (dotZ2 u v) ^ 2 := by
      calc ∑ j : Fin 9, ∑ k : Fin 9, (∑ u ∈ S, sgnZ2 (u j) * sgnZ2 (u k)) ^ 2
          = ∑ j : Fin 9, ∑ k : Fin 9, ∑ u ∈ S, ∑ v ∈ S,
              (sgnZ2 (u j) * sgnZ2 (v j)) * (sgnZ2 (u k) * sgnZ2 (v k)) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
              rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
        _ = ∑ j : Fin 9, ∑ u ∈ S, ∑ k : Fin 9, ∑ v ∈ S,
              (sgnZ2 (u j) * sgnZ2 (v j)) * (sgnZ2 (u k) * sgnZ2 (v k)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ u ∈ S, ∑ j : Fin 9, ∑ k : Fin 9, ∑ v ∈ S,
              (sgnZ2 (u j) * sgnZ2 (v j)) * (sgnZ2 (u k) * sgnZ2 (v k)) := Finset.sum_comm
        _ = ∑ u ∈ S, ∑ v ∈ S, (dotZ2 u v) ^ 2 := Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ ↦ by
              rw [dotZ2, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [← heq]; calc (4041 : ℤ) = ∑ _j : Fin 9, 449 := by decide
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
          have hjj : (∑ u ∈ S, sgnZ2 (u j) * sgnZ2 (u j)) ^ 2 = 441 := by
            have h1' : ∀ a : ZMod 2, sgnZ2 a * sgnZ2 a = 1 := by decide
            simp [h1', hScard]
          have hjk : 8 ≤ ∑ k ∈ Finset.univ.erase j, (∑ u ∈ S, sgnZ2 (u j) * sgnZ2 (u k)) ^ 2 :=
            calc (8 : ℤ) = ∑ _k ∈ Finset.univ.erase j, 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
                  have hm : ∀ a b : ZMod 2, sgnZ2 a * sgnZ2 b = sgnZ2 (a + b) := by decide
                  simp_rw [hm]; exact hodd_sq (fun u ↦ u j + u k)
          linarith
  have hexp : ∑ u ∈ S, ∑ v ∈ S, (dotZ2 u v + 3) * (dotZ2 u v - 1) =
      (∑ u ∈ S, ∑ v ∈ S, (dotZ2 u v) ^ 2) + 2 * (∑ u ∈ S, ∑ v ∈ S, dotZ2 u v) - 3 * 441 := by
    have h441 : ∑ _u ∈ S, ∑ _v ∈ S, (3 : ℤ) = 3 * 441 := by simp [hScard]
    rw [← h441]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Exact uniform `t = 1` cat-qubit phase capacity on `n = 8` qubits: `K_max(8, 1) = 20`. -/
theorem maxUniformPhaseCapacity_zmod2_eight_one : maxUniformPhaseCapacity (ZMod 2) 8 1 = 20 := by
  rw [maxUniformPhaseCapacity_eq_maxHammingCodeCard, ZMod.card 2,
    maxHammingCodeCard_two_eight_three]

private def fastKrawRec (q n j : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | a + 1, w =>
    let term : ℤ := (if a % 2 = 0 then (1 : ℤ) else -1) * ((q - 1 : ℤ) ^ (w - a)) *
      ((Nat.descFactorial j a / Nat.factorial a : ℕ) : ℤ) *
      ((Nat.descFactorial (n - j) (w - a) / Nat.factorial (w - a) : ℕ) : ℤ)
    term + fastKrawRec q n j a w

private def fastKraw216 (w j : ℕ) : ℤ := fastKrawRec 2 16 j (w + 1) w

private lemma neg_one_pow_eq_ite_mod (a : ℕ) :
    (-1 : ℤ) ^ a = if a % 2 = 0 then 1 else -1 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have hk : a = 2 * (a / 2) := by omega
    simp only [h, ↓reduceIte]; rw [hk, pow_mul]; norm_num
  · have hk : a = 2 * (a / 2) + 1 := by omega
    have hne : a % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; rw [hk, pow_succ, pow_mul]; norm_num

private lemma fastKrawRec_eq_sum (q n j m w : ℕ) :
    fastKrawRec q n j m w = ∑ a ∈ Finset.range m,
      (-1 : ℤ) ^ a * ((q - 1 : ℤ) ^ (w - a)) *
        (j.choose a : ℤ) * ((n - j).choose (w - a) : ℤ) := by
  induction m with
  | zero => simp [fastKrawRec]
  | succ a ih =>
    rw [fastKrawRec, ih, Finset.sum_range_succ, add_comm]
    congr 1
    simp only [← neg_one_pow_eq_ite_mod, Nat.choose_eq_descFactorial_div_factorial]

private lemma kraw_eq_fastKraw216 (w j : ℕ) :
    TauCeti.krawtchouk 2 16 w j = fastKraw216 w j := by
  rw [fastKraw216, TauCeti.krawtchouk_def, fastKrawRec_eq_sum]

private def lpWeightNat : ℕ → ℕ
  | 1 => 2205 | 2 => 840 | 3 => 320 | 4 => 78 | 9 => 7 | 12 => 62 | 13 => 114 | _ => 0

private def lpDual16Weight (k : Fin 17) : ℕ := lpWeightNat k.1

private def lpSumRec (i : ℕ) : ℤ :=
  2205 * fastKraw216 1 i + 840 * fastKraw216 2 i + 320 * fastKraw216 3 i +
  78 * fastKraw216 4 i + 7 * fastKraw216 9 i + 62 * fastKraw216 12 i +
  114 * fastKraw216 13 i

private lemma sum_eq_lpSumRec (i : ℕ) :
    (∑ k : Fin 17, (lpDual16Weight k : ℤ) * TauCeti.krawtchouk 2 16 k.1 i) = lpSumRec i := by
  have hbij : (∑ k : Fin 17, (lpDual16Weight k : ℤ) * TauCeti.krawtchouk 2 16 k.1 i) =
      ∑ k ∈ Finset.range 17, (lpWeightNat k : ℤ) * TauCeti.krawtchouk 2 16 k i :=
    Finset.sum_bij (fun k _ ↦ k.1) (fun k _ ↦ Finset.mem_range.mpr k.2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  rw [hbij]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, lpWeightNat, Nat.cast_zero,
    Nat.cast_ofNat, zero_mul, zero_add, add_zero, kraw_eq_fastKraw216]
  rfl

private lemma lpDual16_kraw_zero :
    (∑ k : Fin 17, (lpDual16Weight k : ℤ) * TauCeti.krawtchouk 2 16 k.1 0) = 255 * 2800 := by
  rw [sum_eq_lpSumRec 0]; decide

private lemma lpDual16_kraw_ge_six (i : Fin 17) (hi : 6 ≤ i.1) :
    (∑ k : Fin 17, (lpDual16Weight k : ℤ) * TauCeti.krawtchouk 2 16 k.1 i.1) ≤ -2800 := by
  rw [sum_eq_lpSumRec i.1]
  have hc : ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List ℕ).all
      (fun j ↦ decide (lpSumRec j ≤ -2800)) = true := by decide
  have hi_mem : i.1 ∈ ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List ℕ) := by
    have hlt := i.2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  exact of_decide_eq_true ((List.all_eq_true.mp hc) i.1 hi_mem)

/-- Exact classical nonlinear packing capacity `A_2(16, 6) = 256` (Nordstrom–Robinson + LP dual). -/
theorem maxHammingCodeCard_two_sixteen_six : TauCeti.maxHammingCodeCard 2 16 6 = 256 := by
  refine le_antisymm ?_ two_five_six_le_maxHammingCodeCard_two_sixteen_six
  have hlp := TauCeti.maxHammingCodeCard_le_hammingLPBound (by decide : 1 ≤ 2) 16 6
  obtain ⟨B, hB, hBsum⟩ := TauCeti.exists_sum_eq_hammingLPBound (by decide : 1 ≤ 2) 16 6
  rw [← hBsum] at hlp
  obtain ⟨h0, h15, hnonneg, hdual⟩ := TauCeti.isHammingLPFeasible_iff.mp hB
  let c : Fin 17 → ℝ := fun i ↦
    ((∑ k : Fin 17, (lpDual16Weight k : ℤ) * TauCeti.krawtchouk 2 16 k.1 i.1 : ℤ) : ℝ)
  have hpos : 0 ≤ ∑ i : Fin 17, B i * c i := by
    calc (0 : ℝ) ≤ ∑ k : Fin 17, (lpDual16Weight k : ℝ) *
          ∑ i : Fin 17, B i * (TauCeti.krawtchouk 2 16 k.1 i.1 : ℝ) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hdual k)
      _ = ∑ i : Fin 17, B i * c i := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [c]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hle : ∑ i : Fin 17, B i * c i ≤ 256 * 2800 - 2800 * ∑ i : Fin 17, B i := by
    calc ∑ i : Fin 17, B i * c i
        ≤ ∑ i : Fin 17, ((if i = 0 then (256 * 2800 : ℝ) else 0) - 2800 * B i) :=
          Finset.sum_le_sum fun i _ ↦ by
            by_cases hi0 : i = 0
            · subst hi0
              have hc0 : c 0 = 255 * 2800 := by dsimp [c]; exact_mod_cast lpDual16_kraw_zero
              rw [h0, hc0]; norm_num
            · simp only [hi0, ↓reduceIte, zero_sub]
              by_cases hi6 : i.1 < 6
              · rw [h15 i (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi0)) hi6]; norm_num
              · have hci : c i ≤ -2800 := by
                  dsimp [c]; exact_mod_cast lpDual16_kraw_ge_six i (by omega)
                nlinarith [hnonneg i]
      _ = 256 * 2800 - 2800 * ∑ i : Fin 17, B i := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  exact_mod_cast (show (TauCeti.maxHammingCodeCard 2 16 6 : ℝ) ≤ 256 by linarith)

/-! ### 6. Regime Transition & Synthesis (Remark 8.6, Theorem 8.7) -/

/-- Three-dimensional subspace `W = span_{𝔽_2} {e_0, e_1, e_2} ≤ 𝔽_2^8` inside `D_corr ∪ {0}`
(Remark 8.6). -/
def corrCollapseSubspace : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.range fun j : Fin 3 ↦ Pi.single (Fin.castLE (by decide : 3 ≤ 8) j) (1 : ZMod 2))

/-- **Additive structure and capacity collapse under correlated noise** (Remark 8.6). -/
theorem catQubit_regime_transition :
    Module.finrank (ZMod 2) corrCollapseSubspace = 3 ∧
    (corrCollapseSubspace : Set (Fin 8 → ZMod 2)) \ {0} ⊆ noiseDiffSet (corrPhaseErrors 8) ∧
    ¬ ((corrCollapseSubspace : Set (Fin 8 → ZMod 2)) \ {0} ⊆
      noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1)) ∧
    maxPhaseCapacity (ZMod 2) 8 (corrPhaseErrors 8) ≤
      2 ^ (8 - Module.finrank (ZMod 2) corrCollapseSubspace) ∧
    2 ^ (8 - Module.finrank (ZMod 2) corrCollapseSubspace) = 32 ∧
    maxPhaseCapacity (ZMod 2) 8 (corrPhaseErrors 8) = 9 ∧
    TauCeti.maxLinearCodeCard (ZMod 2) 8 3 = 16 ∧
    maxUniformPhaseCapacity (ZMod 2) 8 1 = 20 := by
  let b : Fin 3 → Fin 8 → ZMod 2 := fun j ↦ Pi.single (Fin.castLE (by decide : 3 ≤ 8) j) 1
  have hli : LinearIndependent (ZMod 2) b := Fintype.linearIndependent_iff.mpr fun g hg j ↦ by
    simpa [b, Finset.sum_apply, Pi.single_apply, Fin.castLE_inj] using
      congrFun hg (Fin.castLE (by decide : 3 ≤ 8) j)
  have hrk : Module.finrank (ZMod 2) corrCollapseSubspace = 3 := by
    rw [corrCollapseSubspace, finrank_span_eq_card hli, Fintype.card_fin]
  have hsub : (corrCollapseSubspace : Set (Fin 8 → ZMod 2)) \ {0} ⊆
      noiseDiffSet (corrPhaseErrors 8) := by
    rintro w ⟨hw, hw0⟩
    rw [SetLike.mem_coe, corrCollapseSubspace, Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, rfl⟩
    have hc_ne : c ≠ 0 := fun hc0 ↦ hw0 (by subst hc0; simp)
    have hbit : corrDiffMask.testBit (wordToFin256 (∑ i : Fin 3, c i • b i)).1 = true := by
      rw [corrDiffMask_def]; revert c hc_ne; decide
    have hm := (mem_noiseDiffSet_corr_eight_iff_testBit
      (wordToFin256 (∑ i : Fin 3, c i • b i))).mpr hbit
    rwa [fin256EquivWord_apply, fin256ToWord_wordToFin256] at hm
  have hnot_unif : ¬ ((corrCollapseSubspace : Set (Fin 8 → ZMod 2)) \ {0} ⊆
      noiseDiffSet (TauCeti.hammingBall (0 : Fin 8 → ZMod 2) 1)) := fun hunif ↦ by
    let v : Fin 8 → ZMod 2 := b 0 + b 1 + b 2
    have hmem := hunif ⟨Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.subset_span ⟨2, rfl⟩), by decide⟩
    rw [noiseDiffSet_def, hammingBall_zero_sub_hammingBall_zero, Set.mem_sdiff, Finset.mem_coe,
      TauCeti.mem_hammingBall, hammingDist_zero_left] at hmem
    have hwt : hammingNorm v = 3 := by decide
    linarith [hmem.1]
  have halg : maxPhaseCapacity (ZMod 2) 8 (corrPhaseErrors 8) ≤
      2 ^ (8 - Module.finrank (ZMod 2) corrCollapseSubspace) := by
    have h := thm_algebraic_capacity_bound_submodule corrCollapseSubspace hsub
    rwa [ZMod.card 2, ← cor_exact_capacity_identity] at h
  exact ⟨hrk, hsub, hnot_unif, halg, by rw [hrk]; rfl,
    catQubit_correlated_eight.2.2.2.2.2.2.2.2.2.2.2,
    maxLinearCodeCard_zmod2_eight_three, maxUniformPhaseCapacity_zmod2_eight_one⟩

/-- **Logical capacity of cat-qubit arrays under phase-biased noise**
(Theorem 8.7 of `arXiv:2603.22336v1`). -/
theorem catQubit_logical_capacity :
    (∀ n t : ℕ,
      maxUniformPhaseCapacity (ZMod 2) n t = TauCeti.maxHammingCodeCard 2 n (2 * t + 1) ∧
      (TauCeti.maxLinearCodeCard (ZMod 2) n (2 * t + 1) <
          TauCeti.maxHammingCodeCard 2 n (2 * t + 1) →
        ∃ S : Finset (Fin n → ZMod 2),
          S.Nonempty ∧
          Corrects (fourierSupportCode S)
            (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)) ∧
          ∀ S_aff : Finset (Fin n → ZMod 2),
            IsAffineSupport S_aff →
            Corrects (fourierSupportCode S_aff)
              (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)) →
            Module.finrank ℂ (fourierSupportCode S_aff) <
              Module.finrank ℂ (fourierSupportCode S))) ∧
    (TauCeti.maxLinearCodeCard (ZMod 2) 8 3 = 16 ∧ TauCeti.maxHammingCodeCard 2 8 3 = 20 ∧
      maxUniformPhaseCapacity (ZMod 2) 8 1 = 20 ∧
      TauCeti.maxLinearCodeCard (ZMod 2) 16 6 = 128 ∧ TauCeti.maxHammingCodeCard 2 16 6 = 256 ∧
      Corrects (fourierSupportCode nordstromRobinson16)
        (phaseErrorFamily (TauCeti.hammingBall (0 : Fin 16 → ZMod 2) 2)) ∧
      Module.finrank ℂ (fourierSupportCode nordstromRobinson16) = 256) ∧
    ((∀ n : ℕ, maxPhaseCapacity (ZMod 2) n (corrPhaseErrors n) =
        (cayleyNoiseGraph (corrPhaseErrors n)).indepNum) ∧
      (cayleyNoiseGraph (corrPhaseErrors 8)).indepNum = 9 ∧
      maxPhaseCapacity (ZMod 2) 8 (corrPhaseErrors 8) = 9) ∧
    (∀ (n t : ℕ) (p : ℝ),
      ((∑ e ∈ TauCeti.hammingBall (0 : Fin n → ZMod 2) t,
          p ^ hammingNorm e * (1 - p) ^ (n - hammingNorm e)) = catQubitThresholdProb n t p) ∧
      (∀ S : Finset (Fin n → ZMod 2),
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * t + 1 ≤ hammingDist x y) →
          Corrects (fourierSupportCode S)
            (phaseErrorFamily (TauCeti.hammingBall (0 : Fin n → ZMod 2) t)))) :=
  ⟨fun n t ↦ ⟨by rw [maxUniformPhaseCapacity_eq_maxHammingCodeCard, ZMod.card 2],
      (catQubit_nonlinear_separation n t).2⟩,
    ⟨maxLinearCodeCard_zmod2_eight_three, maxHammingCodeCard_two_eight_three,
      maxUniformPhaseCapacity_zmod2_eight_one, maxLinearCodeCard_zmod2_sixteen_six,
      maxHammingCodeCard_two_sixteen_six, nordstromRobinson16_corrects_phaseErrorFamily,
      by rw [fourierSupportCode_finrank, nordstromRobinson16_card]⟩,
    ⟨fun n ↦ cor_exact_capacity_identity (ZMod 2) n (corrPhaseErrors n),
      cayleyNoiseGraph_corr_eight_indepNum, catQubit_correlated_eight.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun n t p ↦ ⟨(catQubit_threshold_prob n t p).1, (catQubit_threshold_prob n t p).2.2⟩⟩

end Papers.arxiv_2603_22336
