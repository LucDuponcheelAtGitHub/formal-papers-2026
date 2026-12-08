module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BoundedPrimeGaps.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Function.Intersectivity
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Compactness.Compact

/-!
# Factorial Admissible Blocks and Probability Compactness for Prime-Producing Chains

This module develops two general ingredients for assembling strictly increasing infinite chains of
prime-producing tuples from uniform positive-density block estimates under standard Lean axioms:
* **Factorial admissible sets and disjoint monotone blocks (`Nat.factorialShift`,
  `Nat.factorialBlock`)**: the shifted factorial map `n ↦ (n + 2)!` is strictly increasing and maps
  every finite set `s : Finset ℕ` to a prime-admissible finite set
  `(s.image factorialShift).IsPrimeAdmissible`, inducing an infinite sequence of disjoint strictly
  ordered prime-admissible blocks of arbitrary prescribed sizes `k : ℕ → ℕ`;
* **Weak-* probability compactness + Bergelson intersectivity
  (`Nat.exists_strictMono_infinite_primes_of_block_density`)**: given any strictly increasing block
  sequence `H : ℕ → Finset ℕ` of nonempty sets and positive density lower bound `c₀ > 0`
  satisfied on finitely many blocks `j < M` for arbitrarily large shift thresholds `M`, weak-*
  compactness on `ProbabilityMeasure (ℕ → Bool)` (`CompactSpace`), Bergelson's intersectivity
  lemma (`MeasureTheory.bergelson'`), and Cantor's intersection theorem yield a strictly increasing
  infinite sequence `h : ℕ → ℕ` whose every finite initial segment `Fin r → ℕ` is simultaneously
  shifted into primes infinitely often.

## Main declarations

* `Nat.factorialShift`, `Nat.factorialShift_def`, `Nat.factorialShift_strictMono`,
  `Nat.isPrimeAdmissible_image_factorialShift`: factorial shift map, strict monotonicity, and
  universal prime-admissibility of finite images.
* `Nat.factorialBlockStart`, `Nat.factorialBlockStart_zero`, `Nat.factorialBlockStart_succ`,
  `Nat.factorialBlock`, `Nat.factorialBlock_def`, `Nat.card_factorialBlock`,
  `Nat.factorialBlock_lt_of_lt`, `Nat.isPrimeAdmissible_biUnion_factorialBlock`: disjoint
  strictly ordered prime-admissible blocks of prescribed lengths.
* `Nat.exists_strictMono_infinite_primes_of_block_density`: extraction of an infinite strictly
  increasing prime-producing chain from uniform positive block density.
-/

public section

namespace Nat

/-! ### 1. Factorial Admissible Sets and Disjoint Monotone Blocks -/

/-- The shifted factorial map `n ↦ (n + 2)!`, whose finite images are always prime-admissible. -/
@[expose] def factorialShift (n : ℕ) : ℕ :=
  (n + 2)!

/-- Definitional unfolding of `Nat.factorialShift`. -/
@[simp]
theorem factorialShift_def (n : ℕ) : factorialShift n = (n + 2)! :=
  rfl

/-- `Nat.factorialShift` is strictly increasing on `ℕ`. -/
theorem factorialShift_strictMono : StrictMono factorialShift := by
  intro a b hab
  simp only [factorialShift_def]
  exact (Nat.factorial_lt (by omega)).mpr (by omega)

/-- Every finite image of `Nat.factorialShift` is prime-admissible (`Finset.IsPrimeAdmissible`),
because for any prime `p` every `n ≥ p - 2` satisfies `p ∣ (n + 2)!`, leaving at most `p - 2`
nonzero residues modulo `p` in addition to `0`. -/
theorem isPrimeAdmissible_image_factorialShift (s : Finset ℕ) :
    (s.image factorialShift).IsPrimeAdmissible := by
  intro p hp
  have hp2 : 2 ≤ p := hp.two_le
  have hsub : (s.image factorialShift).image (· % p) ⊆
      insert 0 ((Finset.range (p - 2)).image (fun n ↦ factorialShift n % p)) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases hn : n < p - 2
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
    · have hp_le : p ≤ n + 2 := by omega
      have hdvd : p ∣ (n + 2)! := Nat.dvd_factorial hp.pos hp_le
      exact Finset.mem_insert.mpr (Or.inl (Nat.mod_eq_zero_of_dvd hdvd))
  have hcard : ((s.image factorialShift).image (· % p)).card ≤
      (insert 0 ((Finset.range (p - 2)).image (fun n ↦ factorialShift n % p))).card :=
    Finset.card_le_card hsub
  have hle_ins := Finset.card_insert_le 0
    ((Finset.range (p - 2)).image (fun n ↦ factorialShift n % p))
  have hle_rng :
      ((Finset.range (p - 2)).image (fun n ↦ factorialShift n % p)).card ≤ p - 2 := by
    simpa [Finset.card_range] using Finset.card_image_le (f := fun n ↦ factorialShift n % p)
      (s := Finset.range (p - 2))
  omega

/-- Starting index of the `j`-th contiguous block of lengths given by `k : ℕ → ℕ`. -/
@[expose] def factorialBlockStart (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => factorialBlockStart k j + k j

/-- Base unfolding of `Nat.factorialBlockStart` at index `0`. -/
@[simp]
theorem factorialBlockStart_zero (k : ℕ → ℕ) : factorialBlockStart k 0 = 0 :=
  rfl

/-- Recursive unfolding of `Nat.factorialBlockStart` at index `j + 1`. -/
@[simp]
theorem factorialBlockStart_succ (k : ℕ → ℕ) (j : ℕ) :
    factorialBlockStart k (j + 1) = factorialBlockStart k j + k j :=
  rfl

private lemma factorialBlockStart_add_le {k : ℕ → ℕ} {j₁ j₂ : ℕ} (hj : j₁ < j₂) :
    factorialBlockStart k j₁ + k j₁ ≤ factorialBlockStart k j₂ := by
  have hmono : Monotone (factorialBlockStart k) := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    simp [factorialBlockStart]
  have hstep : factorialBlockStart k j₁ + k j₁ = factorialBlockStart k (j₁ + 1) := rfl
  rw [hstep]
  exact hmono hj

/-- The `j`-th factorial admissible block of length `k j`, defined as the image under
`Nat.factorialShift` of `[factorialBlockStart k j, factorialBlockStart k j + k j)`. -/
@[expose] def factorialBlock (k : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico (factorialBlockStart k j) (factorialBlockStart k j + k j)).image factorialShift

/-- Definitional unfolding of `Nat.factorialBlock`. -/
theorem factorialBlock_def (k : ℕ → ℕ) (j : ℕ) :
    factorialBlock k j =
      (Finset.Ico (factorialBlockStart k j) (factorialBlockStart k j + k j)).image
        factorialShift :=
  rfl

/-- The `j`-th factorial admissible block has exact cardinality `k j`. -/
theorem card_factorialBlock (k : ℕ → ℕ) (j : ℕ) : (factorialBlock k j).card = k j := by
  rw [factorialBlock_def, Finset.card_image_of_injective _ factorialShift_strictMono.injective,
    Nat.card_Ico]
  omega

/-- Factorial blocks are strictly ordered by block index: for `j₁ < j₂`, every element of
`factorialBlock k j₁` is strictly smaller than every element of `factorialBlock k j₂`. -/
theorem factorialBlock_lt_of_lt {k : ℕ → ℕ} {j₁ j₂ : ℕ} (hj : j₁ < j₂) {x y : ℕ}
    (hx : x ∈ factorialBlock k j₁) (hy : y ∈ factorialBlock k j₂) : x < y := by
  rw [factorialBlock_def, Finset.mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have ha_lt : a < factorialBlockStart k j₁ + k j₁ := (Finset.mem_Ico.mp ha).2
  have hb_ge : factorialBlockStart k j₂ ≤ b := (Finset.mem_Ico.mp hb).1
  have hle := factorialBlockStart_add_le (k := k) hj
  exact factorialShift_strictMono (by omega)

/-- Any finite union of factorial blocks is prime-admissible. -/
theorem isPrimeAdmissible_biUnion_factorialBlock (k : ℕ → ℕ) (s : Finset ℕ) :
    (s.biUnion (factorialBlock k)).IsPrimeAdmissible := by
  have himg : s.biUnion (factorialBlock k) =
      (s.biUnion fun j ↦
          Finset.Ico (factorialBlockStart k j) (factorialBlockStart k j + k j)).image
        factorialShift := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, factorialBlock_def]
    exact ⟨fun ⟨j, hj, a, ha, hae⟩ ↦ ⟨a, ⟨j, hj, ha⟩, hae⟩,
      fun ⟨a, ⟨j, hj, ha⟩, hae⟩ ↦ ⟨j, hj, a, ha, hae⟩⟩
  rw [himg]
  exact isPrimeAdmissible_image_factorialShift _

/-! ### 2. Weak-* Compactness and Bergelson Extraction on Shift Events -/

section Compactness

open MeasureTheory Filter Topology

private def cylSet (u : Finset ℕ) : Set (ℕ → Bool) :=
  {ω | ∀ j ∈ u, ω j = true}

private lemma measurableSet_cylSet (u : Finset ℕ) : MeasurableSet (cylSet u) := by
  have heq : cylSet u = ⋂ j ∈ u, {ω : ℕ → Bool | ω j = true} := by
    ext ω
    simp [cylSet]
  rw [heq]
  refine MeasurableSet.biInter u.countable_toSet fun j _ ↦ ?_
  exact (MeasurableSet.singleton true).preimage (measurable_pi_apply j)

private def indCylMap (u : Finset ℕ) : C(ℕ → Bool, ℝ) where
  toFun ω := ∏ j ∈ u, if ω j then (1 : ℝ) else 0
  continuous_toFun := by
    classical
    induction u using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      have ha_cont : Continuous (fun ω : ℕ → Bool ↦ if ω a = true then (1 : ℝ) else 0) :=
        (continuous_of_discreteTopology (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
          (continuous_apply a)
      exact ha_cont.mul ih

private lemma indCylMap_eq_indicator (u : Finset ℕ) :
    (indCylMap u : (ℕ → Bool) → ℝ) = (cylSet u).indicator 1 := by
  ext ω
  simp only [ContinuousMap.coe_mk, indCylMap, Set.indicator_apply, Pi.one_apply, cylSet,
    Set.mem_ofPred_eq]
  by_cases hω : ∀ j ∈ u, ω j = true
  · rw [ite_eq_left hω]
    exact Finset.prod_eq_one fun j hj ↦ by rw [ite_eq_left (hω j hj)]
  · rw [ite_eq_right hω]
    push Not at hω
    obtain ⟨j, hj, hjf⟩ := hω
    refine Finset.prod_eq_zero hj ?_
    simp [hjf]

private lemma continuous_cylMeasure (u : Finset ℕ) :
    Continuous fun μ : ProbabilityMeasure (ℕ → Bool) ↦ ((μ (cylSet u) : NNReal) : ℝ) := by
  have hcont := ProbabilityMeasure.continuous_integral_continuousMap (indCylMap u)
  refine hcont.congr fun μ ↦ ?_
  rw [indCylMap_eq_indicator, integral_indicator_one (measurableSet_cylSet u),
    ProbabilityMeasure.measureReal_eq_coe_coeFn]

private lemma cylSet_biInter (u : Finset ℕ) :
    (⋂ j ∈ (u : Set ℕ), cylSet {j}) = cylSet u := by
  ext ω
  simp [cylSet]

private lemma finset_sum_measure_apply {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (m : ι → Measure Ω) (S : Set Ω) :
    (∑ i ∈ s, m i) S = ∑ i ∈ s, m i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private noncomputable def shiftProbMeasure (H : ℕ → Finset ℕ) (A : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ n ∈ A, 0 ≤ w n)
    (hW : 0 < ∑ n ∈ A, w n) : ProbabilityMeasure (ℕ → Bool) :=
  let W : ℝ := ∑ n ∈ A, w n
  let ev : ℕ → ℕ → Bool := fun n j ↦ decide (∃ h ∈ H j, Nat.Prime (n + h))
  let μ : Measure (ℕ → Bool) :=
    ∑ n ∈ A, ENNReal.ofReal (w n / W) • Measure.dirac (ev n)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have huniv : μ Set.univ = ∑ n ∈ A, ENNReal.ofReal (w n / W) := by
      rw [finset_sum_measure_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp
    rw [huniv, ← ENNReal.ofReal_sum_of_nonneg (fun n hn ↦ div_nonneg (hw n hn) hW.le)]
    have hsum1 : ∑ n ∈ A, w n / W = 1 := by
      rw [← Finset.sum_div, div_self hW.ne']
    rw [hsum1, ENNReal.ofReal_one]
  ⟨μ, hprob⟩

private lemma shiftProbMeasure_cylSet (H : ℕ → Finset ℕ) (A : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ n ∈ A, 0 ≤ w n)
    (hW : 0 < ∑ n ∈ A, w n) (u : Finset ℕ) :
    ((shiftProbMeasure H A w hw hW (cylSet u) : NNReal) : ℝ) =
      (∑ n ∈ A, if ∀ j ∈ u, ∃ h ∈ H j, Nat.Prime (n + h) then w n else 0) /
        (∑ n ∈ A, w n) := by
  classical
  set W : ℝ := ∑ n ∈ A, w n
  let ev : ℕ → ℕ → Bool := fun n j ↦ decide (∃ h ∈ H j, Nat.Prime (n + h))
  have hmeas : ((shiftProbMeasure H A w hw hW (cylSet u) : NNReal) : ℝ) =
      ((shiftProbMeasure H A w hw hW : Measure (ℕ → Bool)) (cylSet u)).toReal := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    rfl
  rw [hmeas]
  have heval :
      (shiftProbMeasure H A w hw hW : Measure (ℕ → Bool)) (cylSet u) =
        ∑ n ∈ A, ENNReal.ofReal
          (if ∀ j ∈ u, ∃ h ∈ H j, Nat.Prime (n + h) then w n / W else 0) := by
    change (∑ n ∈ A, ENNReal.ofReal (w n / W) • Measure.dirac (ev n)) (cylSet u) = _
    rw [finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_cylSet u)]
    by_cases hcond : ∀ j ∈ u, ∃ h ∈ H j, Nat.Prime (n + h)
    · have hmem : ev n ∈ cylSet u := fun j hj ↦ decide_eq_true (hcond j hj)
      rw [ite_eq_left hcond]
      simp [hmem]
    · have hnot : ev n ∉ cylSet u := by
        intro hmem
        exact hcond fun j hj ↦ decide_eq_true_iff.mp (hmem j hj)
      rw [ite_eq_right hcond]
      simp [hnot]
  rw [heval, ← ENNReal.ofReal_sum_of_nonneg]
  · rw [ENNReal.toReal_ofReal]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> simp [W]
    · exact Finset.sum_nonneg fun n hn ↦ by
        split_ifs
        · exact div_nonneg (hw n hn) hW.le
        · exact le_rfl
  · intro n hn
    split_ifs
    · exact div_nonneg (hw n hn) hW.le
    · exact le_rfl

/-- **Positive-density block extraction via weak-* compactness and Bergelson intersectivity**:
suppose `H : ℕ → Finset ℕ` is a strictly block-ordered sequence of nonempty finite sets and there
exists `c₀ > 0` such that for every `M ≥ 1` one can find a finite nonempty set `A ⊆ [M, ∞)` and
nonnegative weights `w` on `A` with positive total weight such that each block `H j` (`j < M`) is
hit by a prime `n + h` on at least a `c₀`-fraction of the weighted set `A`. Then there exists a
strictly increasing sequence `h : ℕ → ℕ` whose every finite initial tuple `(h 0, …, h (k - 1))`
makes `n + h i` simultaneously prime for infinitely many `n : ℕ`. -/
theorem exists_strictMono_infinite_primes_of_block_density
    (H : ℕ → Finset ℕ) (hH_ne : ∀ j : ℕ, (H j).Nonempty)
    (hH_mono : ∀ j₁ j₂ : ℕ, j₁ < j₂ → ∀ x ∈ H j₁, ∀ y ∈ H j₂, x < y)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdensity : ∀ M : ℕ, 1 ≤ M → ∃ A : Finset ℕ, A.Nonempty ∧ (∀ n ∈ A, M ≤ n) ∧
      ∃ w : ℕ → ℝ, (∀ n ∈ A, 0 ≤ w n) ∧ 0 < (∑ n ∈ A, w n) ∧
        ∀ j < M, c₀ * (∑ n ∈ A, w n) ≤
          ∑ n ∈ A.filter (fun n ↦ ∃ h ∈ H j, Nat.Prime (n + h)), w n) :
    ∃ h : ℕ → ℕ, StrictMono h ∧
      ∀ k : ℕ, {n : ℕ | ∀ i : Fin k, Nat.Prime (n + h i)}.Infinite := by
  classical
  choose A hA_ne hA_ge w hw_nonneg hw_pos hA_dens using
    fun M : ℕ ↦ hdensity (max M 1) (le_max_right M 1)
  let _ := hA_ne
  let μSeq : ℕ → ProbabilityMeasure (ℕ → Bool) :=
    fun M ↦ shiftProbMeasure H (A M) (w M) (hw_nonneg M) (hw_pos M)
  obtain ⟨μ_inf, _, hclust⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := μSeq)
    (by simp)
  have hmeas_ge : ∀ j : ℕ, ENNReal.ofReal c₀ ≤ (μ_inf : Measure (ℕ → Bool)) (cylSet {j}) := by
    intro j
    let f : ProbabilityMeasure (ℕ → Bool) → ℝ := fun μ ↦ ((μ (cylSet {j}) : NNReal) : ℝ)
    have hf_cont : Continuous f := continuous_cylMeasure {j}
    have hf_closed : IsClosed (f ⁻¹' Set.Ici c₀) := isClosed_Ici.preimage hf_cont
    have hf_ev : ∀ᶠ M in atTop, μSeq M ∈ f ⁻¹' Set.Ici c₀ := by
      refine Filter.eventually_atTop.mpr ⟨j + 1, fun M hM ↦ ?_⟩
      change c₀ ≤ f (μSeq M)
      rw [show f (μSeq M) = ((μSeq M (cylSet {j}) : NNReal) : ℝ) from rfl, shiftProbMeasure_cylSet]
      have hjM : j < max M 1 := by omega
      have hfilt := hA_dens M j hjM
      have hsum_eq :
          (∑ n ∈ A M, if ∀ i ∈ ({j} : Finset ℕ), ∃ h ∈ H i, Nat.Prime (n + h) then w M n else 0) =
            ∑ n ∈ (A M).filter (fun n ↦ ∃ h ∈ H j, Nat.Prime (n + h)), w M n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp
      rw [hsum_eq, le_div_iff₀ (hw_pos M)]
      exact hfilt
    have hμ_mem : μ_inf ∈ f ⁻¹' Set.Ici c₀ := by
      by_contra hnot
      have hfreq_not : ∃ᶠ M in atTop, μSeq M ∉ f ⁻¹' Set.Ici c₀ :=
        hclust.frequently (hf_closed.isOpen_compl.eventually_mem hnot)
      exact hfreq_not (hf_ev.mono fun _ h ↦ not_not.mpr h)
    have hc₀_le : c₀ ≤ ((μ_inf (cylSet {j}) : NNReal) : ℝ) := hμ_mem
    have hreal : ENNReal.ofReal c₀ ≤ ENNReal.ofReal ((μ_inf (cylSet {j}) : NNReal) : ℝ) :=
      ENNReal.ofReal_le_ofReal hc₀_le
    rw [ENNReal.ofReal_coe_nnreal, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hreal
    exact hreal
  have hr₀ : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₀).ne'
  obtain ⟨t, ht_inf, ht_inter⟩ :=
    _root_.bergelson' (μ := (μ_inf : Measure (ℕ → Bool)))
      (s := fun j ↦ cylSet {j}) (fun j ↦ measurableSet_cylSet {j}) hr₀ hmeas_ge
  let idx : ℕ → ℕ := Nat.nth (· ∈ t)
  have hidx_mono : StrictMono idx := Nat.nth_strictMono ht_inf
  have hidx_mem : ∀ a : ℕ, idx a ∈ t := Nat.nth_mem_of_infinite ht_inf
  have hblock_hit : ∀ r N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      ∀ a : Fin r, ∃ h ∈ H (idx a), Nat.Prime (n + h) := by
    intro r N₀
    let u : Finset ℕ := (Finset.range r).image idx
    have hu_sub : (u : Set ℕ) ⊆ t := by
      intro j hj
      rw [Finset.mem_coe, Finset.mem_image] at hj
      obtain ⟨a, _, rfl⟩ := hj
      exact hidx_mem a
    have hpos_meas : 0 < (μ_inf : Measure (ℕ → Bool)) (cylSet u) := by
      rw [← cylSet_biInter]
      exact ht_inter hu_sub u.finite_toSet
    have hpos_real : 0 < ((μ_inf (cylSet u) : NNReal) : ℝ) := by
      rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
      exact ENNReal.toReal_pos hpos_meas.ne' (measure_ne_top _ _)
    let g : ProbabilityMeasure (ℕ → Bool) → ℝ := fun μ ↦ ((μ (cylSet u) : NNReal) : ℝ)
    have hg_open : IsOpen (g ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage (continuous_cylMeasure u)
    have hfreq : ∃ᶠ M in atTop, μSeq M ∈ g ⁻¹' Set.Ioi 0 :=
      hclust.frequently (hg_open.eventually_mem hpos_real)
    obtain ⟨M, hMN₀, hMg⟩ := (Filter.frequently_atTop.mp hfreq) N₀
    have hMg_pos : 0 < ((μSeq M (cylSet u) : NNReal) : ℝ) := hMg
    rw [shiftProbMeasure_cylSet] at hMg_pos
    have hnum_pos :
        0 < ∑ n ∈ A M, if ∀ j ∈ u, ∃ h ∈ H j, Nat.Prime (n + h) then w M n else 0 :=
      (div_pos_iff_of_pos_right (hw_pos M)).mp hMg_pos
    by_contra hnone
    push Not at hnone
    have hzero_sum :
        (∑ n ∈ A M, if ∀ j ∈ u, ∃ h ∈ H j, Nat.Prime (n + h) then w M n else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun n hn ↦ ?_
      have hn_ge : N₀ ≤ n := hMN₀.trans ((le_max_left M 1).trans (hA_ge M n hn))
      obtain ⟨a, ha⟩ := hnone n hn_ge
      have hnot_u : ¬ ∀ j ∈ u, ∃ h ∈ H j, Nat.Prime (n + h) := by
        intro hall
        obtain ⟨h, hh, hpr⟩ :=
          hall (idx a) (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr a.isLt, rfl⟩)
        exact ha h hh hpr
      rw [ite_eq_right hnot_u]
    exact not_le_of_gt hnum_pos hzero_sum
  let K : ℕ → Type := fun a ↦ {x : ℕ // x ∈ H (idx a)}
  let Ωh : Type := ∀ a : ℕ, K a
  let : ∀ a : ℕ, Finite (K a) := fun a ↦ (H (idx a)).finite_toSet.to_subtype
  let : ∀ a : ℕ, TopologicalSpace (K a) := fun _ ↦ ⊥
  have : ∀ a : ℕ, DiscreteTopology (K a) := fun _ ↦ ⟨rfl⟩
  let C : ℕ → Set Ωh :=
    fun r ↦ {g : Ωh | ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ∀ a : Fin r, Nat.Prime (n + (g a).1)}
  have hC_anti : ∀ r : ℕ, C (r + 1) ⊆ C r := by
    intro r g hg N₀
    obtain ⟨n, hn, hgn⟩ := hg N₀
    exact ⟨n, hn, fun a ↦ hgn a.castSucc⟩
  choose d₀ hd₀ using fun a : ℕ ↦ hH_ne (idx a)
  have hC_ne : ∀ r : ℕ, (C r).Nonempty := by
    intro r
    choose n hn hx using fun N₀ : ℕ ↦ hblock_hit r N₀
    let tup : ℕ → (∀ a : Fin r, K a) := fun N₀ a ↦ ⟨Classical.choose (hx N₀ a),
      (Classical.choose_spec (hx N₀ a)).1⟩
    obtain ⟨t₀, ht₀_inf⟩ := Finite.exists_infinite_fiber tup
    refine ⟨fun a ↦ if ha : a < r then t₀ ⟨a, ha⟩ else ⟨d₀ a, hd₀ a⟩, fun N₀ ↦ ?_⟩
    obtain ⟨N₁, hN₁_mem, hN₁_ge⟩ := (Set.infinite_coe_iff.mp ht₀_inf).exists_gt N₀
    have ht₀_eq : tup N₁ = t₀ := hN₁_mem
    refine ⟨n N₁, hN₁_ge.le.trans (hn N₁), fun a ↦ ?_⟩
    dsimp only
    rw [dite_eq_left a.isLt, ← ht₀_eq]
    exact (Classical.choose_spec (hx N₁ a)).2
  have hC_closed : ∀ r : ℕ, IsClosed (C r) := by
    intro r
    let res : Ωh → (∀ a : Fin r, K a) := fun g a ↦ g a
    have hres_cont : Continuous res := continuous_pi fun a ↦ continuous_apply (a : ℕ)
    let S : Set (∀ a : Fin r, K a) :=
      {t : ∀ a : Fin r, K a | ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ∀ a : Fin r, Nat.Prime (n + (t a).1)}
    have hC_eq : C r = res ⁻¹' S := rfl
    rw [hC_eq]
    exact (isClosed_discrete S).preimage hres_cont
  have hC_inter : (⋂ r : ℕ, C r).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hC_anti hC_ne
      (hC_closed 0).isCompact hC_closed
  obtain ⟨g_star, hg_star⟩ := hC_inter
  refine ⟨fun a ↦ (g_star a).1, ?_, fun k ↦ ?_⟩
  · intro a b hab
    exact hH_mono (idx a) (idx b) (hidx_mono hab) _ (g_star a).2 _ (g_star b).2
  · rw [Set.infinite_iff_exists_gt]
    intro N₀
    obtain ⟨n, hn, hnp⟩ := Set.mem_iInter.mp hg_star k (N₀ + 1)
    exact ⟨n, hnp, by omega⟩

end Compactness

end Nat
