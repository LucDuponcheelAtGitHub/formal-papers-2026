module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Countable Bernoulli-Rademacher Product Space and Filtration for `Spod-GT`

Infinite-product probability space `prodMeasure` (`Measure.infinitePi` over `ProdIndex m → Bool`),
two-stage adapted filtration `filtG m k ≤ filtGV m k ≤ filtH m k ≤ filtG m (k + 1)`, independent
Bernoulli indicators `vFun`, `vHatFun`, and symmetric Rademacher gradient-noise variables `radFun`
for `arXiv:2602.00791v1`.

## Main declarations

* `ProdIndex`, `ProdOmega`, `coordMeas`, `prodMeasure`: countable Bernoulli-Rademacher space.
* `vFun`, `radFun`, `vHatFun`: coordinate random variables for computation, noise, and links.
* `filtG`, `filtGV`, `filtH`: canonical nested σ-algebras supporting `SpodGTProcess`.
* `vFun_indep_filtG`, `vHatFun_indep_filtH`, `radFun_indep_filtGV`, `vHatFun_iIndepFun`,
  `integral_vFun`, `integral_radFun`, `integral_vHatFun`, `vFun_ae_one`, `vHatFun_ae_one`.

## Source correspondence

Provides the canonical probability space for `Assumptions 4.2, 4.4` and supports non-vacuity and
counterexample constructions in `ProcessBuilder`, `Witness`, and `ErrataCounterexamples`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section ProductProbabilitySpace

/-- Coordinate index `(k, kind, i, j)` for the independent Bernoulli/Rademacher product space:
`kind = 0` encodes `v_i^(k)`, `kind = 1` encodes gradient noise sign `r_i^(k)`, and `kind = 2`
encodes link indicator `v̂_{ij}^(k)`. -/
abbrev ProdIndex (m : ℕ) : Type := ℕ × Fin 3 × Fin m × Fin m

/-- Sample space of infinite Boolean sequences over `ProdIndex m`. -/
abbrev ProdOmega (m : ℕ) : Type := ProdIndex m → Bool

/-- Cast `p i ∈ (0, 1]` into `unitInterval`. -/
@[expose]
def pUnit {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (i : Fin m) : unitInterval :=
  ⟨p i, (hp0 i).le, hp1 i⟩

/-- Cast `p̂_{ij} ∈ (0, 1]` into `unitInterval`. -/
@[expose]
def pHatUnit {m : ℕ} (pHat : Fin m → Fin m → ℝ) (hp0 : ∀ i j, 0 < pHat i j)
    (hp1 : ∀ i j, pHat i j ≤ 1) (i j : Fin m) : unitInterval :=
  ⟨pHat i j, (hp0 i j).le, hp1 i j⟩

/-- Symmetric Bernoulli parameter `1 / 2` in `unitInterval`. -/
@[expose]
def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Coordinate Bernoulli measure at index `idx : ProdIndex m`. -/
@[expose]
def coordMeas {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j)
    (hpHat1 : ∀ i j, pHat i j ≤ 1) (idx : ProdIndex m) : Measure Bool :=
  match idx.2.1 with
  | ⟨0, _⟩ => ProbabilityTheory.bernoulliMeasure true false (pUnit p hp0 hp1 idx.2.2.1)
  | ⟨1, _⟩ => ProbabilityTheory.bernoulliMeasure true false halfUnit
  | ⟨2, _⟩ => ProbabilityTheory.bernoulliMeasure true false
      (pHatUnit pHat hpHat0 hpHat1 idx.2.2.1 idx.2.2.2)

lemma coordMeas_isProbabilityMeasure {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i)
    (hp1 : ∀ i, p i ≤ 1) (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j)
    (hpHat1 : ∀ i j, pHat i j ≤ 1) (idx : ProdIndex m) :
    IsProbabilityMeasure (coordMeas p hp0 hp1 pHat hpHat0 hpHat1 idx) := by
  rcases idx with ⟨k, ⟨s, hs⟩, i, j⟩
  interval_cases s <;> dsimp only [coordMeas] <;> infer_instance

private lemma infinitePi_isProbabilityMeasure {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (Measure.infinitePi ν) := inferInstance

/-- Canonical product probability measure `Measure.infinitePi` on `ProdOmega m`. -/
@[expose]
def prodMeasure {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j)
    (hpHat1 : ∀ i j, pHat i j ≤ 1) : Measure (ProdOmega m) :=
  Measure.infinitePi (coordMeas p hp0 hp1 pHat hpHat0 hpHat1)

lemma prodMeasure_def {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j)
    (hpHat1 : ∀ i j, pHat i j ≤ 1) :
    prodMeasure p hp0 hp1 pHat hpHat0 hpHat1 =
      Measure.infinitePi (coordMeas p hp0 hp1 pHat hpHat0 hpHat1) := rfl

lemma prodMeasure_isProbabilityMeasure {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i)
    (hp1 : ∀ i, p i ≤ 1) (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j)
    (hpHat1 : ∀ i j, pHat i j ≤ 1) :
    IsProbabilityMeasure (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) := by
  rw [prodMeasure_def]
  exact @infinitePi_isProbabilityMeasure (ProdIndex m) (fun _ ↦ Bool) _
    (coordMeas p hp0 hp1 pHat hpHat0 hpHat1)
    (coordMeas_isProbabilityMeasure p hp0 hp1 pHat hpHat0 hpHat1)

/-- Gradient computation Bernoulli `{0, 1}` indicator `v_i^(k)`. -/
@[expose]
def vFun {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i : Fin m) : ℝ :=
  if ω (k, 0, i, i) then 1 else 0

/-- Symmetric `±1` Rademacher random variable driving stochastic mini-batch gradient noise. -/
@[expose]
def radFun {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i : Fin m) : ℝ :=
  if ω (k, 1, i, i) then 1 else -1

/-- Link communication Bernoulli `{0, 1}` indicator `v̂_{ij}^(k)`. -/
@[expose]
def vHatFun {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i j : Fin m) : ℝ :=
  if ω (k, 2, i, j) then 1 else 0

lemma vFun_def {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i : Fin m) :
    vFun k ω i = if ω (k, 0, i, i) then 1 else 0 := rfl

lemma radFun_def {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i : Fin m) :
    radFun k ω i = if ω (k, 1, i, i) then 1 else -1 := rfl

lemma vHatFun_def {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i j : Fin m) :
    vHatFun k ω i j = if ω (k, 2, i, j) then 1 else 0 := rfl

lemma vFun_zero_or_one {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i : Fin m) :
    vFun k ω i = 0 ∨ vFun k ω i = 1 := by
  rw [vFun_def]; cases ω (k, 0, i, i) <;> simp

lemma vFun_bdd {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i : Fin m) :
    0 ≤ vFun k ω i ∧ vFun k ω i ≤ 1 := by
  rcases vFun_zero_or_one k ω i with h | h <;> simp [h]

lemma radFun_sq {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i : Fin m) : radFun k ω i ^ 2 = 1 := by
  rw [radFun_def]; cases ω (k, 1, i, i) <;> norm_num

lemma radFun_abs {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i : Fin m) : |radFun k ω i| = 1 := by
  rw [radFun_def]; cases ω (k, 1, i, i) <;> norm_num

lemma vHatFun_zero_or_one {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i j : Fin m) :
    vHatFun k ω i j = 0 ∨ vHatFun k ω i j = 1 := by
  rw [vHatFun_def]; cases ω (k, 2, i, j) <;> simp

lemma vHatFun_bdd {m : ℕ} (k : ℕ) (ω : ProdOmega m) (i j : Fin m) :
    0 ≤ vHatFun k ω i j ∧ vHatFun k ω i j ≤ 1 := by
  rcases vHatFun_zero_or_one k ω i j with h | h <;> simp [h]

/-- Coordinate block supporting `𝒢_k`. -/
@[expose]
def blockG (m k : ℕ) : Set (ProdIndex m) := {idx | idx.1 < k}

/-- Coordinate block supporting `𝒢V_k`. -/
@[expose]
def blockGV (m k : ℕ) : Set (ProdIndex m) := {idx | idx.1 < k ∨ idx.1 = k ∧ idx.2.1 = 0}

/-- Coordinate block supporting `ℋ_k`. -/
@[expose]
def blockH (m k : ℕ) : Set (ProdIndex m) :=
  {idx | idx.1 < k ∨ idx.1 = k ∧ (idx.2.1 = 0 ∨ idx.2.1 = 1)}

/-- Sub-σ-algebra `𝒢_k` generated by steps strictly before `k`. -/
@[expose, implicit_reducible]
def filtG (m k : ℕ) : MeasurableSpace (ProdOmega m) :=
  TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) (blockG m k)

/-- Sub-σ-algebra `𝒢V_k` adjoining iteration-`k` computation indicators `v^(k)`. -/
@[expose, implicit_reducible]
def filtGV (m k : ℕ) : MeasurableSpace (ProdOmega m) :=
  TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) (blockGV m k)

/-- Sub-σ-algebra `ℋ_k` adjoining iteration-`k` mini-batch noise variables. -/
@[expose, implicit_reducible]
def filtH (m k : ℕ) : MeasurableSpace (ProdOmega m) :=
  TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) (blockH m k)

lemma filtG_le_filtGV (m k : ℕ) : filtG m k ≤ filtGV m k :=
  TauCeti.Probability.blockSigma_mono fun _ h ↦ Or.inl h

lemma filtGV_le_filtH (m k : ℕ) : filtGV m k ≤ filtH m k :=
  TauCeti.Probability.blockSigma_mono <| fun _ h ↦ by
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩

lemma filtH_le_filtG_succ (m k : ℕ) : filtH m k ≤ filtG m (k + 1) :=
  TauCeti.Probability.blockSigma_mono <| fun idx h ↦ by
    rcases h with h | ⟨h1, _⟩ <;> dsimp only [blockG, Set.mem_ofPred_eq] at * <;> omega

lemma filtH_le (m k : ℕ) : filtH m k ≤ (inferInstance : MeasurableSpace (ProdOmega m)) :=
  TauCeti.Probability.blockSigma_le _ fun _ _ ↦ measurable_pi_apply _

lemma filtGV_le (m k : ℕ) : filtGV m k ≤ (inferInstance : MeasurableSpace (ProdOmega m)) :=
  (filtGV_le_filtH m k).trans (filtH_le m k)

lemma filtG_le (m k : ℕ) : filtG m k ≤ (inferInstance : MeasurableSpace (ProdOmega m)) :=
  (filtG_le_filtGV m k).trans (filtGV_le m k)

lemma vFun_stronglyMeasurable_filtGV {m : ℕ} (k : ℕ) (i : Fin m) :
    StronglyMeasurable[filtGV m k] (fun ω : ProdOmega m ↦ vFun k ω i) := by
  have hfun : (fun ω : ProdOmega m ↦ vFun k ω i) =
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ fun ω : ProdOmega m ↦ ω (k, 0, i, i) := rfl
  rw [hfun]
  have hm := TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun idx (ω : ProdOmega m) ↦ ω idx) (S := blockGV m k)
    (i := (k, (0 : Fin 3), i, i)) (Or.inr ⟨rfl, rfl⟩)
  exact (@Measurable.comp _ _ _ (filtGV m k) _ _ _ _ Measurable.of_discrete hm).stronglyMeasurable

lemma radFun_stronglyMeasurable_filtH {m : ℕ} (k : ℕ) (i : Fin m) :
    StronglyMeasurable[filtH m k] (fun ω : ProdOmega m ↦ radFun k ω i) := by
  have hfun : (fun ω : ProdOmega m ↦ radFun k ω i) =
      (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ fun ω : ProdOmega m ↦ ω (k, 1, i, i) := rfl
  rw [hfun]
  have hm := TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun idx (ω : ProdOmega m) ↦ ω idx) (S := blockH m k)
    (i := (k, (1 : Fin 3), i, i)) (Or.inr ⟨rfl, Or.inr rfl⟩)
  exact (@Measurable.comp _ _ _ (filtH m k) _ _ _ _ Measurable.of_discrete hm).stronglyMeasurable

lemma vHatFun_stronglyMeasurable_filtG_succ {m : ℕ} (k : ℕ) (i j : Fin m) :
    StronglyMeasurable[filtG m (k + 1)] (fun ω : ProdOmega m ↦ vHatFun k ω i j) := by
  have hfun : (fun ω : ProdOmega m ↦ vHatFun k ω i j) =
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ fun ω : ProdOmega m ↦ ω (k, 2, i, j) := rfl
  rw [hfun]
  have hm := TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun idx (ω : ProdOmega m) ↦ ω idx) (S := blockG m (k + 1))
    (i := (k, (2 : Fin 3), i, j)) (Nat.lt_succ_self k)
  exact (@Measurable.comp _ _ _ (filtG m (k + 1)) _ _ _ _
    Measurable.of_discrete hm).stronglyMeasurable

section IndependenceAndMeans

variable {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
  (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j) (hpHat1 : ∀ i j, pHat i j ≤ 1)

private lemma coord_iIndepFun :
    iIndepFun (fun idx (ω : ProdOmega m) ↦ ω idx)
      (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) := by
  have hc := coordMeas_isProbabilityMeasure p hp0 hp1 pHat hpHat0 hpHat1
  exact @TauCeti.Probability.iIndepFun_eval_infinitePi (ProdIndex m) (fun _ ↦ Bool) _
    (coordMeas p hp0 hp1 pHat hpHat0 hpHat1) hc

lemma vFun_indep_filtG (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ProdOmega m ↦ vFun k ω) inferInstance) (filtG m k)
      (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) := by
  let T : Set (ProdIndex m) := {idx | idx.1 = k ∧ idx.2.1 = 0}
  have hdisj : Disjoint T (blockG m k) := by
    rw [Set.disjoint_left]
    intro idx hT hG
    dsimp only [T, blockG, Set.mem_ofPred_eq] at hT hG
    omega
  have hind : Indep (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T)
      (filtG m k) (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) :=
    TauCeti.Probability.indep_blockSigma_of_disjoint
      (coord_iIndepFun p hp0 hp1 pHat hpHat0 hpHat1) (fun idx ↦ measurable_pi_apply idx) hdisj
  have hcomp : ∀ i : Fin m,
      Measurable[TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T]
        (fun ω : ProdOmega m ↦ vFun k ω i) := fun i ↦ by
    have hfun : (fun ω : ProdOmega m ↦ vFun k ω i) =
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ fun ω : ProdOmega m ↦ ω (k, 0, i, i) := rfl
    rw [hfun]
    have hmem : ((k, (0 : Fin 3), i, i) : ProdIndex m) ∈ T := ⟨rfl, rfl⟩
    exact @Measurable.comp _ _ _
      (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T) _ _ _ _
      Measurable.of_discrete
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun idx (ω : ProdOmega m) ↦ ω idx) (S := T) (i := (k, 0, i, i)) hmem)
  have hm : @Measurable (ProdOmega m) (Fin m → ℝ)
      (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T) inferInstance
      (fun ω ↦ vFun k ω) :=
    (@measurable_pi_iff (ProdOmega m) (Fin m) (fun _ ↦ ℝ)
      (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T) _ _).mpr hcomp
  exact indep_of_indep_of_le_left hind hm.comap_le

lemma vHatFun_indep_filtH (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ProdOmega m ↦ vHatFun k ω) inferInstance) (filtH m k)
      (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) := by
  let T : Set (ProdIndex m) := {idx | idx.1 = k ∧ idx.2.1 = 2}
  have hdisj : Disjoint T (blockH m k) := by
    rw [Set.disjoint_left]
    intro idx hT hH
    rcases idx with ⟨a, ⟨s, hs⟩, _⟩
    dsimp only [T, blockH, Set.mem_ofPred_eq] at hT hH
    rcases hH with h1 | ⟨_, h2 | h2⟩
    · omega
    · have : (2 : Fin 3) = 0 := hT.2.symm.trans h2
      omega
    · have : (2 : Fin 3) = 1 := hT.2.symm.trans h2
      omega
  have hind : Indep (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T)
      (filtH m k) (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) :=
    TauCeti.Probability.indep_blockSigma_of_disjoint
      (coord_iIndepFun p hp0 hp1 pHat hpHat0 hpHat1) (fun idx ↦ measurable_pi_apply idx) hdisj
  have hcomp : ∀ i j : Fin m,
      Measurable[TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T]
        (fun ω : ProdOmega m ↦ vHatFun k ω i j) := fun i j ↦ by
    have hfun : (fun ω : ProdOmega m ↦ vHatFun k ω i j) =
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘
          fun ω : ProdOmega m ↦ ω (k, 2, i, j) := rfl
    rw [hfun]
    have hmem : ((k, (2 : Fin 3), i, j) : ProdIndex m) ∈ T := ⟨rfl, rfl⟩
    exact @Measurable.comp _ _ _
      (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T) _ _ _ _
      Measurable.of_discrete
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun idx (ω : ProdOmega m) ↦ ω idx) (S := T) (i := (k, 2, i, j)) hmem)
  have hm : @Measurable (ProdOmega m) (Fin m → Fin m → ℝ)
      (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T) inferInstance
      (fun ω ↦ vHatFun k ω) :=
    (@measurable_pi_iff (ProdOmega m) (Fin m) (fun _ ↦ Fin m → ℝ)
      (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T) _ _).mpr fun i ↦
      (@measurable_pi_iff (ProdOmega m) (Fin m) (fun _ ↦ ℝ)
        (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T) _ _).mpr
        fun j ↦ hcomp i j
  exact indep_of_indep_of_le_left hind hm.comap_le

lemma radFun_indep_filtGV (k : ℕ) (i : Fin m) :
    Indep (MeasurableSpace.comap (fun ω : ProdOmega m ↦ radFun k ω i) inferInstance) (filtGV m k)
      (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) := by
  let T : Set (ProdIndex m) := {(k, 1, i, i)}
  have hdisj : Disjoint T (blockGV m k) := by
    rw [Set.disjoint_left]
    rintro idx rfl hG
    rcases hG with h1 | ⟨_, h2⟩
    · exact Nat.lt_irrefl _ h1
    · change (1 : Fin 3) = 0 at h2
      omega
  have hind : Indep (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T)
      (filtGV m k) (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) :=
    TauCeti.Probability.indep_blockSigma_of_disjoint
      (coord_iIndepFun p hp0 hp1 pHat hpHat0 hpHat1) (fun idx ↦ measurable_pi_apply idx) hdisj
  have hm : @Measurable (ProdOmega m) ℝ
      (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T) inferInstance
      (fun ω ↦ radFun k ω i) := by
    have hfun : (fun ω : ProdOmega m ↦ radFun k ω i) =
        (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ fun ω : ProdOmega m ↦ ω (k, 1, i, i) := rfl
    rw [hfun]
    have hmem : ((k, (1 : Fin 3), i, i) : ProdIndex m) ∈ T := rfl
    exact @Measurable.comp _ _ _
      (TauCeti.Probability.blockSigma (fun idx (ω : ProdOmega m) ↦ ω idx) T) _ _ _ _
      Measurable.of_discrete
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun idx (ω : ProdOmega m) ↦ ω idx) (S := T) (i := (k, 1, i, i)) hmem)
  exact indep_of_indep_of_le_left hind hm.comap_le

lemma vHatFun_iIndepFun (k : ℕ) :
    iIndepFun (fun e : Fin m × Fin m ↦ fun ω : ProdOmega m ↦ vHatFun k ω e.1 e.2)
      (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) := by
  let f : Fin m × Fin m → ProdIndex m := fun e ↦ (k, 2, e.1, e.2)
  have hf : Function.Injective f := by
    intro e₁ e₂ h
    have h' := Prod.mk.inj h
    have h2 := Prod.mk.inj h'.2
    have h3 := Prod.mk.inj h2.2
    exact Prod.ext h3.1 h3.2
  have hpre := (coord_iIndepFun p hp0 hp1 pHat hpHat0 hpHat1).precomp hf
  exact hpre.comp (fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)

lemma radFun_iIndepFun :
    iIndepFun (fun e : ℕ × Fin m ↦ fun ω : ProdOmega m ↦ radFun e.1 ω e.2)
      (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) := by
  let f : ℕ × Fin m → ProdIndex m := fun e ↦ (e.1, 1, e.2, e.2)
  have hf : Function.Injective f := by
    intro e₁ e₂ h
    have h' := Prod.mk.inj h
    have h2 := Prod.mk.inj h'.2
    have h3 := Prod.mk.inj h2.2
    exact Prod.ext h'.1 h3.1
  have hpre := (coord_iIndepFun p hp0 hp1 pHat hpHat0 hpHat1).precomp hf
  exact hpre.comp (fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) (fun _ ↦ Measurable.of_discrete)

private lemma integral_bool_coord (idx : ProdIndex m) (f : Bool → ℝ) :
    ∫ ω, f (ω idx) ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) =
      ∫ b, f b ∂(coordMeas p hp0 hp1 pHat hpHat0 hpHat1 idx) := by
  have hc := coordMeas_isProbabilityMeasure p hp0 hp1 pHat hpHat0 hpHat1
  have hmap : (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1).map (fun ω : ProdOmega m ↦ ω idx) =
      coordMeas p hp0 hp1 pHat hpHat0 hpHat1 idx := by
    rw [prodMeasure_def]
    exact @MeasureTheory.Measure.infinitePi_map_eval (ProdIndex m) (fun _ ↦ Bool) _
      (coordMeas p hp0 hp1 pHat hpHat0 hpHat1) hc idx
  rw [← hmap, integral_map (measurable_pi_apply idx).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]

lemma integral_vFun (k : ℕ) (i : Fin m) :
    ∫ ω, vFun k ω i ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) = p i := by
  have h := integral_bool_coord p hp0 hp1 pHat hpHat0 hpHat1 (k, 0, i, i)
    (fun b : Bool ↦ if b then (1 : ℝ) else 0)
  change ∫ ω, vFun k ω i ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) =
    ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂(ProbabilityTheory.bernoulliMeasure true false
      (pUnit p hp0 hp1 i)) at h
  rw [h, ProbabilityTheory.integral_bernoulliMeasure]
  simp [pUnit]

lemma integral_radFun (k : ℕ) (i : Fin m) :
    ∫ ω, radFun k ω i ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) = 0 := by
  have h := integral_bool_coord p hp0 hp1 pHat hpHat0 hpHat1 (k, 1, i, i)
    (fun b : Bool ↦ if b then (1 : ℝ) else -1)
  change ∫ ω, radFun k ω i ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) =
    ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂(ProbabilityTheory.bernoulliMeasure true false
      halfUnit) at h
  rw [h, ProbabilityTheory.integral_bernoulliMeasure]
  simp [halfUnit]; norm_num

lemma integral_vHatFun (k : ℕ) (i j : Fin m) :
    ∫ ω, vHatFun k ω i j ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) = pHat i j := by
  have h := integral_bool_coord p hp0 hp1 pHat hpHat0 hpHat1 (k, 2, i, j)
    (fun b : Bool ↦ if b then (1 : ℝ) else 0)
  change ∫ ω, vHatFun k ω i j ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) =
    ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂(ProbabilityTheory.bernoulliMeasure true false
      (pHatUnit pHat hpHat0 hpHat1 i j)) at h
  rw [h, ProbabilityTheory.integral_bernoulliMeasure]
  simp [pHatUnit]

lemma vFun_ae_one (k : ℕ) {i : Fin m} (hp : p i = 1) :
    ∀ᵐ ω ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1), vFun k ω i = 1 := by
  have _ := prodMeasure_isProbabilityMeasure p hp0 hp1 pHat hpHat0 hpHat1
  have hm : Integrable (fun ω ↦ 1 - vFun k ω i) (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) :=
    (integrable_const _).sub (Integrable.of_mem_Icc 0 1
      ((vFun_stronglyMeasurable_filtGV k i).mono (filtGV_le m k)).aemeasurable
      (Eventually.of_forall fun ω ↦ vFun_bdd k ω i))
  have h0 : ∫ ω, 1 - vFun k ω i ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) = 0 := by
    rw [integral_sub (integrable_const _) (Integrable.of_mem_Icc 0 1
      ((vFun_stronglyMeasurable_filtGV k i).mono (filtGV_le m k)).aemeasurable
      (Eventually.of_forall fun ω ↦ vFun_bdd k ω i)),
      integral_const, probReal_univ, one_smul, integral_vFun, hp, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (vFun_bdd k ω i).2) hm).mp h0
  filter_upwards [hae] with ω hω
  exact (sub_eq_zero.mp hω).symm

lemma vHatFun_ae_one (k : ℕ) {i j : Fin m} (hp : pHat i j = 1) :
    ∀ᵐ ω ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1), vHatFun k ω i j = 1 := by
  have _ := prodMeasure_isProbabilityMeasure p hp0 hp1 pHat hpHat0 hpHat1
  have hm : Integrable (fun ω ↦ 1 - vHatFun k ω i j)
      (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) :=
    (integrable_const _).sub (Integrable.of_mem_Icc 0 1
      ((vHatFun_stronglyMeasurable_filtG_succ k i j).mono (filtG_le m (k + 1))).aemeasurable
      (Eventually.of_forall fun ω ↦ vHatFun_bdd k ω i j))
  have h0 : ∫ ω, 1 - vHatFun k ω i j ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) = 0 := by
    rw [integral_sub (integrable_const _) (Integrable.of_mem_Icc 0 1
      ((vHatFun_stronglyMeasurable_filtG_succ k i j).mono (filtG_le m (k + 1))).aemeasurable
      (Eventually.of_forall fun ω ↦ vHatFun_bdd k ω i j)),
      integral_const, probReal_univ, one_smul, integral_vHatFun, hp, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (vHatFun_bdd k ω i j).2) hm).mp h0
  filter_upwards [hae] with ω hω
  exact (sub_eq_zero.mp hω).symm

end IndependenceAndMeans

end ProductProbabilitySpace

end

end Papers.arxiv_2602_00791
