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

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.MeasureTheory.MeasurableSpace.UniversallyMeasurable
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Probability.BorelCantelli

/-!
# Random Subsets of `ℕ_{≥ 1}`, Bounded-Overlap Borel–Cantelli, and Finite Sumset Configurations

This module formalizes the random-subset probability model, event hierarchy, invariance under
finite modifications, analytic/universal measurability, the bounded-overlap second Borel–Cantelli
lemma (`lem_BC`), and the exact criterion for finite configurations `B + F` (`thm_finite`) from
Section 12 (`sections/integers_B.tex`) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`):

* **Bernoulli product model (`ProbabilityTheory.bernoulliProdMeasure`, `randPosSet`)**: given
  `p : ℕ → unitInterval`, `bernoulliProdMeasure p` is the infinite product of Bernoulli measures
  on `ℕ → Bool` (bridged to `Measure.infinitePi` and `Measure.infinitePiNat`), and
  `randPosSet ω = {n ∈ posNatSet | ω n = true}` realizes the independent random subset
  `A ⊆ ℕ_{≥ 1}` with `P(n ∈ A) = p_n` for `n ≥ 1` and `p_m = 0` for integers `m ≤ 0`.
* **Weights, series, and sumset events**: integer weights `weightInt p U x = ∏_{u ∈ U} p_{x + u}`,
  series `seriesInt p F = ∑_{n ∈ ℤ} w_F(n) ∈ ℝ≥0∞`, sumset predicates `HasPosSumset`,
  `HasPosOplus` (via `Set.restrictedAdd`), `HasPosPlus`, `HasPosFiniteShift`, `HasPosCardShift`,
  `HasAllPosCardShift`, `IsPosNatThick` (bridged to `Set.IsAddThickSet`), invariance under finite
  modifications of `A`, and Lusin universal/null measurability of the corresponding events in
  `ℕ → Bool`.
* **Bounded-overlap second Borel–Cantelli (`lem_BC`)**: for any countable family `(K_x)_{x ∈ ι}`
  of finite subsets of `ℤ` where each `K_x` meets at most `M` other sets `K_{x'}` (`x' ≠ x`),
  divergence of `∑_x P(K_x ⊆ A)` implies that almost surely `K_x ⊆ A` for infinitely many `x`,
  proved via a greedy `(M + 1)`-coloring into pairwise disjoint independent classes.
* **Finite configurations (`thm_finite`)**: for every finite nonempty `F ⊆ ℤ`,
  `P_p(E_F) ∈ {0, 1}` with `P_p(E_F) = 1 ↔ S_F = ∞`, together with the derived criteria for
  `E_k`, `E_{<ω}`, and almost-sure thickness of `A`.

## Main declarations

* `Papers.arxiv_2610_39637.randPosSet`, `Papers.arxiv_2610_39637.probNat`,
  `Papers.arxiv_2610_39637.probInt`, `Papers.arxiv_2610_39637.weightInt`,
  `Papers.arxiv_2610_39637.weightPos`, `Papers.arxiv_2610_39637.seriesInt`: random subset
  carrier, integer-extended probabilities, product weights `w_U(x)`, and series `S_F`.
* `Papers.arxiv_2610_39637.HasPosSumset`, `Papers.arxiv_2610_39637.HasPosOplus`,
  `Papers.arxiv_2610_39637.HasPosPlus`, `Papers.arxiv_2610_39637.HasPosFiniteShift`,
  `Papers.arxiv_2610_39637.HasPosCardShift`, `Papers.arxiv_2610_39637.HasAllPosCardShift`,
  `Papers.arxiv_2610_39637.IsPosNatThick`: configuration predicates and canonical bridges.
* `Papers.arxiv_2610_39637.eventBC`, `Papers.arxiv_2610_39637.eventOplus`,
  `Papers.arxiv_2610_39637.eventPlus`, `Papers.arxiv_2610_39637.eventFiniteShift`,
  `Papers.arxiv_2610_39637.eventCardShift`, `Papers.arxiv_2610_39637.eventAllCardShift`,
  `Papers.arxiv_2610_39637.eventThick`: measurable and analytic events in `ℕ → Bool`.
* `Papers.arxiv_2610_39637.lem_BC`: bounded-overlap second Borel–Cantelli lemma on `Finset ℤ`.
* `Papers.arxiv_2610_39637.thm_finite`, `Papers.arxiv_2610_39637.thm_finite_card`,
  `Papers.arxiv_2610_39637.thm_finite_all`, `Papers.arxiv_2610_39637.thm_finite_thick`:
  exact `0`–`1` criteria for `E_F`, `E_k`, `E_{<ω}`, and thickness.

## Source correspondence

* `sections/integers_B.tex`:
  * Lines 532–535, 575–598: random subset model, `w_U(x)`, `S_F`, events `E_{BC}`, `E_⊕`, `E_+`,
    `E_F`, `E_k`, `E_{<ω}`, analyticity/universal measurability, and invariance under finite
    modifications.
  * `\label{IB:thm:finite}` (lines 627–634, 744–754): `thm_finite`, `thm_finite_card`,
    `thm_finite_all`, `thm_finite_thick`.
  * `\label{IB:lem:BC}` (lines 724–738): `lem_BC`, `lem_BC_nat`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Bernoulli Product Model, Integer Weights, and Cylinders -/

section ModelAndWeights

/-- Bridge between `ProbabilityTheory.bernoulliProdMeasure p` on `ℕ → Bool` and the countable
product `Measure.infinitePi` of coordinate Bernoulli measures. -/
theorem bernoulliProdMeasure_eq_infinitePi (p : ℕ → unitInterval) :
    bernoulliProdMeasure p =
      Measure.infinitePi fun n : ℕ ↦ bernoulliMeasure true false (p n) :=
  bernoulliProdMeasure_def p

/-- The random subset `A = {n ∈ ℕ_{≥ 1} | ω n = true}` of `posNatSet` associated to an outcome
`ω : ℕ → Bool`. -/
def randPosSet (ω : ℕ → Bool) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ω n = true}

lemma randPosSet_def (ω : ℕ → Bool) :
    randPosSet ω = {n : ℕ | 1 ≤ n ∧ ω n = true} := by
  rfl

@[simp, grind =]
lemma mem_randPosSet_iff {ω : ℕ → Bool} {n : ℕ} :
    n ∈ randPosSet ω ↔ 1 ≤ n ∧ ω n = true := by
  rfl

/-- Every outcome `randPosSet ω` is contained in `posNatSet` (`ℕ_{≥ 1}`). -/
theorem randPosSet_subset_posNatSet (ω : ℕ → Bool) : randPosSet ω ⊆ posNatSet :=
  fun _ hn ↦ hn.1

lemma zero_notMem_randPosSet (ω : ℕ → Bool) : 0 ∉ randPosSet ω := by
  simp [randPosSet]

/-- For every `n ∈ posNatSet`, the event `{ω | n ∈ randPosSet ω}` has probability `p n`. -/
theorem bernoulliProdMeasure_mem_randPosSet (p : ℕ → unitInterval) {n : ℕ} (hn : n ∈ posNatSet) :
    bernoulliProdMeasure p {ω : ℕ → Bool | n ∈ randPosSet ω} = (toNNReal (p n) : ℝ≥0∞) := by
  have h1 : 1 ≤ n := hn
  have heq : {ω : ℕ → Bool | n ∈ randPosSet ω} = {ω : ℕ → Bool | ω n = true} := by
    ext ω
    simp [h1]
  rw [heq, bernoulliProdMeasure_eval_true]

/-- Coordinate probability on `ℕ` with `p_0 = 0` and `p_n` at `n ≥ 1`, valued in `ℝ≥0∞`. -/
noncomputable def probNat (p : ℕ → unitInterval) (n : ℕ) : ℝ≥0∞ :=
  if 1 ≤ n then (toNNReal (p n) : ℝ≥0∞) else 0

lemma probNat_def (p : ℕ → unitInterval) (n : ℕ) :
    probNat p n = if 1 ≤ n then (toNNReal (p n) : ℝ≥0∞) else 0 := by
  rfl

@[simp]
lemma probNat_zero (p : ℕ → unitInterval) : probNat p 0 = 0 := by
  simp [probNat]

@[simp]
lemma probNat_of_one_le (p : ℕ → unitInterval) {n : ℕ} (hn : 1 ≤ n) :
    probNat p n = (toNNReal (p n) : ℝ≥0∞) := by
  simp [probNat, hn]

/-- Upper bound `probNat p n ≤ 1` for all `n : ℕ`. -/
theorem probNat_le_one (p : ℕ → unitInterval) (n : ℕ) : probNat p n ≤ 1 := by
  rw [probNat_def]
  split_ifs
  · exact ENNReal.coe_le_one_iff.mpr (by rw [← NNReal.coe_le_coe]; exact (p n).2.2)
  · exact bot_le

/-- Probability sequence extended to `ℤ` by `p_m = 0` for `m ≤ 0` and `p_m` for `m ≥ 1`. -/
noncomputable def probInt (p : ℕ → unitInterval) (m : ℤ) : ℝ≥0∞ :=
  if 1 ≤ m then (toNNReal (p m.toNat) : ℝ≥0∞) else 0

lemma probInt_def (p : ℕ → unitInterval) (m : ℤ) :
    probInt p m = if 1 ≤ m then (toNNReal (p m.toNat) : ℝ≥0∞) else 0 := by
  rfl

@[simp]
lemma probInt_of_nonpos (p : ℕ → unitInterval) {m : ℤ} (hm : m ≤ 0) :
    probInt p m = 0 := by
  have h : ¬ (1 ≤ m) := by omega
  simp [probInt_def, h]

@[simp]
lemma probInt_natCast (p : ℕ → unitInterval) (n : ℕ) :
    probInt p (n : ℤ) = probNat p n := by
  rw [probInt_def, probNat_def]
  by_cases hn : 1 ≤ n
  · have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    simp [hn, hn']
  · have hn' : ¬ ((1 : ℤ) ≤ (n : ℤ)) := by exact_mod_cast hn
    simp [hn, hn']

/-- Upper bound `probInt p m ≤ 1` for all `m : ℤ`. -/
theorem probInt_le_one (p : ℕ → unitInterval) (m : ℤ) : probInt p m ≤ 1 := by
  rw [probInt_def]
  split_ifs
  · exact ENNReal.coe_le_one_iff.mpr (by rw [← NNReal.coe_le_coe]; exact (p m.toNat).2.2)
  · exact bot_le

/-- Product weight `w_U(x) = ∏_{u ∈ U} p_{x + u}` for a finite subset `U ⊆ ℤ` and shift `x ∈ ℤ`. -/
noncomputable def weightInt (p : ℕ → unitInterval) (U : Finset ℤ) (x : ℤ) : ℝ≥0∞ :=
  ∏ u ∈ U, probInt p (x + u)

lemma weightInt_def (p : ℕ → unitInterval) (U : Finset ℤ) (x : ℤ) :
    weightInt p U x = ∏ u ∈ U, probInt p (x + u) := by
  rfl

@[simp]
lemma weightInt_empty (p : ℕ → unitInterval) (x : ℤ) : weightInt p ∅ x = 1 := by
  simp [weightInt]

@[simp]
lemma weightInt_singleton (p : ℕ → unitInterval) (u x : ℤ) :
    weightInt p {u} x = probInt p (x + u) := by
  simp [weightInt]

/-- Upper bound `weightInt p U x ≤ 1`. -/
theorem weightInt_le_one (p : ℕ → unitInterval) (U : Finset ℤ) (x : ℤ) :
    weightInt p U x ≤ 1 :=
  Finset.prod_le_one fun u _ ↦ probInt_le_one p (x + u)

/-- Product weight `w_U(x) = ∏_{u ∈ U} p_{x + u}` for `U : Finset ℕ` and `x : ℕ`. -/
noncomputable def weightPos (p : ℕ → unitInterval) (U : Finset ℕ) (x : ℕ) : ℝ≥0∞ :=
  ∏ u ∈ U, probNat p (x + u)

lemma weightPos_def (p : ℕ → unitInterval) (U : Finset ℕ) (x : ℕ) :
    weightPos p U x = ∏ u ∈ U, probNat p (x + u) := by
  rfl

@[simp]
lemma weightPos_empty (p : ℕ → unitInterval) (x : ℕ) : weightPos p ∅ x = 1 := by
  simp [weightPos]

@[simp]
lemma weightPos_singleton (p : ℕ → unitInterval) (u x : ℕ) :
    weightPos p {u} x = probNat p (x + u) := by
  simp [weightPos]

/-- `weightPos` agrees with `weightInt` on the cast of `U : Finset ℕ` to `Finset ℤ`. -/
theorem weightPos_eq_weightInt (p : ℕ → unitInterval) (U : Finset ℕ) (x : ℕ) :
    weightPos p U x = weightInt p (U.map Nat.castEmbedding) (x : ℤ) := by
  rw [weightPos_def, weightInt_def, Finset.prod_map]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [Nat.castEmbedding_apply, ← Nat.cast_add, probInt_natCast]

/-- When `1 ≤ x`, every sum `x + u` (`u : ℕ`) satisfies `1 ≤ x + u`, so `weightPos p U x` is the
direct product of `(toNNReal (p (x + u)) : ℝ≥0∞)`. -/
theorem weightPos_eq_prod_of_one_le (p : ℕ → unitInterval) (U : Finset ℕ) {x : ℕ} (hx : 1 ≤ x) :
    weightPos p U x = ∏ u ∈ U, (toNNReal (p (x + u)) : ℝ≥0∞) := by
  rw [weightPos_def]
  exact Finset.prod_congr rfl fun u _ ↦ probNat_of_one_le p (by omega)

/-- Upper bound `weightPos p U x ≤ 1`. -/
theorem weightPos_le_one (p : ℕ → unitInterval) (U : Finset ℕ) (x : ℕ) :
    weightPos p U x ≤ 1 :=
  Finset.prod_le_one fun u _ ↦ probNat_le_one p (x + u)

lemma weightPos_ne_zero_iff {p : ℕ → unitInterval} {U : Finset ℕ} {x : ℕ} :
    weightPos p U x ≠ 0 ↔ ∀ u ∈ U, probNat p (x + u) ≠ 0 := by
  rw [weightPos_def, Finset.prod_ne_zero_iff]

/-- Series `S_F = ∑_{n ∈ ℤ} w_F(n) ∈ ℝ≥0∞` associated to a finite subset `F ⊆ ℤ`. -/
noncomputable def seriesInt (p : ℕ → unitInterval) (F : Finset ℤ) : ℝ≥0∞ :=
  ∑' n : ℤ, weightInt p F n

lemma seriesInt_def (p : ℕ → unitInterval) (F : Finset ℤ) :
    seriesInt p F = ∑' n : ℤ, weightInt p F n := by
  rfl

/-- Translation invariance `S_{F + r} = S_F` for every `r ∈ ℤ`. -/
theorem seriesInt_translate (p : ℕ → unitInterval) (F : Finset ℤ) (r : ℤ) :
    seriesInt p (F.image (· + r)) = seriesInt p F := by
  let e : ℤ ≃ ℤ := ⟨(· - r), (· + r), fun _ ↦ by ring, fun _ ↦ by ring⟩
  rw [seriesInt_def, seriesInt_def, ← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [weightInt_def, weightInt_def, Finset.prod_image fun a _ b _ hab ↦ by omega]
  exact Finset.prod_congr rfl fun f _ ↦ by congr 1; dsimp [e]; ring

/-- Antitonicity `S_F ≤ S_{F'}` whenever `F' ⊆ F`. -/
theorem seriesInt_anti (p : ℕ → unitInterval) {F' F : Finset ℤ} (hsub : F' ⊆ F) :
    seriesInt p F ≤ seriesInt p F' := by
  rw [seriesInt_def, seriesInt_def]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable CompleteLattice.summable
  rw [weightInt_def, weightInt_def]
  exact Finset.prod_le_prod_of_subset_of_le_one hsub fun u _ _ ↦ probInt_le_one p (n + u)

/-- Series `S_F` for a finite subset `F : Finset ℕ` viewed in `ℤ`. -/
noncomputable def seriesNat (p : ℕ → unitInterval) (F : Finset ℕ) : ℝ≥0∞ :=
  seriesInt p (F.map Nat.castEmbedding)

lemma seriesNat_def (p : ℕ → unitInterval) (F : Finset ℕ) :
    seriesNat p F = seriesInt p (F.map Nat.castEmbedding) := by
  rfl

/-- For any nonempty `F : Finset ℤ`, `seriesInt p F` reindexes over `m : ℕ` via
`n = m + 1 - min F`. -/
theorem seriesInt_eq_tsum_nat_shift (p : ℕ → unitInterval) {F : Finset ℤ} (hF : F.Nonempty) :
    seriesInt p F =
      ∑' m : ℕ, ∏ f ∈ F, (toNNReal (p (m + 1 + (f - F.min' hF).toNat)) : ℝ≥0∞) := by
  set c : ℤ := F.min' hF
  have hc : ∀ f ∈ F, c ≤ f := fun f hf ↦ F.min'_le f hf
  have hinj : Function.Injective fun m : ℕ ↦ (m : ℤ) + 1 - c := fun a b hab ↦ by
    dsimp only at hab
    omega
  rw [seriesInt_def, ← hinj.tsum_eq]
  · refine tsum_congr fun m ↦ ?_
    rw [weightInt_def]
    refine Finset.prod_congr rfl fun f hf ↦ ?_
    have hcf := hc f hf
    have hpos : 1 ≤ ((m : ℤ) + 1 - c) + f := by omega
    have heq : (((m : ℤ) + 1 - c) + f).toNat = m + 1 + (f - c).toNat := by omega
    rw [probInt_def]
    simp only [hpos, ↓reduceIte, heq]
  · intro n hn
    by_cases hnc : 1 ≤ n + c
    · exact ⟨(n + c - 1).toNat, by dsimp only; omega⟩
    · exfalso
      apply hn
      rw [weightInt_def]
      exact Finset.prod_eq_zero (F.min'_mem hF) (probInt_of_nonpos p (by omega))

/-- Cylinder event `{ω | K ⊆ A}` for a finite subset `K : Finset ℕ`. -/
def cylNat (K : Finset ℕ) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | (K : Set ℕ) ⊆ randPosSet ω}

lemma cylNat_def (K : Finset ℕ) :
    cylNat K = {ω : ℕ → Bool | (K : Set ℕ) ⊆ randPosSet ω} := by
  rfl

@[simp, grind =]
lemma mem_cylNat_iff {ω : ℕ → Bool} {K : Finset ℕ} :
    ω ∈ cylNat K ↔ ∀ k ∈ K, k ∈ randPosSet ω := by
  rfl

/-- Cylinder event `{ω | K ⊆ (↑) '' A}` for a finite subset `K : Finset ℤ`. -/
def cylInt (K : Finset ℤ) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | (K : Set ℤ) ⊆ ((↑) : ℕ → ℤ) '' randPosSet ω}

lemma cylInt_def (K : Finset ℤ) :
    cylInt K = {ω : ℕ → Bool | (K : Set ℤ) ⊆ ((↑) : ℕ → ℤ) '' randPosSet ω} := by
  rfl

@[simp, grind =]
lemma mem_cylInt_iff {ω : ℕ → Bool} {K : Finset ℤ} :
    ω ∈ cylInt K ↔ ∀ z ∈ K, z ∈ ((↑) : ℕ → ℤ) '' randPosSet ω := by
  rfl

private lemma mem_cast_randPosSet_iff {ω : ℕ → Bool} {z : ℤ} :
    z ∈ ((↑) : ℕ → ℤ) '' randPosSet ω ↔ 1 ≤ z ∧ ω z.toNat = true := by
  constructor
  · rintro ⟨n, ⟨hn1, hω⟩, rfl⟩
    exact ⟨by exact_mod_cast hn1, hω⟩
  · rintro ⟨hz1, hω⟩
    exact ⟨z.toNat, ⟨by omega, hω⟩, Int.toNat_of_nonneg (by omega)⟩

/-- `cylNat K` agrees with `cylInt` on the cast of `K` to `Finset ℤ`. -/
theorem cylNat_eq_cylInt (K : Finset ℕ) :
    cylNat K = cylInt (K.map Nat.castEmbedding) := by
  ext ω
  simp only [mem_cylNat_iff, mem_cylInt_iff, Finset.mem_map]
  constructor
  · rintro h _ ⟨k, hk, rfl⟩
    exact ⟨k, h k hk, rfl⟩
  · intro h k hk
    obtain ⟨m, hm, hmk⟩ := h (k : ℤ) ⟨k, hk, rfl⟩
    have hmk' : m = k := Nat.cast_injective hmk
    exact hmk' ▸ hm

/-- When every element of `K : Finset ℤ` is positive, `cylInt K` is the standard product cylinder
requiring `ω z.toNat = true` for `z ∈ K`. -/
private lemma cylInt_eq_pi_of_all_pos {K : Finset ℤ} (hK : ∀ z ∈ K, 1 ≤ z) :
    cylInt K = Set.pi (↑(K.image Int.toNat) : Set ℕ) fun _ ↦ ({true} : Set Bool) := by
  ext ω
  simp only [mem_cylInt_iff, mem_cast_randPosSet_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
    Set.mem_singleton_iff]
  constructor
  · rintro h _ ⟨z, hz, rfl⟩
    exact (h z hz).2
  · intro h z hz
    exact ⟨hK z hz, h z.toNat ⟨z, hz, rfl⟩⟩

private lemma cylInt_eq_empty_of_exists_nonpos {K : Finset ℤ} (hK : ∃ z ∈ K, z ≤ 0) :
    cylInt K = ∅ := by
  ext ω
  simp only [mem_cylInt_iff, mem_cast_randPosSet_iff, Set.mem_empty_iff_false, iff_false,
    not_forall]
  obtain ⟨z, hz, hz0⟩ := hK
  exact ⟨z, hz, fun h ↦ by omega⟩

/-- Every integer cylinder `cylInt K` is Borel measurable in `ℕ → Bool`. -/
theorem measurableSet_cylInt (K : Finset ℤ) : MeasurableSet (cylInt K) := by
  by_cases hK : ∀ z ∈ K, 1 ≤ z
  · rw [cylInt_eq_pi_of_all_pos hK]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton true
  · push Not at hK
    obtain ⟨z, hz, hz0⟩ := hK
    rw [cylInt_eq_empty_of_exists_nonpos ⟨z, hz, by omega⟩]
    exact MeasurableSet.empty

/-- Every natural cylinder `cylNat K` is Borel measurable in `ℕ → Bool`. -/
theorem measurableSet_cylNat (K : Finset ℕ) : MeasurableSet (cylNat K) := by
  rw [cylNat_eq_cylInt]
  exact measurableSet_cylInt _

/-- Exact probability formula `P_p(K ⊆ A) = ∏_{z ∈ K} p_z` for any `K : Finset ℤ`. -/
theorem measure_cylInt (p : ℕ → unitInterval) (K : Finset ℤ) :
    bernoulliProdMeasure p (cylInt K) = ∏ z ∈ K, probInt p z := by
  by_cases hK : ∀ z ∈ K, 1 ≤ z
  · rw [cylInt_eq_pi_of_all_pos hK, bernoulliProdMeasure_def]
    erw [Measure.infinitePi_pi (μ := fun n ↦ bernoulliMeasure true false (p n))
      (fun _ _ ↦ measurableSet_singleton true)]
    have hinj : Set.InjOn Int.toNat (K : Set ℤ) := by
      intro a ha b hb hab
      have ha1 := hK a ha
      have hb1 := hK b hb
      omega
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun z hz ↦ ?_
    have hz1 := hK z hz
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      probInt_def]
    simp only [hz1, ↓reduceIte]
  · push Not at hK
    obtain ⟨z, hz, hz0⟩ := hK
    rw [cylInt_eq_empty_of_exists_nonpos ⟨z, hz, by omega⟩, measure_empty]
    exact (Finset.prod_eq_zero hz (probInt_of_nonpos p (by omega))).symm

/-- Exact probability formula `P_p(K ⊆ A) = ∏_{k ∈ K} p_k` for any `K : Finset ℕ`. -/
theorem measure_cylNat (p : ℕ → unitInterval) (K : Finset ℕ) :
    bernoulliProdMeasure p (cylNat K) = ∏ k ∈ K, probNat p k := by
  rw [cylNat_eq_cylInt, measure_cylInt, Finset.prod_map]
  exact Finset.prod_congr rfl fun k _ ↦ probInt_natCast p k

/-- Probability of the translated cylinder `n + F ⊆ A` equals `weightInt p F n`. -/
theorem measure_cylInt_shift (p : ℕ → unitInterval) (F : Finset ℤ) (n : ℤ) :
    bernoulliProdMeasure p (cylInt (F.image (n + ·))) = weightInt p F n := by
  rw [measure_cylInt, Finset.prod_image fun a _ b _ hab ↦ by omega, weightInt_def]

/-- Probability of the translated cylinder `x + U ⊆ A` (`x : ℕ`, `U : Finset ℕ`) equals
`weightPos p U x`. -/
theorem measure_cylNat_shift (p : ℕ → unitInterval) (U : Finset ℕ) (x : ℕ) :
    bernoulliProdMeasure p (cylNat (U.image (x + ·))) = weightPos p U x := by
  rw [measure_cylNat, Finset.prod_image fun a _ b _ hab ↦ Nat.add_left_cancel hab, weightPos_def]

private lemma cylInt_biUnion {ι : Type*} (K : ι → Finset ℤ) (s : Finset ι) :
    (⋂ i ∈ s, cylInt (K i)) = cylInt (s.biUnion K) := by
  ext ω
  simp only [Set.mem_iInter, mem_cylInt_iff, Finset.mem_biUnion]
  exact ⟨fun h z ⟨i, hi, hz⟩ ↦ h i hi z hz, fun h i hi z hz ↦ h z ⟨i, hi, hz⟩⟩

/-- Cylinder events `cylInt (K i)` for pairwise disjoint finite sets `K i : Finset ℤ` are mutually
independent under `bernoulliProdMeasure p`. -/
theorem iIndepSet_cylInt (p : ℕ → unitInterval) {ι : Type*} (K : ι → Finset ℤ)
    (hK : Pairwise fun i j ↦ Disjoint (K i) (K j)) :
    iIndepSet (fun i ↦ cylInt (K i)) (bernoulliProdMeasure p) := by
  classical
  rw [iIndepSet_iff_meas_biInter fun i ↦ measurableSet_cylInt (K i)]
  intro s
  rw [cylInt_biUnion, measure_cylInt, Finset.prod_biUnion fun i _ j _ hij ↦ hK hij]
  exact Finset.prod_congr rfl fun i _ ↦ (measure_cylInt p (K i)).symm

/-- The events `{ω | n ∈ randPosSet ω}` (`n ∈ posNatSet`) are mutually independent under
`bernoulliProdMeasure p`. -/
theorem iIndepSet_mem_randPosSet (p : ℕ → unitInterval) :
    iIndepSet (fun n : posNatSet ↦ {ω : ℕ → Bool | (n : ℕ) ∈ randPosSet ω})
      (bernoulliProdMeasure p) := by
  have heq : (fun n : posNatSet ↦ {ω : ℕ → Bool | (n : ℕ) ∈ randPosSet ω}) =
      fun n : posNatSet ↦ cylInt {((n : ℕ) : ℤ)} := by
    ext n ω
    change (n : ℕ) ∈ randPosSet ω ↔ ω ∈ cylInt {((n : ℕ) : ℤ)}
    simp only [mem_cylInt_iff, Finset.mem_singleton, forall_eq, mem_cast_randPosSet_iff,
      mem_randPosSet_iff]
    have hn : 1 ≤ (n : ℕ) := mem_posNatSet_iff.mp n.2
    exact ⟨fun h ↦ ⟨by exact_mod_cast hn, by simpa using h.2⟩,
      fun h ↦ ⟨hn, by simpa using h.2⟩⟩
  rw [heq]
  refine iIndepSet_cylInt p _ fun i j hij ↦ Finset.disjoint_singleton.mpr fun h ↦ hij ?_
  exact Subtype.ext (Nat.cast_injective h)

end ModelAndWeights

/-! ### 2. Bounded-Overlap Second Borel–Cantelli Lemma (`lem_BC`) -/

section BoundedOverlapBorelCantelli

/-- Greedy `(M + 1)`-coloring of `ℕ` when every vertex `n` conflicts with at most `M` strictly
smaller vertices `m < n`. -/
private lemma exists_greedy_coloring (R : ℕ → ℕ → Prop) (M : ℕ)
    (hR : ∀ n : ℕ, ∃ T : Finset ℕ, T.card ≤ M ∧ ∀ m < n, R m n → m ∈ T) :
    ∃ col : ℕ → Fin (M + 1), ∀ m n : ℕ, m < n → R m n → col m ≠ col n := by
  classical
  choose T hTc hT using hR
  have key : ∀ (n : ℕ) (g : ℕ → Fin (M + 1)), ∃ c : Fin (M + 1), ∀ m < n, R m n → g m ≠ c := by
    intro n g
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Fin (M + 1))) ⊆ (T n).image g := by
      intro c _
      obtain ⟨m, hm, hRm, rfl⟩ := h c
      exact Finset.mem_image_of_mem _ (hT n m hm hRm)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hTc n))
    simp at hcard
  let col : ℕ → Fin (M + 1) := (wellFounded_lt (α := ℕ)).fix fun n ih ↦
    Classical.choose (key n fun m ↦ if h : m < n then ih m h else 0)
  refine ⟨col, fun m n hmn hRmn ↦ ?_⟩
  have heq : col n = Classical.choose (key n fun m ↦ if h : m < n then col m else 0) :=
    (wellFounded_lt (α := ℕ)).fix_eq _ n
  have hspec := Classical.choose_spec (key n fun m ↦ if h : m < n then col m else 0) m hmn hRmn
  rw [heq]
  simpa [hmn] using hspec

private lemma ae_frequently_cylInt (p : ℕ → unitInterval) (G : ℕ → Finset ℤ)
    (hG : Pairwise fun i j ↦ Disjoint (G i) (G j))
    (hsum : ∑' i : ℕ, bernoulliProdMeasure p (cylInt (G i)) = ∞) :
    ∀ᵐ ω ∂bernoulliProdMeasure p, ∃ᶠ i in atTop, ω ∈ cylInt (G i) := by
  have hlim :=
    measure_limsup_eq_one (fun i ↦ measurableSet_cylInt (G i)) (iIndepSet_cylInt p G hG) hsum
  have hm : MeasurableSet (limsup (fun i ↦ cylInt (G i)) atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_cylInt (G i)
  have hcompl : bernoulliProdMeasure p (limsup (fun i ↦ cylInt (G i)) atTop)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hm]
    exact hlim
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hcompl
  change ¬ (∃ᶠ i in atTop, ω ∈ cylInt (G i)) at hω
  rw [Set.mem_compl_iff, mem_limsup_iff_frequently_mem]
  exact hω

private lemma ae_infinite_cylInt_of_disjoint {ι : Type*} (p : ℕ → unitInterval) (s : Set ι)
    [Countable s] (K : ι → Finset ℤ)
    (hdisj : ∀ x ∈ s, ∀ x' ∈ s, x ≠ x' → Disjoint (K x) (K x'))
    (hsum : ∑' x : s, bernoulliProdMeasure p (cylInt (K x)) = ∞) :
    ∀ᵐ ω ∂bernoulliProdMeasure p, {x : ι | ω ∈ cylInt (K x)}.Infinite := by
  classical
  have hs : s.Infinite := by
    intro hfin
    have : Finite s := hfin.to_subtype
    let _ : Fintype s := Fintype.ofFinite s
    rw [tsum_fintype] at hsum
    exact ENNReal.sum_ne_top.mpr (fun x _ ↦ measure_ne_top _ _) hsum
  have : Infinite s := hs.to_subtype
  let _ : Encodable s := Encodable.ofCountable s
  let _ : Denumerable s := Denumerable.ofEncodableOfInfinite s
  let e : ℕ ≃ s := (Denumerable.eqv s).symm
  set G : ℕ → Finset ℤ := fun n ↦ K (e n)
  have hG : Pairwise fun i j ↦ Disjoint (G i) (G j) := by
    intro i j hij
    exact hdisj _ (e i).2 _ (e j).2 fun h ↦ hij (e.injective (Subtype.ext h))
  have hsumG : ∑' n : ℕ, bernoulliProdMeasure p (cylInt (G n)) = ∞ := by
    rw [← hsum, ← e.tsum_eq]
  filter_upwards [ae_frequently_cylInt p G hG hsumG] with ω hω
  have hinf : {n : ℕ | ω ∈ cylInt (G n)}.Infinite := Nat.frequently_atTop_iff_infinite.mp hω
  have hinj : Function.Injective fun n : ℕ ↦ (e n : ι) :=
    fun a b h ↦ e.injective (Subtype.ext h)
  refine (hinf.image hinj.injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hn

/-- **Bounded-overlap second Borel–Cantelli lemma (`lem_BC`)**: if `(K_x)_{x ∈ ι}` is a countable
family of finite subsets of `ℤ` such that each `K_x` meets `K_{x'}` for at most `M` indices
`x' ≠ x`, and `∑_x P_p(K_x ⊆ A) = ∞`, then almost surely `K_x ⊆ A` holds for infinitely many
indices `x ∈ ι`. -/
theorem lem_BC (p : ℕ → unitInterval) {ι : Type*} [Countable ι] (K : ι → Finset ℤ) (M : ℕ)
    (hM : ∀ x : ι, ∃ T : Finset ι, T.card ≤ M ∧
      ∀ x' : ι, x' ≠ x → ¬ Disjoint (K x) (K x') → x' ∈ T)
    (hsum : ∑' x : ι, bernoulliProdMeasure p (cylInt (K x)) = ∞) :
    ∀ᵐ ω ∂bernoulliProdMeasure p, {x : ι | ω ∈ cylInt (K x)}.Infinite := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let R : ℕ → ℕ → Prop := fun m n ↦ ∃ x x' : ι, e x = m ∧ e x' = n ∧ ¬ Disjoint (K x) (K x')
  have hR : ∀ n : ℕ, ∃ T : Finset ℕ, T.card ≤ M ∧ ∀ m < n, R m n → m ∈ T := by
    intro n
    by_cases hn : ∃ x' : ι, e x' = n
    · obtain ⟨x', rfl⟩ := hn
      obtain ⟨T, hTc, hT⟩ := hM x'
      refine ⟨T.image e, Finset.card_image_le.trans hTc, ?_⟩
      rintro m hm ⟨x, y, rfl, hy, hxy⟩
      have hy' : y = x' := he hy
      subst hy'
      have hne : x ≠ y := fun h ↦ by subst h; exact lt_irrefl _ hm
      exact Finset.mem_image_of_mem _ (hT x hne fun h ↦ hxy h.symm)
    · refine ⟨∅, by simp, ?_⟩
      rintro m _ ⟨x, x', _, rfl, _⟩
      exact absurd ⟨x', rfl⟩ hn
  obtain ⟨col, hcol⟩ := exists_greedy_coloring R M hR
  have hdisj : ∀ x x' : ι, x ≠ x' → col (e x) = col (e x') → Disjoint (K x) (K x') := by
    intro x x' hne hc
    by_contra hK
    rcases lt_or_gt_of_ne (he.ne hne) with h | h
    · exact hcol _ _ h ⟨x, x', rfl, rfl, hK⟩ hc
    · exact hcol _ _ h ⟨x', x, rfl, rfl, fun h' ↦ hK h'.symm⟩ hc.symm
  set f : ι → ℝ≥0∞ := fun x ↦ bernoulliProdMeasure p (cylInt (K x))
  have hsplit : ∑' x : ι, f x = ∑ c : Fin (M + 1), ∑' x : ι, {x | col (e x) = c}.indicator f x := by
    rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine tsum_congr fun x ↦ ?_
    rw [Finset.sum_eq_single (col (e x))]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  obtain ⟨c, hc⟩ : ∃ c : Fin (M + 1), ∑' x : ι, {x | col (e x) = c}.indicator f x = ∞ := by
    by_contra h
    push Not at h
    rw [hsum] at hsplit
    exact ENNReal.sum_ne_top.mpr (fun c _ ↦ h c) hsplit.symm
  rw [← _root_.tsum_subtype] at hc
  exact ae_infinite_cylInt_of_disjoint p {x : ι | col (e x) = c} K
    (fun x hx x' hx' hne ↦ hdisj x x' hne (hx.trans hx'.symm)) hc

/-- Specialization of `lem_BC` to countable families `K : ι → Finset ℕ`. -/
theorem lem_BC_nat (p : ℕ → unitInterval) {ι : Type*} [Countable ι] (K : ι → Finset ℕ) (M : ℕ)
    (hM : ∀ x : ι, ∃ T : Finset ι, T.card ≤ M ∧
      ∀ x' : ι, x' ≠ x → ¬ Disjoint (K x) (K x') → x' ∈ T)
    (hsum : ∑' x : ι, bernoulliProdMeasure p (cylNat (K x)) = ∞) :
    ∀ᵐ ω ∂bernoulliProdMeasure p, {x : ι | ω ∈ cylNat (K x)}.Infinite := by
  let KZ : ι → Finset ℤ := fun x ↦ (K x).map Nat.castEmbedding
  have hMZ : ∀ x : ι, ∃ T : Finset ι, T.card ≤ M ∧
      ∀ x' : ι, x' ≠ x → ¬ Disjoint (KZ x) (KZ x') → x' ∈ T := by
    intro x
    obtain ⟨T, hTc, hT⟩ := hM x
    refine ⟨T, hTc, fun x' hne hdisj ↦ hT x' hne ?_⟩
    rwa [Finset.disjoint_map] at hdisj
  have hsumZ : ∑' x : ι, bernoulliProdMeasure p (cylInt (KZ x)) = ∞ := by
    simpa only [KZ, ← cylNat_eq_cylInt] using hsum
  simpa only [KZ, ← cylNat_eq_cylInt] using lem_BC p KZ M hMZ hsumZ

end BoundedOverlapBorelCantelli

/-! ### 3. Sumset Events, Finite-Modification Invariance, and Universal Measurability -/

section EventsAndMeasurability

/-- Configuration `E_{BC}` on `A : Set ℕ`: there exist infinite subsets `B, C ⊆ posNatSet` with
`B + C ⊆ A`. -/
def HasPosSumset (A : Set ℕ) : Prop :=
  ∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧ B + C ⊆ A

lemma hasPosSumset_def (A : Set ℕ) :
    HasPosSumset A =
      (∃ B C : Set ℕ, B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧ B + C ⊆ A) := by
  rfl

/-- Configuration `E_⊕` on `A : Set ℕ`: there exists an infinite subset `B ⊆ posNatSet` with
`Set.restrictedAdd B B ⊆ A` (`B ⊕ B ⊆ A`). -/
def HasPosOplus (A : Set ℕ) : Prop :=
  ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ Set.restrictedAdd B B ⊆ A

lemma hasPosOplus_def (A : Set ℕ) :
    HasPosOplus A = (∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ Set.restrictedAdd B B ⊆ A) := by
  rfl

/-- Configuration `E_+` on `A : Set ℕ`: there exists an infinite subset `B ⊆ posNatSet` with
`B + B ⊆ A`. -/
def HasPosPlus (A : Set ℕ) : Prop :=
  ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ B + B ⊆ A

lemma hasPosPlus_def (A : Set ℕ) :
    HasPosPlus A = (∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ B + B ⊆ A) := by
  rfl

/-- Configuration `E_F` (`F : Finset ℤ`): there exists an infinite subset `B ⊆ posNatSet` with
`B + F ⊆ A` in `ℤ`. -/
def HasPosFiniteShift (F : Finset ℤ) (A : Set ℕ) : Prop :=
  ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
    (((↑) : ℕ → ℤ) '' B) + (F : Set ℤ) ⊆ ((↑) : ℕ → ℤ) '' A

lemma hasPosFiniteShift_def (F : Finset ℤ) (A : Set ℕ) :
    HasPosFiniteShift F A =
      (∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
        (((↑) : ℕ → ℤ) '' B) + (F : Set ℤ) ⊆ ((↑) : ℕ → ℤ) '' A) := by
  rfl

/-- For `F : Finset ℕ`, `HasPosFiniteShift (F.map Nat.castEmbedding) A` holds iff `B + F ⊆ A` in
`ℕ` for some infinite `B ⊆ posNatSet`. -/
theorem hasPosFiniteShift_cast_iff (F : Finset ℕ) (A : Set ℕ) :
    HasPosFiniteShift (F.map Nat.castEmbedding) A ↔
      ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ B + (F : Set ℕ) ⊆ A := by
  constructor
  · rintro ⟨B, hBpos, hBinf, hBF⟩
    refine ⟨B, hBpos, hBinf, ?_⟩
    rintro _ ⟨b, hb, f, hf, rfl⟩
    have hmem : ((b : ℤ) + (f : ℤ)) ∈ ((↑) : ℕ → ℤ) '' A :=
      hBF ⟨(b : ℤ), ⟨b, hb, rfl⟩, (f : ℤ), by simpa using hf, rfl⟩
    obtain ⟨a, ha, hab⟩ := hmem
    have hab' : a = b + f := by exact_mod_cast hab
    change b + f ∈ A
    rwa [← hab']
  · rintro ⟨B, hBpos, hBinf, hBF⟩
    refine ⟨B, hBpos, hBinf, ?_⟩
    rintro _ ⟨_, ⟨b, hb, rfl⟩, z, hz, rfl⟩
    simp only [Finset.coe_map, Nat.castEmbedding_apply, Set.mem_image, Finset.mem_coe] at hz
    obtain ⟨f, hf, rfl⟩ := hz
    exact ⟨b + f, hBF ⟨b, hb, f, hf, rfl⟩, Nat.cast_add b f⟩

/-- Configuration `E_k` (`k : ℕ`): there exists `F ⊆ posNatSet` with `|F| = k` and
`HasPosFiniteShift F A`. -/
def HasPosCardShift (k : ℕ) (A : Set ℕ) : Prop :=
  ∃ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet ∧ F.card = k ∧
    HasPosFiniteShift (F.map Nat.castEmbedding) A

lemma hasPosCardShift_def (k : ℕ) (A : Set ℕ) :
    HasPosCardShift k A =
      (∃ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet ∧ F.card = k ∧
        HasPosFiniteShift (F.map Nat.castEmbedding) A) := by
  rfl

@[simp]
lemma hasPosCardShift_zero (A : Set ℕ) : HasPosCardShift 0 A := by
  refine ⟨∅, by simp, rfl, ?_⟩
  rw [hasPosFiniteShift_cast_iff]
  exact ⟨posNatSet, Subset.rfl, Set.Ici_infinite 1, by simp⟩

/-- Configuration `E_{<ω} = ⋂_{k ≥ 1} E_k`: `HasPosCardShift k A` holds for every `k ≥ 1`
(equivalently for every `k : ℕ`). -/
def HasAllPosCardShift (A : Set ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → HasPosCardShift k A

lemma hasAllPosCardShift_def (A : Set ℕ) :
    HasAllPosCardShift A = (∀ k : ℕ, 1 ≤ k → HasPosCardShift k A) := by
  rfl

@[simp]
lemma hasAllPosCardShift_iff_forall (A : Set ℕ) :
    HasAllPosCardShift A ↔ ∀ k : ℕ, HasPosCardShift k A := by
  rw [hasAllPosCardShift_def]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ h k⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hasPosCardShift_zero A
  · exact h k hk

/-- Positive-integer interval thickness: `A` contains arbitrarily long intervals in `posNatSet`. -/
def IsPosNatThick (A : Set ℕ) : Prop :=
  ∀ L : ℕ, ∃ n ∈ posNatSet, ∀ h < L, n + h ∈ A

lemma isPosNatThick_def (A : Set ℕ) :
    IsPosNatThick A = (∀ L : ℕ, ∃ n ∈ posNatSet, ∀ h < L, n + h ∈ A) := by
  rfl

/-- Interval thickness `IsPosNatThick A` coincides identically with canonical additive thickness
`Set.IsAddThickSet A` on `ℕ`. -/
@[simp]
theorem isPosNatThick_iff_isAddThickSet {A : Set ℕ} :
    IsPosNatThick A ↔ Set.IsAddThickSet A := by
  rw [isPosNatThick_def, Set.isAddThickSet_iff]
  constructor
  · intro h F
    obtain ⟨n, _, hn⟩ := h (F.sup id + 1)
    refine ⟨n, fun t ht ↦ ?_⟩
    rw [add_comm]
    exact hn t (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
  · intro h L
    obtain ⟨s, hs⟩ := h (Finset.Icc 1 L)
    refine ⟨s + 1, by simp, fun h' hh' ↦ ?_⟩
    have hmem : h' + 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hs' := hs (h' + 1) hmem
    rwa [show (h' + 1) + s = s + 1 + h' by omega] at hs'

/-- Dropping `0` from infinite summands shows `HasPosSumset A` agrees with unrestricted
`ℕ`-sumset containment in `A` for every `A : Set ℕ`. -/
theorem hasPosSumset_iff_unrestricted (A : Set ℕ) :
    HasPosSumset A ↔ ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A := by
  constructor
  · rintro ⟨B, C, _, _, hB, hC, hBC⟩
    exact ⟨B, C, hB, hC, hBC⟩
  · rintro ⟨B, C, hB, hC, hBC⟩
    have hpos : ∀ S : Set ℕ, S \ {0} ⊆ posNatSet := fun S x hx ↦ by
      rw [Set.mem_sdiff, Set.mem_singleton_iff] at hx
      rw [mem_posNatSet_iff]
      have := hx.2
      omega
    refine ⟨B \ {0}, C \ {0}, hpos B, hpos C,
      hB.sdiff (finite_singleton 0), hC.sdiff (finite_singleton 0), ?_⟩
    rintro _ ⟨b, hb, c, hc, rfl⟩
    exact hBC ⟨b, hb.1, c, hc.1, rfl⟩

/-- Monotonicity of `HasPosSumset`, `HasPosOplus`, `HasPosPlus`, and `HasPosFiniteShift`. -/
theorem HasPosSumset.mono {A A' : Set ℕ} (h : HasPosSumset A) (hsub : A ⊆ A') :
    HasPosSumset A' := by
  rcases h with ⟨B, C, hB1, hC1, hB, hC, hBC⟩
  exact ⟨B, C, hB1, hC1, hB, hC, hBC.trans hsub⟩

/-- Monotonicity of `HasPosOplus`. -/
theorem HasPosOplus.mono {A A' : Set ℕ} (h : HasPosOplus A) (hsub : A ⊆ A') :
    HasPosOplus A' := by
  rcases h with ⟨B, hB1, hB, hBB⟩
  exact ⟨B, hB1, hB, hBB.trans hsub⟩

/-- Monotonicity of `HasPosPlus`. -/
theorem HasPosPlus.mono {A A' : Set ℕ} (h : HasPosPlus A) (hsub : A ⊆ A') :
    HasPosPlus A' := by
  rcases h with ⟨B, hB1, hB, hBB⟩
  exact ⟨B, hB1, hB, hBB.trans hsub⟩

/-- Monotonicity of `HasPosFiniteShift`. -/
theorem HasPosFiniteShift.mono {F : Finset ℤ} {A A' : Set ℕ} (h : HasPosFiniteShift F A)
    (hsub : A ⊆ A') : HasPosFiniteShift F A' := by
  rcases h with ⟨B, hB1, hB, hBF⟩
  exact ⟨B, hB1, hB, hBF.trans (Set.image_mono hsub)⟩

/-- Invariance of `HasPosSumset` under removing any finite set `E : Set ℕ` from `A`. -/
theorem HasPosSumset.sdiff_finite {A E : Set ℕ} (h : HasPosSumset A) (hE : E.Finite) :
    HasPosSumset (A \ E) := by
  rcases h with ⟨B, C, hBpos, hCpos, hB, hC, hBC⟩
  obtain ⟨M, hM⟩ := hE.bddAbove
  refine ⟨B \ Set.Iic M, C, fun x hx ↦ hBpos hx.1, hCpos, hB.sdiff (Set.finite_Iic M), hC, ?_⟩
  rintro _ ⟨b, hb, c, hc, rfl⟩
  refine ⟨hBC ⟨b, hb.1, c, hc, rfl⟩, fun hmemE ↦ ?_⟩
  have hle : b + c ≤ M := hM hmemE
  have hgt : M < b := not_le.mp hb.2
  omega

/-- Invariance of `HasPosOplus` under removing any finite set `E : Set ℕ` from `A`. -/
theorem HasPosOplus.sdiff_finite {A E : Set ℕ} (h : HasPosOplus A) (hE : E.Finite) :
    HasPosOplus (A \ E) := by
  rcases h with ⟨B, hBpos, hB, hBB⟩
  obtain ⟨M, hM⟩ := hE.bddAbove
  refine ⟨B \ Set.Iic M, fun x hx ↦ hBpos hx.1, hB.sdiff (Set.finite_Iic M), ?_⟩
  rintro _ ⟨b, hb, b', hb', hne, rfl⟩
  refine ⟨hBB ⟨b, hb.1, b', hb'.1, hne, rfl⟩, fun hmemE ↦ ?_⟩
  have hle : b + b' ≤ M := hM hmemE
  have hgt : M < b := not_le.mp hb.2
  omega

/-- Invariance of `HasPosPlus` under removing any finite set `E : Set ℕ` from `A`. -/
theorem HasPosPlus.sdiff_finite {A E : Set ℕ} (h : HasPosPlus A) (hE : E.Finite) :
    HasPosPlus (A \ E) := by
  rcases h with ⟨B, hBpos, hB, hBB⟩
  obtain ⟨M, hM⟩ := hE.bddAbove
  refine ⟨B \ Set.Iic M, fun x hx ↦ hBpos hx.1, hB.sdiff (Set.finite_Iic M), ?_⟩
  rintro _ ⟨b, hb, b', hb', rfl⟩
  refine ⟨hBB ⟨b, hb.1, b', hb'.1, rfl⟩, fun hmemE ↦ ?_⟩
  have hle : b + b' ≤ M := hM hmemE
  have hgt : M < b := not_le.mp hb.2
  omega

/-- Invariance of `HasPosFiniteShift F` (`F` nonempty) under removing any finite set `E : Set ℕ`. -/
theorem HasPosFiniteShift.sdiff_finite {F : Finset ℤ} (hF : F.Nonempty) {A E : Set ℕ}
    (h : HasPosFiniteShift F A) (hE : E.Finite) : HasPosFiniteShift F (A \ E) := by
  rcases h with ⟨B, hBpos, hB, hBF⟩
  obtain ⟨M, hM⟩ := hE.bddAbove
  set K : ℕ := M + (F.min' hF).natAbs
  refine ⟨B \ Set.Iic K, fun x hx ↦ hBpos hx.1, hB.sdiff (Set.finite_Iic K), ?_⟩
  rintro _ ⟨_, ⟨b, hb, rfl⟩, f, hf, rfl⟩
  obtain ⟨a, ha, hab⟩ := hBF ⟨(b : ℤ), ⟨b, hb.1, rfl⟩, f, hf, rfl⟩
  refine ⟨a, ⟨ha, fun haE ↦ ?_⟩, hab⟩
  have haM : a ≤ M := hM haE
  have hbK : K < b := not_le.mp hb.2
  have hmin : F.min' hF ≤ f := F.min'_le f hf
  change (a : ℤ) = (b : ℤ) + f at hab
  omega

/-- Event `E_{BC} ⊆ 2^ℕ` that `randPosSet ω` contains `B + C` for infinite `B, C ⊆ posNatSet`. -/
def eventBC : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | HasPosSumset (randPosSet ω)}

@[simp, grind =]
lemma mem_eventBC_iff {ω : ℕ → Bool} : ω ∈ eventBC ↔ HasPosSumset (randPosSet ω) := by
  rfl

/-- Event `E_⊕ ⊆ 2^ℕ` that `randPosSet ω` contains `B ⊕ B` for an infinite `B ⊆ posNatSet`. -/
def eventOplus : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | HasPosOplus (randPosSet ω)}

@[simp, grind =]
lemma mem_eventOplus_iff {ω : ℕ → Bool} : ω ∈ eventOplus ↔ HasPosOplus (randPosSet ω) := by
  rfl

/-- Event `E_+ ⊆ 2^ℕ` that `randPosSet ω` contains `B + B` for an infinite `B ⊆ posNatSet`. -/
def eventPlus : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | HasPosPlus (randPosSet ω)}

@[simp, grind =]
lemma mem_eventPlus_iff {ω : ℕ → Bool} : ω ∈ eventPlus ↔ HasPosPlus (randPosSet ω) := by
  rfl

/-- Event `E_F ⊆ 2^ℕ` (`F : Finset ℤ`) that `randPosSet ω` contains `B + F` for an infinite
`B ⊆ posNatSet`. -/
def eventFiniteShift (F : Finset ℤ) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | HasPosFiniteShift F (randPosSet ω)}

@[simp, grind =]
lemma mem_eventFiniteShift_iff {F : Finset ℤ} {ω : ℕ → Bool} :
    ω ∈ eventFiniteShift F ↔ HasPosFiniteShift F (randPosSet ω) := by
  rfl

/-- Event `E_k ⊆ 2^ℕ` (`k : ℕ`) that `HasPosCardShift k (randPosSet ω)` holds. -/
def eventCardShift (k : ℕ) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | HasPosCardShift k (randPosSet ω)}

@[simp, grind =]
lemma mem_eventCardShift_iff {k : ℕ} {ω : ℕ → Bool} :
    ω ∈ eventCardShift k ↔ HasPosCardShift k (randPosSet ω) := by
  rfl

/-- Event `E_{<ω} ⊆ 2^ℕ` that `HasAllPosCardShift (randPosSet ω)` holds. -/
def eventAllCardShift : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | HasAllPosCardShift (randPosSet ω)}

@[simp, grind =]
lemma mem_eventAllCardShift_iff {ω : ℕ → Bool} :
    ω ∈ eventAllCardShift ↔ HasAllPosCardShift (randPosSet ω) := by
  rfl

/-- Event that `randPosSet ω` is thick (`Set.IsAddThickSet (randPosSet ω)`). -/
def eventThick : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | Set.IsAddThickSet (randPosSet ω)}

@[simp, grind =]
lemma mem_eventThick_iff {ω : ℕ → Bool} :
    ω ∈ eventThick ↔ Set.IsAddThickSet (randPosSet ω) := by
  rfl

/-- Characterization of `HasPosFiniteShift F (randPosSet ω)` for nonempty `F : Finset ℤ`:
`E_F` holds iff `n + F ⊆ A` holds for infinitely many `n ∈ ℤ`. -/
theorem hasPosFiniteShift_randPosSet_iff_infinite {F : Finset ℤ} (hF : F.Nonempty)
    (ω : ℕ → Bool) :
    HasPosFiniteShift F (randPosSet ω) ↔
      {n : ℤ | ω ∈ cylInt (F.image (n + ·))}.Infinite := by
  constructor
  · rintro ⟨B, _, hB, hBF⟩
    refine (hB.image Nat.cast_injective.injOn).mono ?_
    rintro _ ⟨b, hb, rfl⟩
    change ω ∈ cylInt (F.image ((b : ℤ) + ·))
    rw [mem_cylInt_iff]
    intro z hz
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
    exact hBF ⟨(b : ℤ), ⟨b, hb, rfl⟩, f, hf, rfl⟩
  · intro hinf
    set f₀ : ℤ := F.min' hF
    have hpos : ∀ n : ℤ, ω ∈ cylInt (F.image (n + ·)) → 1 - f₀ ≤ n := by
      intro n hn
      have hmem := mem_cylInt_iff.mp hn (n + f₀) (Finset.mem_image_of_mem _ (F.min'_mem hF))
      have hz1 := (mem_cast_randPosSet_iff.mp hmem).1
      omega
    have hsub : {n : ℤ | ω ∈ cylInt (F.image (n + ·))} \ Set.Iic 0 ⊆
        ((↑) : ℕ → ℤ) '' {b : ℕ | 1 ≤ b ∧ ω ∈ cylInt (F.image ((b : ℤ) + ·))} := by
      rintro n ⟨hn, hn0⟩
      have hn1 : 1 ≤ n := by simp only [Set.mem_Iic, not_le] at hn0; omega
      exact ⟨n.toNat, ⟨by omega, by rwa [Int.toNat_of_nonneg (by omega)]⟩,
        Int.toNat_of_nonneg (by omega)⟩
    have hfin_nonpos :
        ({n : ℤ | ω ∈ cylInt (F.image (n + ·))} ∩ Set.Iic 0).Finite := by
      refine (Set.finite_Icc (1 - f₀) 0).subset fun n ⟨hn, hn0⟩ ↦ ⟨hpos n hn, hn0⟩
    have hinf_pos : ({n : ℤ | ω ∈ cylInt (F.image (n + ·))} \ Set.Iic 0).Infinite := by
      intro hfin'
      apply hinf
      have hunion :
          {n : ℤ | ω ∈ cylInt (F.image (n + ·))} =
            ({n : ℤ | ω ∈ cylInt (F.image (n + ·))} \ Set.Iic 0) ∪
              ({n : ℤ | ω ∈ cylInt (F.image (n + ·))} ∩ Set.Iic 0) :=
        (Set.sdiff_union_inter _ _).symm
      rw [hunion]
      exact hfin'.union hfin_nonpos
    have hB_inf : {b : ℕ | 1 ≤ b ∧ ω ∈ cylInt (F.image ((b : ℤ) + ·))}.Infinite := by
      intro hBfin
      exact hinf_pos ((hBfin.image _).subset hsub)
    refine ⟨{b : ℕ | 1 ≤ b ∧ ω ∈ cylInt (F.image ((b : ℤ) + ·))}, fun b hb ↦ hb.1, hB_inf, ?_⟩
    rintro _ ⟨_, ⟨b, hb, rfl⟩, f, hf, rfl⟩
    exact mem_cylInt_iff.mp hb.2 ((b : ℤ) + f) (Finset.mem_image_of_mem _ hf)

/-- For every nonempty `F : Finset ℤ`, `eventFiniteShift F` is Borel measurable in `ℕ → Bool`. -/
theorem measurableSet_eventFiniteShift {F : Finset ℤ} (hF : F.Nonempty) :
    MeasurableSet (eventFiniteShift F) := by
  let e : ℕ ≃ ℤ := Denumerable.eqv ℤ |>.symm
  have heq : eventFiniteShift F =
      ⋂ N : ℕ, ⋃ m ≥ N, cylInt (F.image (e m + ·)) := by
    ext ω
    rw [mem_eventFiniteShift_iff, hasPosFiniteShift_randPosSet_iff_infinite hF]
    have hiff : {n : ℤ | ω ∈ cylInt (F.image (n + ·))}.Infinite ↔
        {m : ℕ | ω ∈ cylInt (F.image (e m + ·))}.Infinite :=
      ⟨fun h ↦ (h.image e.symm.injective.injOn).mono (by rintro _ ⟨n, hn, rfl⟩; simpa using hn),
        fun h ↦ (h.image e.injective.injOn).mono (by rintro _ ⟨m, hm, rfl⟩; exact hm)⟩
    rw [hiff, ← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]
    simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop]
  rw [heq]
  exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_cylInt _

/-- Every `eventCardShift k` (`k : ℕ`) is Borel measurable in `ℕ → Bool`. -/
theorem measurableSet_eventCardShift (k : ℕ) : MeasurableSet (eventCardShift k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · convert MeasurableSet.univ
    ext ω
    simp
  · have heq : eventCardShift k =
        ⋃ (F : Finset ℕ) (_ : (F : Set ℕ) ⊆ posNatSet ∧ F.card = k),
          eventFiniteShift (F.map Nat.castEmbedding) := by
      ext ω
      simp only [mem_eventCardShift_iff, hasPosCardShift_def, Set.mem_iUnion,
        mem_eventFiniteShift_iff, exists_prop, and_assoc]
    rw [heq]
    refine MeasurableSet.iUnion fun F ↦ MeasurableSet.iUnion fun hF ↦ ?_
    have hne : (F.map (Nat.castEmbedding (R := ℤ))).Nonempty := by
      rw [Finset.map_nonempty, ← Finset.card_pos, hF.2]
      exact hk
    exact measurableSet_eventFiniteShift hne

/-- `eventAllCardShift` (`E_{<ω}`) is Borel measurable in `ℕ → Bool`. -/
theorem measurableSet_eventAllCardShift : MeasurableSet eventAllCardShift := by
  have heq : eventAllCardShift = ⋂ k : ℕ, eventCardShift k := by
    ext ω
    simp [eventAllCardShift, hasAllPosCardShift_iff_forall]
  rw [heq]
  exact MeasurableSet.iInter measurableSet_eventCardShift

/-- Characterization of thickness: `randPosSet ω` is thick iff `E_{\{0, ..., L - 1\}}` holds for
every `L ≥ 1`. -/
theorem isAddThickSet_randPosSet_iff (ω : ℕ → Bool) :
    Set.IsAddThickSet (randPosSet ω) ↔
      ∀ L : ℕ, 1 ≤ L → HasPosFiniteShift (Finset.Ico 0 (L : ℤ)) (randPosSet ω) := by
  rw [← isPosNatThick_iff_isAddThickSet]
  constructor
  · intro h L hL
    have hne : (Finset.Ico 0 (L : ℤ)).Nonempty := Finset.nonempty_Ico.mpr (by omega)
    rw [hasPosFiniteShift_randPosSet_iff_infinite hne]
    intro hfin
    obtain ⟨M, hM⟩ := (hfin.image Int.natAbs).bddAbove
    obtain ⟨n, hn1, hn⟩ := h (M + 2 + L)
    set m : ℕ := n + M + 1
    have hm : ω ∈ cylInt ((Finset.Ico 0 (L : ℤ)).image ((m : ℤ) + ·)) := by
      rw [mem_cylInt_iff]
      intro z hz
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_Ico] at hf
      refine ⟨m + f.toNat, ?_, by omega⟩
      have hlt : M + 1 + f.toNat < M + 2 + L := by omega
      have hmem := hn (M + 1 + f.toNat) hlt
      rwa [show n + (M + 1 + f.toNat) = m + f.toNat by omega] at hmem
    have hle : ((m : ℤ)).natAbs ≤ M := hM ⟨(m : ℤ), hm, rfl⟩
    omega
  · intro h L
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact ⟨1, by simp, fun _ hh ↦ by omega⟩
    · obtain ⟨B, hBpos, hB, hBL⟩ := h L hL
      obtain ⟨b, hb⟩ := hB.nonempty
      refine ⟨b, hBpos hb, fun j hj ↦ ?_⟩
      have hmem : ((b : ℤ) + (j : ℤ)) ∈ ((↑) : ℕ → ℤ) '' randPosSet ω :=
        hBL ⟨(b : ℤ), ⟨b, hb, rfl⟩, (j : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      obtain ⟨a, ha, hab⟩ := hmem
      have hab' : a = b + j := by exact_mod_cast hab
      exact hab' ▸ ha

/-- `eventThick` is Borel measurable in `ℕ → Bool`. -/
theorem measurableSet_eventThick : MeasurableSet eventThick := by
  have heq : eventThick =
      ⋂ (L : ℕ) (_ : 1 ≤ L), eventFiniteShift (Finset.Ico 0 (L : ℤ)) := by
    ext ω
    simp only [mem_eventThick_iff, isAddThickSet_randPosSet_iff, Set.mem_iInter,
      mem_eventFiniteShift_iff]
  rw [heq]
  exact MeasurableSet.iInter fun L ↦ MeasurableSet.iInter fun hL ↦
    measurableSet_eventFiniteShift (Finset.nonempty_Ico.mpr (by omega))

private lemma measurable_apply_eq_true {X : Type*} [MeasurableSpace X] {g : X → ℕ → Bool}
    (hg : Measurable g) (n : ℕ) : Measurable fun x ↦ g x n = true :=
  ((measurable_pi_apply n).comp hg).eq_const true

private lemma measurable_randPosSet_infinite {X : Type*} [MeasurableSpace X] {g : X → ℕ → Bool}
    (hg : Measurable g) : Measurable fun x ↦ (randPosSet (g x)).Infinite := by
  have heq : (fun x ↦ (randPosSet (g x)).Infinite) =
      fun x ↦ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ g x n = true := by
    ext x
    change {n : ℕ | 1 ≤ n ∧ g x n = true}.Infinite ↔ _
    rw [← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]
  rw [heq]
  exact Measurable.forall fun N ↦ Measurable.exists fun n ↦
    (measurable_const (a := N ≤ n)).and
      ((measurable_const (a := 1 ≤ n)).and (measurable_apply_eq_true hg n))

private lemma randPosSet_decide {B : Set ℕ} (hB : B ⊆ posNatSet) [DecidablePred (· ∈ B)] :
    randPosSet (fun n ↦ decide (n ∈ B)) = B := by
  ext n
  simp only [mem_randPosSet_iff, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hB h, h⟩⟩

/-- **Analyticity of `eventBC`**: `eventBC` is an analytic subset of `ℕ → Bool`. -/
theorem analyticSet_eventBC : AnalyticSet eventBC := by
  classical
  let E : Set ((ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) :=
    {q | (randPosSet q.2.1).Infinite ∧ (randPosSet q.2.2).Infinite ∧
      ∀ b c : ℕ, 1 ≤ b → 1 ≤ c → q.2.1 b = true → q.2.2 c = true → q.1 (b + c) = true}
  have hE : MeasurableSet E := by
    refine measurableSet_setOfPred.mpr ?_
    refine (measurable_randPosSet_infinite (measurable_fst.comp measurable_snd)).and
      ((measurable_randPosSet_infinite (measurable_snd.comp measurable_snd)).and ?_)
    exact Measurable.forall fun b ↦ Measurable.forall fun c ↦
      (measurable_const (a := 1 ≤ b)).imp ((measurable_const (a := 1 ≤ c)).imp
        ((measurable_apply_eq_true (measurable_fst.comp measurable_snd) b).imp
          ((measurable_apply_eq_true (measurable_snd.comp measurable_snd) c).imp
            (measurable_apply_eq_true measurable_fst (b + c)))))
  have himg : eventBC = Prod.fst '' E := by
    ext ω
    constructor
    · rintro ⟨B, C, hBpos, hCpos, hB, hC, hBC⟩
      refine ⟨(ω, fun n ↦ decide (n ∈ B), fun n ↦ decide (n ∈ C)), ⟨?_, ?_, ?_⟩, rfl⟩
      · rwa [randPosSet_decide hBpos]
      · rwa [randPosSet_decide hCpos]
      · intro b c _ _ hb hc
        exact (hBC ⟨b, of_decide_eq_true hb, c, of_decide_eq_true hc, rfl⟩).2
    · rintro ⟨⟨ω, y, z⟩, ⟨hy, hz, hyz⟩, rfl⟩
      refine ⟨randPosSet y, randPosSet z, randPosSet_subset_posNatSet y,
        randPosSet_subset_posNatSet z, hy, hz, ?_⟩
      rintro _ ⟨b, hb, c, hc, rfl⟩
      change b + c ∈ randPosSet ω
      exact ⟨by have := hb.1; omega, hyz b c hb.1 hc.1 hb.2 hc.2⟩
  rw [himg]
  exact hE.analyticSet_image measurable_fst

/-- **Analyticity of `eventOplus`**: `eventOplus` is an analytic subset of `ℕ → Bool`. -/
theorem analyticSet_eventOplus : AnalyticSet eventOplus := by
  classical
  let E : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {q | (randPosSet q.2).Infinite ∧
      ∀ b c : ℕ, 1 ≤ b → 1 ≤ c → b ≠ c → q.2 b = true → q.2 c = true → q.1 (b + c) = true}
  have hE : MeasurableSet E := by
    refine measurableSet_setOfPred.mpr ?_
    refine (measurable_randPosSet_infinite measurable_snd).and ?_
    exact Measurable.forall fun b ↦ Measurable.forall fun c ↦
      (measurable_const (a := 1 ≤ b)).imp ((measurable_const (a := 1 ≤ c)).imp
        ((measurable_const (a := b ≠ c)).imp
          ((measurable_apply_eq_true measurable_snd b).imp
            ((measurable_apply_eq_true measurable_snd c).imp
              (measurable_apply_eq_true measurable_fst (b + c))))))
  have himg : eventOplus = Prod.fst '' E := by
    ext ω
    constructor
    · rintro ⟨B, hBpos, hB, hBB⟩
      refine ⟨(ω, fun n ↦ decide (n ∈ B)), ⟨?_, ?_⟩, rfl⟩
      · rwa [randPosSet_decide hBpos]
      · intro b c _ _ hne hb hc
        exact (hBB ⟨b, of_decide_eq_true hb, c, of_decide_eq_true hc, hne, rfl⟩).2
    · rintro ⟨⟨ω, y⟩, ⟨hy, hyy⟩, rfl⟩
      refine ⟨randPosSet y, randPosSet_subset_posNatSet y, hy, ?_⟩
      rintro _ ⟨b, hb, c, hc, hne, rfl⟩
      change b + c ∈ randPosSet ω
      exact ⟨by have := hb.1; omega, hyy b c hb.1 hc.1 hne hb.2 hc.2⟩
  rw [himg]
  exact hE.analyticSet_image measurable_fst

/-- **Analyticity of `eventPlus`**: `eventPlus` is an analytic subset of `ℕ → Bool`. -/
theorem analyticSet_eventPlus : AnalyticSet eventPlus := by
  classical
  let E : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {q | (randPosSet q.2).Infinite ∧
      ∀ b c : ℕ, 1 ≤ b → 1 ≤ c → q.2 b = true → q.2 c = true → q.1 (b + c) = true}
  have hE : MeasurableSet E := by
    refine measurableSet_setOfPred.mpr ?_
    refine (measurable_randPosSet_infinite measurable_snd).and ?_
    exact Measurable.forall fun b ↦ Measurable.forall fun c ↦
      (measurable_const (a := 1 ≤ b)).imp ((measurable_const (a := 1 ≤ c)).imp
        ((measurable_apply_eq_true measurable_snd b).imp
          ((measurable_apply_eq_true measurable_snd c).imp
            (measurable_apply_eq_true measurable_fst (b + c)))))
  have himg : eventPlus = Prod.fst '' E := by
    ext ω
    constructor
    · rintro ⟨B, hBpos, hB, hBB⟩
      refine ⟨(ω, fun n ↦ decide (n ∈ B)), ⟨?_, ?_⟩, rfl⟩
      · rwa [randPosSet_decide hBpos]
      · intro b c _ _ hb hc
        exact (hBB ⟨b, of_decide_eq_true hb, c, of_decide_eq_true hc, rfl⟩).2
    · rintro ⟨⟨ω, y⟩, ⟨hy, hyy⟩, rfl⟩
      refine ⟨randPosSet y, randPosSet_subset_posNatSet y, hy, ?_⟩
      rintro _ ⟨b, hb, c, hc, rfl⟩
      change b + c ∈ randPosSet ω
      exact ⟨by have := hb.1; omega, hyy b c hb.1 hc.1 hb.2 hc.2⟩
  rw [himg]
  exact hE.analyticSet_image measurable_fst

/-- **Lusin universal measurability**: `eventBC`, `eventOplus`, and `eventPlus` are universally
measurable in `ℕ → Bool`, hence `NullMeasurableSet` for every `bernoulliProdMeasure p`. -/
theorem universallyMeasurableSet_events :
    UniversallyMeasurableSet eventBC ∧
      UniversallyMeasurableSet eventOplus ∧
      UniversallyMeasurableSet eventPlus :=
  ⟨analyticSet_eventBC.universallyMeasurableSet,
    analyticSet_eventOplus.universallyMeasurableSet,
    analyticSet_eventPlus.universallyMeasurableSet⟩

/-- Null-measurability of `eventBC` under `bernoulliProdMeasure p`. -/
theorem nullMeasurableSet_eventBC (p : ℕ → unitInterval) :
    NullMeasurableSet eventBC (bernoulliProdMeasure p) :=
  analyticSet_eventBC.universallyMeasurableSet.nullMeasurableSet (bernoulliProdMeasure p)

/-- Null-measurability of `eventOplus` under `bernoulliProdMeasure p`. -/
theorem nullMeasurableSet_eventOplus (p : ℕ → unitInterval) :
    NullMeasurableSet eventOplus (bernoulliProdMeasure p) :=
  analyticSet_eventOplus.universallyMeasurableSet.nullMeasurableSet (bernoulliProdMeasure p)

/-- Null-measurability of `eventPlus` under `bernoulliProdMeasure p`. -/
theorem nullMeasurableSet_eventPlus (p : ℕ → unitInterval) :
    NullMeasurableSet eventPlus (bernoulliProdMeasure p) :=
  analyticSet_eventPlus.universallyMeasurableSet.nullMeasurableSet (bernoulliProdMeasure p)

/-- For any null-measurable event `E` in a probability space, `μ E = 1` holds iff `E` holds
`μ`-almost everywhere (and agrees with `μ.completion E = 1`). -/
theorem prob_eq_one_iff_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : NullMeasurableSet E μ) :
    μ E = 1 ↔ ∀ᵐ ω ∂μ, ω ∈ E := by
  rw [← prob_compl_eq_zero_iff₀ hE, ae_iff]
  rfl

/-- For any event `E`, `μ E = 0` holds iff `¬ (ω ∈ E)` holds `μ`-almost everywhere. -/
theorem prob_eq_zero_iff_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω} :
    μ E = 0 ↔ ∀ᵐ ω ∂μ, ω ∉ E :=
  measure_eq_zero_iff_ae_notMem

/-- For any null-measurable event `E` in a probability space, `μ E ∈ {0, 1}` iff either `E` holds
`μ`-almost everywhere or `Eᶜ` holds `μ`-almost everywhere. -/
theorem prob_mem_zero_one_iff_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : NullMeasurableSet E μ) :
    μ E ∈ ({0, 1} : Set ℝ≥0∞) ↔ (∀ᵐ ω ∂μ, ω ∉ E) ∨ (∀ᵐ ω ∂μ, ω ∈ E) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, prob_eq_zero_iff_ae, prob_eq_one_iff_ae hE]

end EventsAndMeasurability

/-! ### 4. Exact Criterion for Finite Configurations (`thm_finite`) -/

section FiniteConfigurations

private lemma shift_overlap_bound (F : Finset ℤ) (n : ℤ) :
    ∃ T : Finset ℤ, T.card ≤ F.card ^ 2 ∧
      ∀ n' : ℤ, n' ≠ n → ¬ Disjoint (F.image (n + ·)) (F.image (n' + ·)) → n' ∈ T := by
  refine ⟨(F ×ˢ F).image fun q ↦ n + q.1 - q.2, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by rw [Finset.card_product, sq])
  · intro n' _ hndisj
    rw [Finset.not_disjoint_iff] at hndisj
    obtain ⟨z, hz, hz'⟩ := hndisj
    simp only [Finset.mem_image] at hz hz'
    obtain ⟨f, hf, rfl⟩ := hz
    obtain ⟨f', hf', heq⟩ := hz'
    exact Finset.mem_image.mpr ⟨(f, f'), Finset.mem_product.mpr ⟨hf, hf'⟩, by simp; omega⟩

/-- **Finite configurations (`thm_finite`)**: for every finite nonempty `F ⊆ ℤ`,
`P_p(E_F) ∈ {0, 1}`, with `P_p(E_F) = 1` if `S_F = ∞` and `P_p(E_F) = 0` otherwise. -/
theorem thm_finite (p : ℕ → unitInterval) {F : Finset ℤ} (hF : F.Nonempty) :
    bernoulliProdMeasure p (eventFiniteShift F) ∈ ({0, 1} : Set ℝ≥0∞) ∧
      (bernoulliProdMeasure p (eventFiniteShift F) = 1 ↔ seriesInt p F = ∞) ∧
      (bernoulliProdMeasure p (eventFiniteShift F) = 0 ↔ seriesInt p F ≠ ∞) := by
  have hm := (measurableSet_eventFiniteShift hF).nullMeasurableSet (μ := bernoulliProdMeasure p)
  have h1 : seriesInt p F = ∞ → ∀ᵐ ω ∂bernoulliProdMeasure p, ω ∈ eventFiniteShift F := by
    intro htop
    have hsum : ∑' n : ℤ, bernoulliProdMeasure p (cylInt (F.image (n + ·))) = ∞ := by
      simpa only [measure_cylInt_shift, seriesInt_def] using htop
    filter_upwards [lem_BC p (fun n : ℤ ↦ F.image (n + ·)) (F.card ^ 2)
      (shift_overlap_bound F) hsum] with ω hω
    exact (hasPosFiniteShift_randPosSet_iff_infinite hF ω).mpr hω
  have h0 : seriesInt p F ≠ ∞ → ∀ᵐ ω ∂bernoulliProdMeasure p, ω ∉ eventFiniteShift F := by
    intro hfin
    have hsum : ∑' n : ℤ, bernoulliProdMeasure p (cylInt (F.image (n + ·))) ≠ ∞ := by
      simpa only [measure_cylInt_shift, seriesInt_def] using hfin
    filter_upwards [ae_finite_setOfPred_mem hsum] with ω hω hmem
    exact ((hasPosFiniteShift_randPosSet_iff_infinite hF ω).mp hmem) hω
  by_cases hS : seriesInt p F = ∞
  · have hp1 : bernoulliProdMeasure p (eventFiniteShift F) = 1 :=
      (prob_eq_one_iff_ae hm).mpr (h1 hS)
    refine ⟨Or.inr hp1, ⟨fun _ ↦ hS, fun _ ↦ hp1⟩,
      ⟨fun h ↦ absurd (hp1.symm.trans h) one_ne_zero, fun h ↦ absurd hS h⟩⟩
  · have hp0 : bernoulliProdMeasure p (eventFiniteShift F) = 0 := prob_eq_zero_iff_ae.mpr (h0 hS)
    refine ⟨Or.inl hp0, ⟨fun h ↦ absurd (hp0.symm.trans h) zero_ne_one, fun h ↦ absurd h hS⟩,
      ⟨fun _ ↦ hS, fun _ ↦ hp0⟩⟩

/-- Almost-sure form of `thm_finite` for finite nonempty `F : Finset ℤ`. -/
theorem thm_finite_ae (p : ℕ → unitInterval) {F : Finset ℤ} (hF : F.Nonempty) :
    (seriesInt p F = ∞ → ∀ᵐ ω ∂bernoulliProdMeasure p, HasPosFiniteShift F (randPosSet ω)) ∧
      (seriesInt p F ≠ ∞ → ∀ᵐ ω ∂bernoulliProdMeasure p, ¬ HasPosFiniteShift F (randPosSet ω)) := by
  obtain ⟨_, h1, h0⟩ := thm_finite p hF
  have hm := (measurableSet_eventFiniteShift hF).nullMeasurableSet (μ := bernoulliProdMeasure p)
  exact ⟨fun h ↦ (prob_eq_one_iff_ae hm).mp (h1.mpr h),
    fun h ↦ prob_eq_zero_iff_ae.mp (h0.mpr h)⟩

/-- Consequence of `thm_finite` for `E_k` (`k ≥ 1`): `P_p(E_k) = 1` if `S_F = ∞` for some
`F ⊆ posNatSet` with `|F| = k`, and `P_p(E_k) = 0` otherwise. -/
theorem thm_finite_card (p : ℕ → unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    bernoulliProdMeasure p (eventCardShift k) ∈ ({0, 1} : Set ℝ≥0∞) ∧
      (bernoulliProdMeasure p (eventCardShift k) = 1 ↔
        ∃ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet ∧ F.card = k ∧ seriesNat p F = ∞) ∧
      (bernoulliProdMeasure p (eventCardShift k) = 0 ↔
        ∀ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet → F.card = k → seriesNat p F ≠ ∞) := by
  have hm := (measurableSet_eventCardShift k).nullMeasurableSet (μ := bernoulliProdMeasure p)
  have h1 : (∃ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet ∧ F.card = k ∧ seriesNat p F = ∞) →
      ∀ᵐ ω ∂bernoulliProdMeasure p, ω ∈ eventCardShift k := by
    rintro ⟨F, hFpos, hFk, hSF⟩
    have hne : (F.map (Nat.castEmbedding (R := ℤ))).Nonempty := by
      rw [Finset.map_nonempty, ← Finset.card_pos, hFk]
      omega
    exact ((thm_finite_ae p hne).1 hSF).mono fun ω hω ↦ ⟨F, hFpos, hFk, hω⟩
  have h0 : (∀ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet → F.card = k → seriesNat p F ≠ ∞) →
      ∀ᵐ ω ∂bernoulliProdMeasure p, ω ∉ eventCardShift k := by
    intro hno
    have hall : ∀ F : Finset ℕ, ∀ᵐ ω ∂bernoulliProdMeasure p,
        (F : Set ℕ) ⊆ posNatSet → F.card = k →
          ¬ HasPosFiniteShift (F.map Nat.castEmbedding) (randPosSet ω) := by
      intro F
      by_cases hF : (F : Set ℕ) ⊆ posNatSet ∧ F.card = k
      · have hne : (F.map (Nat.castEmbedding (R := ℤ))).Nonempty := by
          rw [Finset.map_nonempty, ← Finset.card_pos, hF.2]
          omega
        exact ((thm_finite_ae p hne).2 (hno F hF.1 hF.2)).mono fun _ h _ _ ↦ h
      · exact ae_of_all _ fun _ h1' h2' ↦ absurd ⟨h1', h2'⟩ hF
    filter_upwards [ae_all_iff.mpr hall] with ω hω ⟨F, hFpos, hFk, hEF⟩
    exact hω F hFpos hFk hEF
  by_cases hex : ∃ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet ∧ F.card = k ∧ seriesNat p F = ∞
  · have hp1 : bernoulliProdMeasure p (eventCardShift k) = 1 :=
      (prob_eq_one_iff_ae hm).mpr (h1 hex)
    have hnot : ¬ ∀ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet → F.card = k → seriesNat p F ≠ ∞ := by
      rintro hall
      rcases hex with ⟨F, hFpos, hFk, hSF⟩
      exact hall F hFpos hFk hSF
    refine ⟨Or.inr hp1, ⟨fun _ ↦ hex, fun _ ↦ hp1⟩,
      ⟨fun h ↦ absurd (hp1.symm.trans h) one_ne_zero, fun h ↦ absurd h hnot⟩⟩
  · have hall : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet → F.card = k → seriesNat p F ≠ ∞ :=
      fun F hFpos hFk hSF ↦ hex ⟨F, hFpos, hFk, hSF⟩
    have hp0 : bernoulliProdMeasure p (eventCardShift k) = 0 :=
      prob_eq_zero_iff_ae.mpr (h0 hall)
    refine ⟨Or.inl hp0, ⟨fun h ↦ absurd (hp0.symm.trans h) zero_ne_one, fun h ↦ absurd h hex⟩,
      ⟨fun _ ↦ hall, fun _ ↦ hp0⟩⟩

/-- Consequence of `thm_finite` for `E_{<ω} = ⋂_{k ≥ 1} E_k`: `P_p(E_{<ω}) ∈ {0, 1}`, with value
`1` iff for every `k ≥ 1` there exists `F ⊆ posNatSet` of cardinality `k` with `S_F = ∞`. -/
theorem thm_finite_all (p : ℕ → unitInterval) :
    bernoulliProdMeasure p eventAllCardShift ∈ ({0, 1} : Set ℝ≥0∞) ∧
      (bernoulliProdMeasure p eventAllCardShift = 1 ↔
        ∀ k : ℕ, 1 ≤ k →
          ∃ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet ∧ F.card = k ∧ seriesNat p F = ∞) := by
  have hm := measurableSet_eventAllCardShift.nullMeasurableSet (μ := bernoulliProdMeasure p)
  by_cases hall :
      ∀ k : ℕ, 1 ≤ k → ∃ F : Finset ℕ, (F : Set ℕ) ⊆ posNatSet ∧ F.card = k ∧ seriesNat p F = ∞
  · have hae : ∀ᵐ ω ∂bernoulliProdMeasure p, ω ∈ eventAllCardShift := by
      have hk : ∀ k : ℕ, ∀ᵐ ω ∂bernoulliProdMeasure p,
          1 ≤ k → HasPosCardShift k (randPosSet ω) := by
        intro k
        by_cases hk1 : 1 ≤ k
        · have hp1 := (thm_finite_card p hk1).2.1.mpr (hall k hk1)
          have hmk := (measurableSet_eventCardShift k).nullMeasurableSet
            (μ := bernoulliProdMeasure p)
          exact ((prob_eq_one_iff_ae hmk).mp hp1).mono fun _ h _ ↦ h
        · exact ae_of_all _ fun _ h ↦ absurd h hk1
      exact ae_all_iff.mpr hk
    have hp1 : bernoulliProdMeasure p eventAllCardShift = 1 := (prob_eq_one_iff_ae hm).mpr hae
    exact ⟨Or.inr hp1, ⟨fun _ ↦ hall, fun _ ↦ hp1⟩⟩
  · have hnot := hall
    push Not at hall
    obtain ⟨k, hk1, hno⟩ := hall
    have hp0_k := (thm_finite_card p hk1).2.2.mpr hno
    have hae0 : ∀ᵐ ω ∂bernoulliProdMeasure p, ω ∉ eventAllCardShift := by
      filter_upwards [prob_eq_zero_iff_ae.mp hp0_k] with ω hω hmem
      exact hω (hmem k hk1)
    have hp0 : bernoulliProdMeasure p eventAllCardShift = 0 := prob_eq_zero_iff_ae.mpr hae0
    exact ⟨Or.inl hp0, ⟨fun h ↦ absurd (hp0.symm.trans h) zero_ne_one, fun h ↦ absurd h hnot⟩⟩

/-- Consequence of `thm_finite` for thickness: `randPosSet ω` is almost surely thick if
`S_{\{0, ..., L - 1\}} = ∞` for all `L ≥ 1`, and almost surely not thick otherwise. -/
theorem thm_finite_thick (p : ℕ → unitInterval) :
    bernoulliProdMeasure p eventThick ∈ ({0, 1} : Set ℝ≥0∞) ∧
      (bernoulliProdMeasure p eventThick = 1 ↔
        ∀ L : ℕ, 1 ≤ L → seriesInt p (Finset.Ico 0 (L : ℤ)) = ∞) ∧
      (bernoulliProdMeasure p eventThick = 0 ↔
        ∃ L : ℕ, 1 ≤ L ∧ seriesInt p (Finset.Ico 0 (L : ℤ)) ≠ ∞) := by
  have hm := measurableSet_eventThick.nullMeasurableSet (μ := bernoulliProdMeasure p)
  by_cases hall : ∀ L : ℕ, 1 ≤ L → seriesInt p (Finset.Ico 0 (L : ℤ)) = ∞
  · have hae : ∀ᵐ ω ∂bernoulliProdMeasure p, ω ∈ eventThick := by
      have hL : ∀ L : ℕ, ∀ᵐ ω ∂bernoulliProdMeasure p,
          1 ≤ L → HasPosFiniteShift (Finset.Ico 0 (L : ℤ)) (randPosSet ω) := by
        intro L
        by_cases hL1 : 1 ≤ L
        · have hne : (Finset.Ico 0 (L : ℤ)).Nonempty := Finset.nonempty_Ico.mpr (by omega)
          exact ((thm_finite_ae p hne).1 (hall L hL1)).mono fun _ h _ ↦ h
        · exact ae_of_all _ fun _ h ↦ absurd h hL1
      filter_upwards [ae_all_iff.mpr hL] with ω hω
      exact (isAddThickSet_randPosSet_iff ω).mpr hω
    have hp1 : bernoulliProdMeasure p eventThick = 1 := (prob_eq_one_iff_ae hm).mpr hae
    have hnot : ¬ ∃ L : ℕ, 1 ≤ L ∧ seriesInt p (Finset.Ico 0 (L : ℤ)) ≠ ∞ := by
      rintro ⟨L, hL1, hne⟩
      exact hne (hall L hL1)
    refine ⟨Or.inr hp1, ⟨fun _ ↦ hall, fun _ ↦ hp1⟩,
      ⟨fun h ↦ absurd (hp1.symm.trans h) one_ne_zero, fun h ↦ absurd h hnot⟩⟩
  · have hnot := hall
    push Not at hall
    obtain ⟨L, hL1, hne⟩ := hall
    have hne_finset : (Finset.Ico 0 (L : ℤ)).Nonempty := Finset.nonempty_Ico.mpr (by omega)
    have hae0 : ∀ᵐ ω ∂bernoulliProdMeasure p, ω ∉ eventThick := by
      filter_upwards [(thm_finite_ae p hne_finset).2 hne] with ω hω hmem
      exact hω ((isAddThickSet_randPosSet_iff ω).mp hmem L hL1)
    have hp0 : bernoulliProdMeasure p eventThick = 0 := prob_eq_zero_iff_ae.mpr hae0
    have hex : ∃ L : ℕ, 1 ≤ L ∧ seriesInt p (Finset.Ico 0 (L : ℤ)) ≠ ∞ := ⟨L, hL1, hne⟩
    refine ⟨Or.inl hp0, ⟨fun h ↦ absurd (hp0.symm.trans h) zero_ne_one, fun h ↦ absurd h hnot⟩,
      ⟨fun _ ↦ hex, fun _ ↦ hp0⟩⟩

end FiniteConfigurations

end Papers.arxiv_2610_39637
