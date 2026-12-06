module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanghoon Kwon, "Exact renewal laws for
   minimal common-denominator profiles in simultaneous Laurent-series approximation",
   arXiv:2608.06299 (v1), https://arxiv.org/abs/2608.06299. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.ContinuedFractionMetric
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2608_06299.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coefficient Filtration, Stopping Horizons, and Fresh Residual Uniformity

This module constructs the coefficient filtration $(\mathcal{F}_N)_{N \ge 0}$ on the product
fractional Laurent subgroup $\mathfrak{p}^r$, proves the stopping-time property of the minimal
common-denominator horizons $T_n = n + L_r(n) - 1$ and $\mathcal{F}_{T_n}$-measurability of the
unique monic generator $Q_n$, and establishes the conditional uniformity of the fresh residual
vector $\rho_n^{(r)}$ given $\mathcal{F}_{T_n}$, adapted from Sanghoon Kwon, *Exact Renewal Laws
for Minimal Common-Denominator Profiles in Simultaneous Laurent-Series Approximation*
(`arXiv:2608.06299v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Product Haar measure and coefficient filtration**: `toLaurentVec`, `haarProd`, `coeffPrefix`,
  `coeffFiltration`, `measurableSet_coeffFiltration_of_eq_on_coeffPrefix`,
  `haarProd_inter_coeffNat_eq`, `coeff_toLaurentVec_eq_of_coeffPrefix_eq`,
  `stackedHankel_eq_of_coeffPrefix_eq`, and `hankelKernel_eq_of_coeffPrefix_eq`.
- **Stopping-time property and stopped measurability**: `minDenomLen_and_poly_eq_of_stopHorizon_le`,
  `isStoppingTime_stopHorizon`, `isStoppingTime_stopHorizon_add`, `measurableSet_stopped_of_nat`,
  `measurableSet_minDenomPoly_eq_inter_eq`, `measurableSet_minDenomPoly_eq_inter`,
  `measurable_minDenomPoly`, `measurable_minDenomLen`, `measurable_dimSlack`, and
  `measurable_residualVec`.
- **Fresh residual conditional uniformity**: `haarProd_inter_fresh_coeffVec`,
  `haarProd_inter_residualVec_eq`, `haarProd_residualVec_eq`, `condExp_residualVec_eq`, and
  `condExp_residualVec_eq_zero`.

## Source correspondence (`arXiv:2608.06299v1`)

- Section 4 (`\label{sec:renewal}`): coefficient filtration $(\mathcal{F}_N)_{N \ge 0}$,
  Figures 1–2 (`\label{fig:stopping-time-update}`, `\label{fig:fresh-hankel-boundary}`),
  stopping-time property (`\label{lem:stopping-time-property}`: `isStoppingTime_stopHorizon`,
  `measurable_minDenomPoly`), and fresh residual vector (`\label{lem:fresh}`:
  `haarProd_inter_fresh_coeffVec`, `haarProd_inter_residualVec_eq`, `condExp_residualVec_eq`,
  `condExp_residualVec_eq_zero`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_06299

section Filtration

/-- Coordinatewise inclusion of a fractional Laurent tuple $\alpha \in \mathfrak{p}^r$ into
$F(\!(t^{-1})\!)^r$. -/
noncomputable def toLaurentVec {F : Type*} [Field F] {r : ℕ}
    (α : Fin r → LaurentSeries.FracIdeal F) : Fin r → LaurentSeries F :=
  fun i ↦ (α i : LaurentSeries F)

/-- Unapplied definitional formula for `toLaurentVec`. -/
theorem toLaurentVec_def {F : Type*} [Field F] {r : ℕ}
    (α : Fin r → LaurentSeries.FracIdeal F) :
    toLaurentVec α = fun i ↦ (α i : LaurentSeries F) := by rfl

/-- Coordinatewise evaluation of `toLaurentVec`. -/
@[simp, grind =] theorem toLaurentVec_apply {F : Type*} [Field F] {r : ℕ}
    (α : Fin r → LaurentSeries.FracIdeal F) (i : Fin r) :
    toLaurentVec α i = (α i : LaurentSeries F) := by rfl

/-- Product normalized additive Haar probability measure on $\mathfrak{p}^r$. -/
noncomputable abbrev haarProd (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Measure (Fin r → LaurentSeries.FracIdeal F) :=
  Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F

/-- Prefix of the first $N$ negative-power coefficient vectors
$(\boldsymbol{u}_1, \dots, \boldsymbol{u}_N) \in (F^r)^N$ of $\alpha \in \mathfrak{p}^r$. -/
noncomputable def coeffPrefix {F : Type*} [Field F] {r : ℕ} (N : ℕ)
    (α : Fin r → LaurentSeries.FracIdeal F) : Fin N → Fin r → F :=
  fun j i ↦ (α i).coeffNat j.1

/-- Unapplied definitional formula for `coeffPrefix`. -/
theorem coeffPrefix_def {F : Type*} [Field F] {r : ℕ} (N : ℕ) :
    (coeffPrefix (F := F) (r := r) N) = fun α j i ↦ (α i).coeffNat j.1 := by rfl

/-- Evaluation of `coeffPrefix` at horizon index `j` and coordinate `i`. -/
@[simp, grind =] theorem coeffPrefix_apply {F : Type*} [Field F] {r : ℕ} (N : ℕ)
    (α : Fin r → LaurentSeries.FracIdeal F) (j : Fin N) (i : Fin r) :
    coeffPrefix N α j i = (α i).coeffNat j.1 := by rfl

private theorem coeffPrefix_atom_eq_univ_pi {F : Type*} [Field F] {r : ℕ} (N : ℕ)
    (c : Fin N → Fin r → F) :
    {α : Fin r → LaurentSeries.FracIdeal F | coeffPrefix N α = c} =
      Set.univ.pi fun i : Fin r ↦
        {x : LaurentSeries.FracIdeal F | ∀ j : Fin N, x.coeffNat j.1 = c j i} := by
  ext α
  simp only [Set.mem_ofPred_eq, funext_iff, coeffPrefix_apply, Set.mem_univ_pi]
  exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

private theorem measurableSet_coeffPrefix_eq {F : Type*} [Field F] {r : ℕ} (N : ℕ)
    (c : Fin N → Fin r → F) :
    MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F | coeffPrefix N α = c} := by
  rw [coeffPrefix_atom_eq_univ_pi]
  refine MeasurableSet.univ_pi fun i ↦ ?_
  have h : {x : LaurentSeries.FracIdeal F | ∀ j : Fin N, x.coeffNat j.1 = c j i} =
      ⋂ j : Fin N, {x : LaurentSeries.FracIdeal F | x.coeffNat j.1 = c j i} := by
    ext x; simp
  rw [h]
  exact MeasurableSet.iInter fun j ↦ LaurentSeries.FracIdeal.measurableSet_coeffNat_eq j.1 (c j i)

/-- Exact `haarProd` measure of a length-$N$ coefficient-prefix atom in $\mathfrak{p}^r$. -/
theorem haarProd_coeffPrefix_eq {F : Type*} [Field F] [Fintype F] {r : ℕ} (N : ℕ)
    (c : Fin N → Fin r → F) :
    haarProd F r {α : Fin r → LaurentSeries.FracIdeal F | coeffPrefix N α = c} =
      ((Fintype.card F : ℝ≥0∞) ^ (r * N))⁻¹ := by
  rw [coeffPrefix_atom_eq_univ_pi, Measure.pi_pi]
  simp_rw [LaurentSeries.haarFracIdeal_cylinder, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.inv_pow, ← pow_mul, mul_comm N r]

/-- Coefficient filtration $(\mathcal{F}_N)_{N \ge 0}$ on $\mathfrak{p}^r$ generated by the first
$N$ negative-power coefficient vectors $(\boldsymbol{u}_1, \dots, \boldsymbol{u}_N)$. -/
noncomputable def coeffFiltration (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin r → LaurentSeries.FracIdeal F)) where
  seq N := MeasurableSpace.comap (coeffPrefix (F := F) (r := r) N) ⊤
  mono' := by
    intro N M hNM A hA
    rw [MeasurableSpace.measurableSet_comap] at hA ⊢
    rcases hA with ⟨S, _, rfl⟩
    refine ⟨(fun c : Fin M → Fin r → F ↦ fun j : Fin N ↦ c (Fin.castLE hNM j)) ⁻¹' S,
      trivial, ?_⟩
    ext α; rfl
  le' := by
    intro N A hA
    rw [MeasurableSpace.measurableSet_comap] at hA
    rcases hA with ⟨S, _, rfl⟩
    classical
    have hpre : coeffPrefix (F := F) (r := r) N ⁻¹' S =
        ⋃ c ∈ S.toFinset, {α : Fin r → LaurentSeries.FracIdeal F | coeffPrefix N α = c} := by
      ext α; simp
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun c _ ↦ measurableSet_coeffPrefix_eq N c

/-- Evaluation of `coeffFiltration` at horizon $N$. -/
@[simp, grind =] theorem coeffFiltration_apply (F : Type*) [Field F] [Fintype F] (r N : ℕ) :
    coeffFiltration F r N = MeasurableSpace.comap (coeffPrefix (F := F) (r := r) N) ⊤ := by rfl

/-- Any event $A \subseteq \mathfrak{p}^r$ invariant under equality of `coeffPrefix N` belongs to
$\mathcal{F}_N$. -/
theorem measurableSet_coeffFiltration_of_eq_on_coeffPrefix
    {F : Type*} [Field F] [Fintype F] {r N : ℕ}
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (h : ∀ α₁ α₂ : Fin r → LaurentSeries.FracIdeal F,
      coeffPrefix N α₁ = coeffPrefix N α₂ → (α₁ ∈ A ↔ α₂ ∈ A)) :
    MeasurableSet[(coeffFiltration F r) N] A := by
  rw [coeffFiltration_apply, MeasurableSpace.measurableSet_comap]
  refine ⟨{c | ∃ α, coeffPrefix N α = c ∧ α ∈ A}, trivial, ?_⟩
  ext α
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun ⟨α', hpre, hmem⟩ ↦ (h α' α hpre).mp hmem, fun hmem ↦ ⟨α, rfl, hmem⟩⟩

/-- Fresh-vector product identity: every event $A \in \mathcal{F}_N$ is independent of the next
coefficient vector $\boldsymbol{u}_{N+1}$, which has uniform probability $q^{-r}$ on $F^r$. -/
theorem haarProd_inter_coeffNat_eq {F : Type*} [Field F] [Fintype F] {r N : ℕ}
    {A : Set (Fin r → LaurentSeries.FracIdeal F)} (hA : MeasurableSet[(coeffFiltration F r) N] A)
    (a : Fin r → F) :
    haarProd F r (A ∩ {α | (fun i ↦ (α i).coeffNat N) = a}) =
      ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ * haarProd F r A := by
  classical
  rw [coeffFiltration_apply, MeasurableSpace.measurableSet_comap] at hA
  rcases hA with ⟨S, _, rfl⟩
  have hA_union : coeffPrefix (F := F) (r := r) N ⁻¹' S =
      ⋃ c ∈ S.toFinset, {α : Fin r → LaurentSeries.FracIdeal F | coeffPrefix N α = c} := by
    ext α; simp
  have hAnext_Meas : MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
      (fun i ↦ (α i).coeffNat N) = a} := by
    have heq : {α : Fin r → LaurentSeries.FracIdeal F | (fun i ↦ (α i).coeffNat N) = a} =
        ⋂ i : Fin r, (fun α : Fin r → LaurentSeries.FracIdeal F ↦ α i) ⁻¹'
          {x : LaurentSeries.FracIdeal F | x.coeffNat N = a i} := by
      ext α; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply i) (LaurentSeries.FracIdeal.measurableSet_coeffNat_eq N (a i))
  have hatom_inter : ∀ c : Fin N → Fin r → F,
      {α : Fin r → LaurentSeries.FracIdeal F | coeffPrefix N α = c} ∩
        {α | (fun i ↦ (α i).coeffNat N) = a} =
      {α : Fin r → LaurentSeries.FracIdeal F | coeffPrefix (N + 1) α = Fin.snoc c a} := by
    intro c; ext α
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hc, ha⟩
      ext j i
      refine Fin.lastCases ?_ ?_ j
      · simpa [Fin.snoc_last] using congrFun ha i
      · intro k
        simpa [Fin.snoc_castSucc] using congrFun (congrFun hc k) i
    · intro hsnoc
      refine ⟨?_, ?_⟩
      · ext k i
        simpa [Fin.snoc_castSucc] using congrFun (congrFun hsnoc (Fin.castSucc k)) i
      · ext i
        simpa [Fin.snoc_last] using congrFun (congrFun hsnoc (Fin.last N)) i
  have hdisj : (S.toFinset : Set (Fin N → Fin r → F)).PairwiseDisjoint
      (fun c ↦ {α : Fin r → LaurentSeries.FracIdeal F | coeffPrefix N α = c}) := by
    intro c₁ _ c₂ _ hne
    exact Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hdisj_inter : (S.toFinset : Set (Fin N → Fin r → F)).PairwiseDisjoint
      (fun c ↦ {α : Fin r → LaurentSeries.FracIdeal F | coeffPrefix N α = c} ∩
        {α | (fun i ↦ (α i).coeffNat N) = a}) := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact (hdisj hc₁ hc₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [hA_union, Set.iUnion₂_inter,
    measure_biUnion_finset hdisj_inter (fun c _ ↦ (measurableSet_coeffPrefix_eq N c).inter
      hAnext_Meas),
    measure_biUnion_finset hdisj (fun c _ ↦ measurableSet_coeffPrefix_eq N c),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hatom_inter c, haarProd_coeffPrefix_eq (N + 1), haarProd_coeffPrefix_eq N,
    Nat.mul_add, Nat.mul_one, pow_add, ENNReal.mul_inv (Or.inl (by positivity))
      (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))), mul_comm]

/-- Equality of `coeffPrefix N` implies equality of negative-power Laurent coefficients up to
index $N$. -/
theorem coeff_toLaurentVec_eq_of_coeffPrefix_eq {F : Type*} [Field F] {r N : ℕ}
    {α₁ α₂ : Fin r → LaurentSeries.FracIdeal F} (hpre : coeffPrefix N α₁ = coeffPrefix N α₂)
    (i : Fin r) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (toLaurentVec α₁ i).coeff (m : ℤ) = (toLaurentVec α₂ i).coeff (m : ℤ) := by
  have hcast : (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by omega
  rw [toLaurentVec_apply, toLaurentVec_apply, hcast,
    ← LaurentSeries.FracIdeal.coeffNat_def, ← LaurentSeries.FracIdeal.coeffNat_def]
  exact congrFun (congrFun hpre ⟨m - 1, by omega⟩) i

/-- The stacked Hankel matrix $H_\alpha^{(r)}(n; d)$ depends only on `coeffPrefix N α` whenever
$n + d \le N + 1$ (or $n = 0$ or $d = 0$). -/
theorem stackedHankel_eq_of_coeffPrefix_eq {F : Type*} [Field F] {r n d N : ℕ}
    {α₁ α₂ : Fin r → LaurentSeries.FracIdeal F} (h : n = 0 ∨ d = 0 ∨ n + d ≤ N + 1)
    (hpre : coeffPrefix N α₁ = coeffPrefix N α₂) :
    stackedHankel (toLaurentVec α₁) n d = stackedHankel (toLaurentVec α₂) n d := by
  ext ⟨i, j⟩ k
  rcases h with rfl | rfl | hle
  · exact Fin.elim0 j
  · exact Fin.elim0 k
  · rw [stackedHankel_apply, stackedHankel_apply]
    exact coeff_toLaurentVec_eq_of_coeffPrefix_eq hpre i (by omega) (by omega)

/-- The stacked Hankel kernel $\mathcal{K}_d^{(r)}(n)$ depends only on `coeffPrefix N α` whenever
$n + d \le N + 1$ (or $n = 0$ or $d = 0$). -/
theorem hankelKernel_eq_of_coeffPrefix_eq {F : Type*} [Field F] {r n d N : ℕ}
    {α₁ α₂ : Fin r → LaurentSeries.FracIdeal F} (h : n = 0 ∨ d = 0 ∨ n + d ≤ N + 1)
    (hpre : coeffPrefix N α₁ = coeffPrefix N α₂) :
    hankelKernel (toLaurentVec α₁) n d = hankelKernel (toLaurentVec α₂) n d := by
  rw [hankelKernel_def, hankelKernel_def, stackedHankel_eq_of_coeffPrefix_eq h hpre]

end Filtration

section StoppingTime

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

omit [Fintype F] in
/-- Whenever $T_n(\alpha_1) \le N$ and `coeffPrefix N α₁ = coeffPrefix N α₂`, both inputs have the
same minimal denominator length $L_r(n)$, stopping horizon $T_n$, and monic generator $Q_n$. -/
theorem minDenomLen_and_poly_eq_of_stopHorizon_le {n N : ℕ}
    {α₁ α₂ : Fin r → LaurentSeries.FracIdeal F}
    (hle : stopHorizon (toLaurentVec α₁) n ≤ N) (hpre : coeffPrefix N α₁ = coeffPrefix N α₂) :
    minDenomLen (toLaurentVec α₁) n = minDenomLen (toLaurentVec α₂) n ∧
      stopHorizon (toLaurentVec α₁) n = stopHorizon (toLaurentVec α₂) n ∧
      minDenomPoly (toLaurentVec α₁) n = minDenomPoly (toLaurentVec α₂) n := by
  set D := minDenomLen (toLaurentVec α₁) n
  have hDpos : 1 ≤ D := one_le_minDenomLen (toLaurentVec α₁) n
  have hker_eq : ∀ d ≤ D,
      hankelKernel (toLaurentVec α₁) n d = hankelKernel (toLaurentVec α₂) n d := by
    intro d hd
    refine hankelKernel_eq_of_coeffPrefix_eq (Or.inr (Or.inr ?_)) hpre
    rw [stopHorizon_eq] at hle
    omega
  have hD_eq : D = minDenomLen (toLaurentVec α₂) n := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      have hbot := hankelKernel_eq_bot_of_lt_minDenomLen (toLaurentVec α₁) (not_le.mp hlt)
      rw [hker_eq _ (le_of_lt (not_le.mp hlt))] at hbot
      exact hankelKernel_minDenomLen_ne_bot (toLaurentVec α₂) n hbot
    · rw [minDenomLen_le_iff, ← hker_eq D le_rfl]
      exact hankelKernel_minDenomLen_ne_bot (toLaurentVec α₁) n
  have hstop_eq : stopHorizon (toLaurentVec α₁) n = stopHorizon (toLaurentVec α₂) n := by
    rw [stopHorizon_eq, stopHorizon_eq, ← hD_eq]
  have hpoly_eq : minDenomPoly (toLaurentVec α₁) n = minDenomPoly (toLaurentVec α₂) n := by
    refine minDenomPoly_unique (toLaurentVec α₂) n (minDenomPoly_monic (toLaurentVec α₁) n) ?_
    rw [← hD_eq, ← hker_eq D le_rfl]
    exact minDenomPoly_mem_hankelKernel (toLaurentVec α₁) n
  exact ⟨hD_eq, hstop_eq, hpoly_eq⟩

/-- For every fixed cancellation depth $n$, the horizon $T_n = n + L_r(n) - 1$ is a stopping time
with respect to the coefficient filtration $(\mathcal{F}_N)_{N \ge 0}$. -/
theorem isStoppingTime_stopHorizon (n : ℕ) :
    IsStoppingTime (coeffFiltration F r)
      (fun α ↦ (stopHorizon (toLaurentVec α) n : WithTop ℕ)) := by
  intro N
  change MeasurableSet[coeffFiltration F r N]
    {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) ≤ (N : WithTop ℕ)}
  have heq : {α : Fin r → LaurentSeries.FracIdeal F |
      (stopHorizon (toLaurentVec α) n : WithTop ℕ) ≤ (N : WithTop ℕ)} =
      {α | stopHorizon (toLaurentVec α) n ≤ N} := by
    ext α; simp
  rw [heq]
  refine measurableSet_coeffFiltration_of_eq_on_coeffPrefix fun α₁ α₂ hpre ↦ ?_
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · rw [← (minDenomLen_and_poly_eq_of_stopHorizon_le h₁ hpre).2.1]; exact h₁
  · rw [← (minDenomLen_and_poly_eq_of_stopHorizon_le h₂ hpre.symm).2.1]; exact h₂

/-- Shifting $T_n$ by any deterministic $k \in \mathbb{N}$ yields a stopping time $T_n + k$ for
$(\mathcal{F}_N)_{N \ge 0}$. -/
theorem isStoppingTime_stopHorizon_add (n k : ℕ) :
    IsStoppingTime (coeffFiltration F r)
      (fun α ↦ ((stopHorizon (toLaurentVec α) n + k : ℕ) : WithTop ℕ)) := by
  intro N
  change MeasurableSet[coeffFiltration F r N]
    {α | ((stopHorizon (toLaurentVec α) n + k : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ)}
  by_cases hkN : k ≤ N
  · have heq : {α : Fin r → LaurentSeries.FracIdeal F |
        ((stopHorizon (toLaurentVec α) n + k : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ)} =
        {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) ≤ ((N - k : ℕ) : WithTop ℕ)} := by
      ext α; simp only [Set.mem_ofPred_eq, Nat.cast_le]; omega
    rw [heq]
    exact (coeffFiltration F r).mono (Nat.sub_le N k) _ (isStoppingTime_stopHorizon n (N - k))
  · have heq : {α : Fin r → LaurentSeries.FracIdeal F |
        ((stopHorizon (toLaurentVec α) n + k : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ)} = ∅ := by
      ext α; simp only [Set.mem_ofPred_eq, Nat.cast_le, Set.mem_empty_iff_false, iff_false]; omega
    rw [heq]
    exact @MeasurableSet.empty _ (coeffFiltration F r N)

/-- Criterion for stopped-$\sigma$-algebra measurability for an $\mathbb{N}$-valued stopping time.
-/
theorem measurableSet_stopped_of_nat {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m} {τ : Ω → ℕ}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℕ))) {s : Set Ω}
    (hs : ∀ N : ℕ, MeasurableSet[ℱ N] (s ∩ {ω | τ ω ≤ N})) :
    MeasurableSet[hτ.measurableSpace] s := by
  rw [IsStoppingTime.measurableSet]
  have hcast : ∀ N : ℕ,
      {ω : Ω | (τ ω : WithTop ℕ) ≤ (N : WithTop ℕ)} = {ω | τ ω ≤ N} := fun N ↦ by
    ext ω; simp
  have hunion : s = ⋃ N : ℕ, (s ∩ {ω | τ ω ≤ N}) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨τ ω, h, le_rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  refine ⟨?_, fun N ↦ ?_⟩
  · rw [hunion]
    exact MeasurableSet.iUnion (m := ⨆ t, ℱ t) fun N ↦ le_iSup ℱ.seq N _ (hs N)
  · change MeasurableSet[ℱ N] (s ∩ {ω | (τ ω : WithTop ℕ) ≤ (N : WithTop ℕ)})
    rw [hcast N]
    exact hs N

/-- For every polynomial $Q \in F[t]$ and horizon $N$, the event $\{Q_n = Q\} \cap \{T_n = N\}$
belongs to $\mathcal{F}_N$. -/
theorem measurableSet_minDenomPoly_eq_inter_eq (n N : ℕ) (Q : Polynomial F) :
    MeasurableSet[(coeffFiltration F r) N]
      ({α : Fin r → LaurentSeries.FracIdeal F | minDenomPoly (toLaurentVec α) n = Q} ∩
        {α | stopHorizon (toLaurentVec α) n = N}) := by
  refine measurableSet_coeffFiltration_of_eq_on_coeffPrefix fun α₁ α₂ hpre ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hQ, hT⟩ ↦ ?_, fun ⟨hQ, hT⟩ ↦ ?_⟩
  · obtain ⟨_, hstop, hpoly⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT.le hpre
    exact ⟨hpoly ▸ hQ, hstop ▸ hT⟩
  · obtain ⟨_, hstop, hpoly⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT.le hpre.symm
    exact ⟨hpoly ▸ hQ, hstop ▸ hT⟩

/-- For every polynomial $Q \in F[t]$ and horizon $N$, the event $\{Q_n = Q\} \cap \{T_n \le N\}$
belongs to $\mathcal{F}_N$. -/
theorem measurableSet_minDenomPoly_eq_inter (n N : ℕ) (Q : Polynomial F) :
    MeasurableSet[(coeffFiltration F r) N]
      ({α : Fin r → LaurentSeries.FracIdeal F | minDenomPoly (toLaurentVec α) n = Q} ∩
        {α | stopHorizon (toLaurentVec α) n ≤ N}) := by
  refine measurableSet_coeffFiltration_of_eq_on_coeffPrefix fun α₁ α₂ hpre ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hQ, hT⟩ ↦ ?_, fun ⟨hQ, hT⟩ ↦ ?_⟩
  · obtain ⟨_, hstop, hpoly⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT hpre
    exact ⟨hpoly ▸ hQ, hstop ▸ hT⟩
  · obtain ⟨_, hstop, hpoly⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT hpre.symm
    exact ⟨hpoly ▸ hQ, hstop ▸ hT⟩

/-- The unique monic minimal denominator $Q_n$ is measurable with respect to the stopped
$\sigma$-algebra $\mathcal{F}_{T_n}$ (with the discrete $\sigma$-algebra `⊤` on `Polynomial F`). -/
theorem measurable_minDenomPoly (n : ℕ) :
    @Measurable _ (Polynomial F)
      (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace ⊤
      (fun α ↦ minDenomPoly (toLaurentVec α) n) := by
  intro S _
  refine measurableSet_stopped_of_nat (isStoppingTime_stopHorizon n) fun N ↦ ?_
  refine measurableSet_coeffFiltration_of_eq_on_coeffPrefix fun α₁ α₂ hpre ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hS, hT⟩ ↦ ?_, fun ⟨hS, hT⟩ ↦ ?_⟩
  · obtain ⟨_, hstop, hpoly⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT hpre
    exact ⟨hpoly ▸ hS, hstop ▸ hT⟩
  · obtain ⟨_, hstop, hpoly⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT hpre.symm
    exact ⟨hpoly ▸ hS, hstop ▸ hT⟩

/-- The minimal denominator length $L_r(n)$ is measurable with respect to the stopped
$\sigma$-algebra $\mathcal{F}_{T_n}$. -/
theorem measurable_minDenomLen (n : ℕ) :
    @Measurable _ ℕ
      (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace inferInstance
      (fun α ↦ minDenomLen (toLaurentVec α) n) := by
  intro S _
  refine measurableSet_stopped_of_nat (isStoppingTime_stopHorizon n) fun N ↦ ?_
  refine measurableSet_coeffFiltration_of_eq_on_coeffPrefix fun α₁ α₂ hpre ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hS, hT⟩ ↦ ?_, fun ⟨hS, hT⟩ ↦ ?_⟩
  · obtain ⟨hD, hstop, _⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT hpre
    exact ⟨hD ▸ hS, hstop ▸ hT⟩
  · obtain ⟨hD, hstop, _⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT hpre.symm
    exact ⟨hD ▸ hS, hstop ▸ hT⟩

/-- The dimension slack $\mathcal{S}_n^{(r)} = rn + 1 - L_r(n)$ is measurable with respect to the
stopped $\sigma$-algebra $\mathcal{F}_{T_n}$. -/
theorem measurable_dimSlack (n : ℕ) :
    @Measurable _ ℕ
      (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace inferInstance
      (fun α ↦ dimSlack (toLaurentVec α) n) := by
  have hfun : (fun α : Fin r → LaurentSeries.FracIdeal F ↦ dimSlack (toLaurentVec α) n) =
      (fun d : ℕ ↦ r * n + 1 - d) ∘ (fun α ↦ minDenomLen (toLaurentVec α) n) := by
    ext α; exact dimSlack_eq (toLaurentVec α) n
  rw [hfun]
  exact Measurable.of_discrete.comp (measurable_minDenomLen n)

/-- The next residual vector $\rho_n^{(r)}$ is measurable with respect to the shifted stopped
$\sigma$-algebra $\mathcal{F}_{T_n + 1}$ (into the discrete $\sigma$-algebra `⊤` on `Fin r → F`).
-/
theorem measurable_residualVec (n : ℕ) :
    @Measurable _ (Fin r → F)
      (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace ⊤
      (fun α ↦ residualVec (toLaurentVec α) n) := by
  have hres_eq : ∀ {N : ℕ} {α₁ α₂ : Fin r → LaurentSeries.FracIdeal F},
      stopHorizon (toLaurentVec α₁) n + 1 ≤ N →
      coeffPrefix N α₁ = coeffPrefix N α₂ →
      residualVec (toLaurentVec α₁) n = residualVec (toLaurentVec α₂) n := by
    intro N α₁ α₂ hT1 hpre
    have hT : stopHorizon (toLaurentVec α₁) n ≤ N := by omega
    obtain ⟨hD, _, hQ⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT hpre
    set d := minDenomLen (toLaurentVec α₁) n
    have hd_pos : 1 ≤ d := one_le_minDenomLen (toLaurentVec α₁) n
    have hnd_le : n + d ≤ N := by
      have hadd := stopHorizon_add_one_eq (toLaurentVec α₁) n
      change stopHorizon (toLaurentVec α₁) n + 1 = n + d at hadd
      omega
    ext i
    rw [residualVec_apply_eq_add_sum (toLaurentVec α₁) n rfl i,
      residualVec_apply_eq_add_sum (toLaurentVec α₂) n hD.symm i, hQ,
      coeff_toLaurentVec_eq_of_coeffPrefix_eq hpre i (by omega) hnd_le]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [coeff_toLaurentVec_eq_of_coeffPrefix_eq hpre i (by omega) (by omega)]
  intro S _
  refine measurableSet_stopped_of_nat (isStoppingTime_stopHorizon_add n 1) fun N ↦ ?_
  refine measurableSet_coeffFiltration_of_eq_on_coeffPrefix fun α₁ α₂ hpre ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hS, hT1⟩ ↦ ?_, fun ⟨hS, hT1⟩ ↦ ?_⟩
  · obtain ⟨_, hstop, _⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le (n := n) (by omega) hpre
    exact ⟨hres_eq hT1 hpre ▸ hS, by omega⟩
  · obtain ⟨_, hstop, _⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le (n := n) (by omega) hpre.symm
    exact ⟨hres_eq hT1 hpre.symm ▸ hS, by omega⟩

end StoppingTime

section FreshResidual

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

/-- Fresh-vector stopping-time identity: for any event $A \in \mathcal{F}_{T_n}$ and any vector
$a \in F^r$, the stopped fresh coefficient vector $\boldsymbol{u}_{T_n + 1}$ satisfies
$\mathbb{P}(A \cap \{\boldsymbol{u}_{T_n + 1} = a\}) = q^{-r} \mathbb{P}(A)$. -/
theorem haarProd_inter_fresh_coeffVec (n : ℕ)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace] A)
    (a : Fin r → F) :
    haarProd F r
        (A ∩ {α | (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n)) = a}) =
      ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ * haarProd F r A := by
  let hτ := isStoppingTime_stopHorizon (F := F) (r := r) n
  have hAN_filt : ∀ N : ℕ,
      MeasurableSet[(coeffFiltration F r) N] (A ∩ {α | stopHorizon (toLaurentVec α) n = N}) := by
    intro N
    have hmem : MeasurableSet[hτ.measurableSpace]
        (A ∩ {α | (fun β ↦ (stopHorizon (toLaurentVec β) n : WithTop ℕ)) α = (N : WithTop ℕ)}) :=
      hA.inter (hτ.measurableSet_eq_of_countable' N)
    have hfilt := (hτ.measurableSet_inter_eq_iff A N).mp hmem
    convert hfilt using 2
    ext α; simp
  have hAN_meas : ∀ N : ℕ,
      MeasurableSet (A ∩ {α | stopHorizon (toLaurentVec α) n = N}) :=
    fun N ↦ (coeffFiltration F r).le N _ (hAN_filt N)
  have hAnext_meas : ∀ N : ℕ,
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
        (fun i ↦ (α i).coeffNat N) = a} := by
    intro N
    have heq : {α : Fin r → LaurentSeries.FracIdeal F | (fun i ↦ (α i).coeffNat N) = a} =
        ⋂ i : Fin r, (fun α : Fin r → LaurentSeries.FracIdeal F ↦ α i) ⁻¹'
          {x : LaurentSeries.FracIdeal F | x.coeffNat N = a i} := by
      ext α; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply i) (LaurentSeries.FracIdeal.measurableSet_coeffNat_eq N (a i))
  have hA_union : A = ⋃ N : ℕ, (A ∩ {α | stopHorizon (toLaurentVec α) n = N}) := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨stopHorizon (toLaurentVec α) n, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hinter_union :
      A ∩ {α | (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n)) = a} =
      ⋃ N : ℕ, ((A ∩ {α | stopHorizon (toLaurentVec α) n = N}) ∩
        {α | (fun i ↦ (α i).coeffNat N) = a}) := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨h, ha⟩ ↦ ⟨stopHorizon (toLaurentVec α) n, ⟨h, rfl⟩, ha⟩,
      fun ⟨N, ⟨h, hN⟩, ha⟩ ↦ ⟨h, by rwa [hN]⟩⟩
  have hdisj : Pairwise fun N₁ N₂ : ℕ ↦ Disjoint
      (A ∩ {α : Fin r → LaurentSeries.FracIdeal F | stopHorizon (toLaurentVec α) n = N₁})
      (A ∩ {α : Fin r → LaurentSeries.FracIdeal F | stopHorizon (toLaurentVec α) n = N₂}) := by
    intro N₁ N₂ hne
    exact Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  have hdisj_inter : Pairwise fun N₁ N₂ : ℕ ↦ Disjoint
      ((A ∩ {α : Fin r → LaurentSeries.FracIdeal F | stopHorizon (toLaurentVec α) n = N₁}) ∩
        {α | (fun i ↦ (α i).coeffNat N₁) = a})
      ((A ∩ {α : Fin r → LaurentSeries.FracIdeal F | stopHorizon (toLaurentVec α) n = N₂}) ∩
        {α | (fun i ↦ (α i).coeffNat N₂) = a}) := by
    intro N₁ N₂ hne
    exact (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [hinter_union, measure_iUnion hdisj_inter (fun N ↦ (hAN_meas N).inter (hAnext_meas N))]
  simp_rw [haarProd_inter_coeffNat_eq (hAN_filt _) a, ENNReal.tsum_mul_left]
  rw [← measure_iUnion hdisj hAN_meas, ← hA_union]

private noncomputable def knownResidualSum (α : Fin r → LaurentSeries F) (n : ℕ) : Fin r → F :=
  fun i ↦ ∑ k ∈ Finset.range (minDenomLen α n - 1),
    (minDenomPoly α n).coeff k * (α i).coeff (((n + 1 + k : ℕ) : ℤ))

omit [Fintype F] in
private theorem residualVec_toLaurentVec_eq_fresh_add_known (n : ℕ)
    (α : Fin r → LaurentSeries.FracIdeal F) :
    residualVec (toLaurentVec α) n =
      (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n)) +
        knownResidualSum (toLaurentVec α) n := by
  ext i
  rw [Pi.add_apply, residualVec_apply_eq_add_sum (toLaurentVec α) n rfl i, knownResidualSum]
  congr 1
  have hcast : (((n + minDenomLen (toLaurentVec α) n : ℕ) : ℤ)) =
      (stopHorizon (toLaurentVec α) n : ℤ) + 1 := by
    have hadd := stopHorizon_add_one_eq (toLaurentVec α) n
    omega
  rw [toLaurentVec_apply, hcast, ← LaurentSeries.FracIdeal.coeffNat_def]

private theorem measurableSet_knownResidualSum_eq (n : ℕ) (b : Fin r → F) :
    MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace]
      {α : Fin r → LaurentSeries.FracIdeal F | knownResidualSum (toLaurentVec α) n = b} := by
  refine measurableSet_stopped_of_nat (isStoppingTime_stopHorizon n) fun N ↦ ?_
  refine measurableSet_coeffFiltration_of_eq_on_coeffPrefix fun α₁ α₂ hpre ↦ ?_
  have hknown_eq : ∀ {β₁ β₂ : Fin r → LaurentSeries.FracIdeal F},
      stopHorizon (toLaurentVec β₁) n ≤ N →
      coeffPrefix N β₁ = coeffPrefix N β₂ →
      knownResidualSum (toLaurentVec β₁) n = knownResidualSum (toLaurentVec β₂) n := by
    intro β₁ β₂ hT hpre'
    obtain ⟨hD, _, hQ⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT hpre'
    ext i
    simp only [knownResidualSum, ← hD, hQ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hle : n + 1 + k ≤ N := by
      rw [stopHorizon_eq] at hT
      have := one_le_minDenomLen (toLaurentVec β₁) n
      omega
    rw [coeff_toLaurentVec_eq_of_coeffPrefix_eq hpre' i (by omega) hle]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hb, hT⟩ ↦ ?_, fun ⟨hb, hT⟩ ↦ ?_⟩
  · obtain ⟨_, hstop, _⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT hpre
    exact ⟨hknown_eq hT hpre ▸ hb, hstop ▸ hT⟩
  · obtain ⟨_, hstop, _⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le hT hpre.symm
    exact ⟨hknown_eq hT hpre.symm ▸ hb, hstop ▸ hT⟩

/-- Stopped-event factorization for the residual vector $\rho_n^{(r)}$: for every
$A \in \mathcal{F}_{T_n}$ and $a \in F^r$,
$\mathbb{P}(A \cap \{\rho_n^{(r)} = a\}) = q^{-r} \mathbb{P}(A)$. -/
theorem haarProd_inter_residualVec_eq (n : ℕ)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace] A)
    (a : Fin r → F) :
    haarProd F r (A ∩ {α | residualVec (toLaurentVec α) n = a}) =
      ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ * haarProd F r A := by
  classical
  let hτ := isStoppingTime_stopHorizon (F := F) (r := r) n
  have hAb_stopped : ∀ b : Fin r → F,
      MeasurableSet[hτ.measurableSpace]
        (A ∩ {α | knownResidualSum (toLaurentVec α) n = b}) :=
    fun b ↦ hA.inter (measurableSet_knownResidualSum_eq n b)
  have hAb_meas : ∀ b : Fin r → F,
      MeasurableSet (A ∩ {α | knownResidualSum (toLaurentVec α) n = b}) :=
    fun b ↦ hτ.measurableSpace_le _ (hAb_stopped b)
  have hres_meas : MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
      residualVec (toLaurentVec α) n = a} :=
    (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace_le _
      (@measurable_residualVec F _ _ r n {a} trivial)
  have hA_union : A = ⋃ b ∈ (Finset.univ : Finset (Fin r → F)),
      (A ∩ {α | knownResidualSum (toLaurentVec α) n = b}) := by
    ext α; simp
  have hdisj : ((Finset.univ : Finset (Fin r → F)) : Set (Fin r → F)).PairwiseDisjoint
      (fun b ↦ A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
        knownResidualSum (toLaurentVec α) n = b}) := by
    intro b₁ _ b₂ _ hne
    exact Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  have hdisj_inter : ((Finset.univ : Finset (Fin r → F)) : Set (Fin r → F)).PairwiseDisjoint
      (fun b ↦ (A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
        knownResidualSum (toLaurentVec α) n = b}) ∩
        {α | residualVec (toLaurentVec α) n = a}) := by
    intro b₁ hb₁ b₂ hb₂ hne
    exact (hdisj hb₁ hb₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hrewrite : ∀ b : Fin r → F,
      (A ∩ {α : Fin r → LaurentSeries.FracIdeal F | knownResidualSum (toLaurentVec α) n = b}) ∩
        {α | residualVec (toLaurentVec α) n = a} =
      (A ∩ {α : Fin r → LaurentSeries.FracIdeal F | knownResidualSum (toLaurentVec α) n = b}) ∩
        {α | (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n)) = a - b} := by
    intro b; ext α
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun ⟨_, hb⟩ ↦ ?_
    rw [residualVec_toLaurentVec_eq_fresh_add_known, hb, eq_sub_iff_add_eq]
  conv_lhs => rw [hA_union, Set.iUnion₂_inter]
  rw [measure_biUnion_finset hdisj_inter (fun b _ ↦ (hAb_meas b).inter hres_meas)]
  conv_rhs => rw [hA_union, measure_biUnion_finset hdisj (fun b _ ↦ hAb_meas b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hrewrite b, haarProd_inter_fresh_coeffVec n (hAb_stopped b) (a - b)]

/-- Unconditional uniform point-mass formula $\mathbb{P}(\rho_n^{(r)} = a) = q^{-r}$. -/
theorem haarProd_residualVec_eq (n : ℕ) (a : Fin r → F) :
    haarProd F r {α | residualVec (toLaurentVec α) n = a} =
      ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ := by
  simpa using haarProd_inter_residualVec_eq (F := F) (r := r) n
    (@MeasurableSet.univ _ (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace) a

/-- Almost-sure conditional uniformity of the residual vector $\rho_n^{(r)}$ given the stopped
$\sigma$-algebra $\mathcal{F}_{T_n}$:
$\mathbb{P}(\rho_n^{(r)} = a \mid \mathcal{F}_{T_n}) = q^{-r}$. -/
theorem condExp_residualVec_eq (n : ℕ) (a : Fin r → F) :
    (haarProd F r)[Set.indicator {α | residualVec (toLaurentVec α) n = a}
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ)) |
        (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace] =ᵐ[haarProd F r]
      fun _ ↦ ((Fintype.card F : ℝ) ^ r)⁻¹ := by
  let hτ := isStoppingTime_stopHorizon (F := F) (r := r) n
  have hm := hτ.measurableSpace_le
  have _ : @SigmaFinite _ hτ.measurableSpace ((haarProd F r).trim hm) :=
    @IsFiniteMeasure.toSigmaFinite _ hτ.measurableSpace ((haarProd F r).trim hm)
      ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ hτ.measurableSpace)]
          exact measure_lt_top _ _⟩
  have hE_meas : MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
      residualVec (toLaurentVec α) n = a} :=
    (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace_le _
      (@measurable_residualVec F _ _ r n {a} trivial)
  have hf_int : Integrable
      (Set.indicator {α : Fin r → LaurentSeries.FracIdeal F | residualVec (toLaurentVec α) n = a}
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ))) (haarProd F r) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun s _ hs_lt ↦ integrableOn_const (hs := hs_lt.ne)) ?_
    stronglyMeasurable_const.aestronglyMeasurable
  intro s hs _
  rw [setIntegral_const, smul_eq_mul,
    setIntegral_indicator hE_meas, setIntegral_one_eq_measureReal]
  simp only [Measure.real_def]
  rw [haarProd_inter_residualVec_eq n hs a, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, mul_comm]

/-- Almost-sure conditional persistence probability
$\mathbb{P}(\rho_n^{(r)} = 0 \mid \mathcal{F}_{T_n}) = q^{-r}$. -/
theorem condExp_residualVec_eq_zero (n : ℕ) :
    (haarProd F r)[Set.indicator {α | residualVec (toLaurentVec α) n = 0}
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ)) |
        (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace] =ᵐ[haarProd F r]
      fun _ ↦ ((Fintype.card F : ℝ) ^ r)⁻¹ :=
  condExp_residualVec_eq n 0

end FreshResidual

end Papers.arxiv_2608_06299
