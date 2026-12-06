module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Navid Safaei, "Weighted
   Generalizations of Zagier's Phenomenon", arXiv:2609.24469, https://arxiv.org/abs/2609.24469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24469.IntegralQuadratics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Data.Rat.NumDenDvd

/-!
# Finite Families of Orbits and Zagier's Constancy Result

Formalizes Section 4 (`sec:applications`: Finite families and Zagier's result) of Grozev and
Safaei, *Weighted Generalizations of Zagier's Phenomenon* (`arXiv:2609.24469`):

- `DistinctOrbits`, `familyTsum`, `familyCosetTsum`, convergence, boundedness, evenness,
  `1`-periodicity, continuity, functional equations, and `familyCosetTsum_eq_tsum_orbitUnion`.
- `ZagierOrbitClass`, `zagierRep`, `zagierFormEquiv`, `zagierSum`, `zagierWeightedSum`,
  `zagierSum_eq_weighted`, `zagier_constancy_weighted`, and `zagier_constancy`.

## Source correspondence

`Weighted_Generalizations_Zagier_Phenomenon.tex`
(`sec:applications`, "Finite families" and "Zagier's result").

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24469

open Filter Matrix Topology TauCeti
open scoped MatrixGroups

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Finite Families of Distinct Orbits -/

/-- Distinct normalized `PGL₂(ℤ)`-orbits condition for a family of piecewise polynomials. -/
def DistinctOrbits {ι : Type*} {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ γ₁ γ₂ : PGL2Z,
    normTransform (r i) (P i) (hP i).asympLimit γ₁ ≠
      normTransform (r j) (P j) (hP j).asympLimit γ₂

theorem distinctOrbits_def {ι : Type*} {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) :
    DistinctOrbits hP ↔
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ γ₁ γ₂ : PGL2Z,
        normTransform (r i) (P i) (hP i).asympLimit γ₁ ≠
          normTransform (r j) (P j) (hP j).asympLimit γ₂ :=
  Iff.rfl

/-- Finite sum of non-aggregated orbit series `∑_{i ∈ s} T_{λ_i, P_i}(x)`. -/
noncomputable def familyTsum {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i))
    (lam : ι → PGL2Z → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, Tsum (hP i) (lam i) x

theorem familyTsum_def {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i))
    (lam : ι → PGL2Z → ℝ → ℝ) (x : ℝ) :
    familyTsum s hP lam x = ∑ i ∈ s, Tsum (hP i) (lam i) x := by rfl

theorem familyTsum_nonneg {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ι → PGL2Z → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ γ x, 0 ≤ lam i γ x) (x : ℝ) : 0 ≤ familyTsum s hP lam x := by
  rw [familyTsum_def]; exact Finset.sum_nonneg fun i hi ↦ Tsum_nonneg (hP i) (hlam i hi) x

theorem familyTsum_summable {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ι → PGL2Z → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ γ x, 0 ≤ lam i γ x) (hcomp : ∀ i ∈ s, IsCompatibleWeight (lam i))
    (h1 : ∀ i ∈ s, HasProp1 (hP i) (lam i)) (h2 : ∀ i ∈ s, HasProp2 (hP i) (lam i))
    (h3 : ∀ i ∈ s, HasProp3 (hP i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      (∀ i ∈ s, Summable (fun γ : PGL2Z ↦
        lam i γ x * max (normTransform (r i) (P i) (hP i).asympLimit γ x) 0)) ∧
      familyTsum s hP lam x ≤ C := by
  choose Cfn hCfn using fun i : s ↦ summable_Tsum (hP i.1) (hlam i.1 i.2)
    (hcomp i.1 i.2) (h1 i.1 i.2) (h2 i.1 i.2) (h3 i.1 i.2)
  refine ⟨∑ i : s, Cfn i, Finset.sum_nonneg fun i _ ↦ (hCfn i).1, fun x ↦
    ⟨fun i hi ↦ ((hCfn ⟨i, hi⟩).2 x).1, ?_⟩⟩
  rw [familyTsum_def, ← Finset.sum_coe_sort s]
  exact Finset.sum_le_sum fun i _ ↦ ((hCfn i).2 x).2

theorem familyTsum_bdd {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ι → PGL2Z → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ γ x, 0 ≤ lam i γ x) (hcomp : ∀ i ∈ s, IsCompatibleWeight (lam i))
    (h1 : ∀ i ∈ s, HasProp1 (hP i) (lam i)) (h2 : ∀ i ∈ s, HasProp2 (hP i) (lam i))
    (h3 : ∀ i ∈ s, HasProp3 (hP i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |familyTsum s hP lam x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := familyTsum_summable s hP hlam hcomp h1 h2 h3
  exact ⟨C, hC0, fun x ↦ by rw [abs_of_nonneg (familyTsum_nonneg s hP hlam x)]; exact (hC x).2⟩

theorem familyTsum_even {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ι → PGL2Z → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ γ x, 0 ≤ lam i γ x) (hcomp : ∀ i ∈ s, IsCompatibleWeight (lam i))
    (h1 : ∀ i ∈ s, HasProp1 (hP i) (lam i)) (h2 : ∀ i ∈ s, HasProp2 (hP i) (lam i))
    (h3 : ∀ i ∈ s, HasProp3 (hP i)) (x : ℝ) :
    familyTsum s hP lam (-x) = familyTsum s hP lam x := by
  rw [familyTsum_def, familyTsum_def]
  exact Finset.sum_congr rfl fun i hi ↦
    Tsum_neg (hP i) (hlam i hi) (hcomp i hi) (h1 i hi) (h2 i hi) (h3 i hi) x

theorem familyTsum_add_one {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ι → PGL2Z → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ γ x, 0 ≤ lam i γ x) (hcomp : ∀ i ∈ s, IsCompatibleWeight (lam i))
    (h1 : ∀ i ∈ s, HasProp1 (hP i) (lam i)) (h2 : ∀ i ∈ s, HasProp2 (hP i) (lam i))
    (h3 : ∀ i ∈ s, HasProp3 (hP i)) (x : ℝ) :
    familyTsum s hP lam (x + 1) = familyTsum s hP lam x := by
  rw [familyTsum_def, familyTsum_def]
  exact Finset.sum_congr rfl fun i hi ↦
    Tsum_add_one (hP i) (hlam i hi) (hcomp i hi) (h1 i hi) (h2 i hi) (h3 i hi) x

theorem continuous_familyTsum {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ι → PGL2Z → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ γ x, 0 ≤ lam i γ x) (hcomp : ∀ i ∈ s, IsCompatibleWeight (lam i))
    (h1 : ∀ i ∈ s, HasProp1 (hP i) (lam i)) (h2 : ∀ i ∈ s, HasProp2 (hP i) (lam i))
    (h3 : ∀ i ∈ s, HasProp3 (hP i)) : Continuous (familyTsum s hP lam) := by
  rw [show familyTsum s hP lam = fun x ↦ ∑ i ∈ s, Tsum (hP i) (lam i) x from
    funext (familyTsum_def s hP lam)]
  exact continuous_finset_sum' s fun i hi ↦
    continuous_Tsum (hP i) (hlam i hi) (hcomp i hi) (h1 i hi) (h2 i hi) (h3 i hi)

theorem familyTsum_inv_sub {ι : Type*} (s : Finset ι) {r : ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly r (P i)) {lam : ι → PGL2Z → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ γ x, 0 ≤ lam i γ x) (hcomp : ∀ i ∈ s, IsCompatibleWeight (lam i))
    (h1 : ∀ i ∈ s, HasProp1 (hP i) (lam i)) (h2 : ∀ i ∈ s, HasProp2 (hP i) (lam i))
    (h3 : ∀ i ∈ s, HasProp3 (hP i)) {x : ℝ} (hx : x ≠ 0) :
    x ^ (2 * r) * familyTsum s hP lam (1 / x) - familyTsum s hP lam x =
      -∑ i ∈ s, Rsum (hP i) (lam i) x := by
  rw [familyTsum_def, familyTsum_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi ↦
    Tsum_inv_sub (hP i) (hlam i hi) (hcomp i hi) (h1 i hi) (h2 i hi) (h3 i hi) hx

/-- Finite sum of aggregated coset orbit series `∑_{i ∈ s} T_{λ_i, P_i}(x)`. -/
noncomputable def familyCosetTsum {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i))
    (lam : ∀ i, RightCoset (hP i) → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, cosetTsum (hP i) (lam i) x

theorem familyCosetTsum_def {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i))
    (lam : ∀ i, RightCoset (hP i) → ℝ → ℝ) (x : ℝ) :
    familyCosetTsum s hP lam x = ∑ i ∈ s, cosetTsum (hP i) (lam i) x := by rfl

theorem familyCosetTsum_nonneg {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ∀ i, RightCoset (hP i) → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ c x, 0 ≤ lam i c x) (x : ℝ) : 0 ≤ familyCosetTsum s hP lam x := by
  rw [familyCosetTsum_def]; exact Finset.sum_nonneg fun i hi ↦ cosetTsum_nonneg (hP i) (hlam i hi) x

theorem familyCosetTsum_summable {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ∀ i, RightCoset (hP i) → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ c x, 0 ≤ lam i c x)
    (hcomp : ∀ i ∈ s, IsCompatibleCosetWeight (hP i) (lam i))
    (h1 : ∀ i ∈ s, HasCosetProp1 (hP i) (lam i)) (h3 : ∀ i ∈ s, HasCosetProp3 (hP i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      (∀ i ∈ s, Summable (fun c : RightCoset (hP i) ↦
        lam i c x * max (cosetNormTransform (hP i) c x) 0)) ∧
      familyCosetTsum s hP lam x ≤ C := by
  choose Cfn hCfn using fun i : s ↦ summable_cosetTsum (hP i.1) (hlam i.1 i.2)
    (hcomp i.1 i.2) (h1 i.1 i.2) (h3 i.1 i.2)
  refine ⟨∑ i : s, Cfn i, Finset.sum_nonneg fun i _ ↦ (hCfn i).1, fun x ↦
    ⟨fun i hi ↦ ((hCfn ⟨i, hi⟩).2 x).1, ?_⟩⟩
  rw [familyCosetTsum_def, ← Finset.sum_coe_sort s]
  exact Finset.sum_le_sum fun i _ ↦ ((hCfn i).2 x).2

theorem familyCosetTsum_bdd {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ∀ i, RightCoset (hP i) → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ c x, 0 ≤ lam i c x)
    (hcomp : ∀ i ∈ s, IsCompatibleCosetWeight (hP i) (lam i))
    (h1 : ∀ i ∈ s, HasCosetProp1 (hP i) (lam i)) (h3 : ∀ i ∈ s, HasCosetProp3 (hP i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |familyCosetTsum s hP lam x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := familyCosetTsum_summable s hP hlam hcomp h1 h3
  exact ⟨C, hC0, fun x ↦ by
    rw [abs_of_nonneg (familyCosetTsum_nonneg s hP hlam x)]; exact (hC x).2⟩

theorem familyCosetTsum_even {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ∀ i, RightCoset (hP i) → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ c x, 0 ≤ lam i c x)
    (hcomp : ∀ i ∈ s, IsCompatibleCosetWeight (hP i) (lam i))
    (h1 : ∀ i ∈ s, HasCosetProp1 (hP i) (lam i)) (h3 : ∀ i ∈ s, HasCosetProp3 (hP i))
    (x : ℝ) : familyCosetTsum s hP lam (-x) = familyCosetTsum s hP lam x := by
  rw [familyCosetTsum_def, familyCosetTsum_def]
  exact Finset.sum_congr rfl fun i hi ↦
    cosetTsum_neg (hP i) (hlam i hi) (hcomp i hi) (h1 i hi) (h3 i hi) x

theorem familyCosetTsum_add_one {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ∀ i, RightCoset (hP i) → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ c x, 0 ≤ lam i c x)
    (hcomp : ∀ i ∈ s, IsCompatibleCosetWeight (hP i) (lam i))
    (h1 : ∀ i ∈ s, HasCosetProp1 (hP i) (lam i)) (h3 : ∀ i ∈ s, HasCosetProp3 (hP i))
    (x : ℝ) : familyCosetTsum s hP lam (x + 1) = familyCosetTsum s hP lam x := by
  rw [familyCosetTsum_def, familyCosetTsum_def]
  exact Finset.sum_congr rfl fun i hi ↦
    cosetTsum_add_one (hP i) (hlam i hi) (hcomp i hi) (h1 i hi) (h3 i hi) x

theorem continuous_familyCosetTsum {ι : Type*} (s : Finset ι) {r : ι → ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly (r i) (P i)) {lam : ∀ i, RightCoset (hP i) → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ c x, 0 ≤ lam i c x)
    (hcomp : ∀ i ∈ s, IsCompatibleCosetWeight (hP i) (lam i))
    (h1 : ∀ i ∈ s, HasCosetProp1 (hP i) (lam i)) (h3 : ∀ i ∈ s, HasCosetProp3 (hP i)) :
    Continuous (familyCosetTsum s hP lam) := by
  rw [show familyCosetTsum s hP lam = fun x ↦ ∑ i ∈ s, cosetTsum (hP i) (lam i) x from
    funext (familyCosetTsum_def s hP lam)]
  exact continuous_finset_sum' s fun i hi ↦
    continuous_cosetTsum (hP i) (hlam i hi) (hcomp i hi) (h1 i hi) (h3 i hi)

theorem familyCosetTsum_inv_sub {ι : Type*} (s : Finset ι) {r : ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly r (P i)) {lam : ∀ i, RightCoset (hP i) → ℝ → ℝ}
    (hlam : ∀ i ∈ s, ∀ c x, 0 ≤ lam i c x)
    (hcomp : ∀ i ∈ s, IsCompatibleCosetWeight (hP i) (lam i))
    (h1 : ∀ i ∈ s, HasCosetProp1 (hP i) (lam i)) (h3 : ∀ i ∈ s, HasCosetProp3 (hP i))
    {x : ℝ} (hx : x ≠ 0) :
    x ^ (2 * r) * familyCosetTsum s hP lam (1 / x) - familyCosetTsum s hP lam x =
      -∑ i ∈ s, cosetRsum (hP i) (lam i) x := by
  rw [familyCosetTsum_def, familyCosetTsum_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi ↦
    cosetTsum_inv_sub (hP i) (hlam i hi) (hcomp i hi) (h1 i hi) (h3 i hi) hx

private lemma const_isCompatibleCosetWeight {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (a : ℝ) : IsCompatibleCosetWeight hP (fun _ _ ↦ a) := by
  rw [isCompatibleCosetWeight_def]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

private lemma const_hasCosetProp1 {r : ℕ} {P : ℝ → ℝ}
    (hP : IsTwoRootPiecewisePoly r P) (a : ℝ) : HasCosetProp1 hP (fun _ _ ↦ a) := by
  rw [hasCosetProp1_def]; exact fun c ↦ continuous_const.mul (continuous_cosetNormTransform hP c)

private lemma cosetNormTransform_surjInv {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (c : RightCoset hP) (x : ℝ) :
    cosetNormTransform hP c x =
      normTransform r P hP.asympLimit (Function.surjInv (toCoset_surjective hP) c) x := by
  conv_lhs => rw [← Function.surjInv_eq (toCoset_surjective hP) c]
  rw [cosetNormTransform_toCoset]

/-- Orbit-union partition identity for a finite family with distinct orbits and unit weights. -/
theorem familyCosetTsum_eq_tsum_orbitUnion {ι : Type*} (s : Finset ι) {r : ℕ} {P : ι → ℝ → ℝ}
    (hP : ∀ i, IsTwoRootPiecewisePoly r (P i)) (hdisj : DistinctOrbits hP)
    (h3 : ∀ i ∈ s, HasCosetProp3 (hP i)) (x : ℝ) :
    Summable (fun f : {f : ℝ → ℝ //
        ∃ i ∈ s, ∃ γ : PGL2Z, f = normTransform r (P i) (hP i).asympLimit γ} ↦
      max (f.1 x) 0) ∧
      familyCosetTsum s hP (fun _ _ _ ↦ 1) x =
        ∑' f : {f : ℝ → ℝ //
          ∃ i ∈ s, ∃ γ : PGL2Z, f = normTransform r (P i) (hP i).asympLimit γ},
          max (f.1 x) 0 := by
  classical
  let Orbit := {f : ℝ → ℝ //
    ∃ i ∈ s, ∃ γ : PGL2Z, f = normTransform r (P i) (hP i).asympLimit γ}
  let toOrb : (Σ i : s, RightCoset (hP i.1)) → Orbit := fun p ↦
    ⟨cosetNormTransform (hP p.1.1) p.2, p.1.1, p.1.2,
      Function.surjInv (toCoset_surjective (hP p.1.1)) p.2,
      funext (cosetNormTransform_surjInv (hP p.1.1) p.2)⟩
  have hbij : Function.Bijective toOrb := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i₁, hi₁⟩, c₁⟩ ⟨⟨i₂, hi₂⟩, c₂⟩ h
      have hfn : cosetNormTransform (hP i₁) c₁ = cosetNormTransform (hP i₂) c₂ :=
        congrArg Subtype.val h
      by_cases hij : i₁ = i₂
      · subst hij; congr 1; exact cosetNormTransform_injective (hP i₁) hfn
      · exfalso
        obtain ⟨γ₁, rfl⟩ := toCoset_surjective (hP i₁) c₁
        obtain ⟨γ₂, rfl⟩ := toCoset_surjective (hP i₂) c₂
        apply (distinctOrbits_def hP).mp hdisj hij γ₁ γ₂
        funext y; simpa [cosetNormTransform_toCoset] using congrFun hfn y
    · rintro ⟨f, i, hi, γ, rfl⟩
      refine ⟨⟨⟨i, hi⟩, toCoset (hP i) γ⟩, ?_⟩
      ext y; simp [toOrb, cosetNormTransform_toCoset]
  let e := Equiv.ofBijective toOrb hbij
  have hsig : Summable (fun p : (Σ i : s, RightCoset (hP i.1)) ↦
      max (cosetNormTransform (hP p.1.1) p.2 x) 0) :=
    (summable_sigma_of_nonneg fun _ ↦ le_max_right _ _).mpr ⟨fun i ↦ by
      obtain ⟨_, _, hC⟩ := summable_cosetTsum (hP i.1) (fun _ _ ↦ zero_le_one)
        (const_isCompatibleCosetWeight (hP i.1) 1) (const_hasCosetProp1 (hP i.1) 1) (h3 i.1 i.2)
      simpa using (hC x).1, Summable.of_finite⟩
  have hterm : (fun p : (Σ i : s, RightCoset (hP i.1)) ↦ max ((e p).1 x) 0) =
      fun p ↦ max (cosetNormTransform (hP p.1.1) p.2 x) 0 := rfl
  refine ⟨e.summable_iff.mp (by rw [Function.comp_def]; simpa [hterm] using hsig), ?_⟩
  rw [← e.tsum_eq, hterm, hsig.tsum_sigma' (hsig.sigma_factor), tsum_fintype,
    familyCosetTsum_def, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [cosetTsum_def]; simp only [one_mul]

/-! ### Orbit Equivalence of Integral Binary Quadratic Forms -/

private noncomputable def zagierSeedReps (D : ℤ) : Finset (BinaryQuadraticForm ℤ) :=
  ((BinaryQuadraticForm.gaussReducedForms D).image
    fun f ↦ if f.a < 0 then f else ModularGroup.S • f).filter
      fun q ↦ q.discrim = D ∧ q.a < 0

private lemma normBQF_eq_pglBQFAction_of_neg {Q : BinaryQuadraticForm ℤ}
    (hDpos : 0 < Q.discrim) (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0)
    {γ : PGL2Z} (hneg : (pglBQFAction γ Q).a < 0) : normBQF γ Q = pglBQFAction γ Q := by
  apply quadFun_injective; funext x
  have heps : epsSign 1 (quadFun Q) (isTwoRoot_quadFun hDpos hDns ha).asympLimit γ = 1 := by
    rw [epsSign_def, asympLimit_quadFun hDpos hDns ha, pglAsymp_quadFun]
    simp [show ((pglBQFAction γ Q).a : ℝ) < 0 by exact_mod_cast hneg]
  rw [← normTransform_quadFun hDpos hDns ha γ x, normTransform_def, heps, one_mul,
    asympLimit_quadFun hDpos hDns ha, pglAction_quadFun]

private lemma normBQF_one {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) : normBQF 1 Q = Q := by
  apply quadFun_injective; funext x
  rw [← normTransform_quadFun hDpos hDns ha 1 x, normTransform_one]

private lemma normBQF_mul {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) (γ σ : PGL2Z) :
    normBQF σ (normBQF γ Q) = normBQF (γ * σ) Q := by
  let Q₁ := normBQF γ Q
  have hD₁pos : 0 < Q₁.discrim := by rw [discrim_normBQF]; exact hDpos
  have hD₁ns : ¬ IsSquare Q₁.discrim := by rw [discrim_normBQF]; exact hDns
  have ha₁ : Q₁.a < 0 := normBQF_a_neg hDns γ
  let hQ := isTwoRoot_quadFun hDpos hDns ha
  let hQ₁ := isTwoRoot_quadFun hD₁pos hD₁ns ha₁
  have hnt : normTransform 1 (quadFun Q) hQ.asympLimit γ = quadFun Q₁ :=
    funext (normTransform_quadFun hDpos hDns ha γ)
  have hlim : epsSign 1 (quadFun Q) hQ.asympLimit γ * pglAsymp 1 (quadFun Q) hQ.asympLimit γ =
      hQ₁.asympLimit := by
    have ht1 : Tendsto (fun y ↦ normTransform 1 (quadFun Q) hQ.asympLimit γ y / y ^ 2) atTop
        (𝓝 (epsSign 1 (quadFun Q) hQ.asympLimit γ *
          pglAsymp 1 (quadFun Q) hQ.asympLimit γ)) := by
      simpa [normTransform_def, mul_div_assoc] using
        (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hQ γ).const_mul _
    rw [hnt] at ht1
    exact tendsto_nhds_unique ht1 (by simpa using hQ₁.tendsto_div_pow_atTop)
  apply quadFun_injective; funext x
  rw [← normTransform_quadFun hD₁pos hD₁ns ha₁ σ x, ← hlim, ← hnt,
    normTransform_normTransform hQ γ σ x, normTransform_quadFun hDpos hDns ha (γ * σ) x]

private lemma exists_zagierSeedRep_bqf {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {Q : BinaryQuadraticForm ℤ} (hdisc : Q.discrim = D) (ha : Q.a < 0) :
    ∃ q ∈ zagierSeedReps D, ∃ γ : PGL2Z, normBQF γ q = Q := by
  obtain ⟨g, hg⟩ := BinaryQuadraticForm.exists_smul_mem_gaussReducedForms Q
    (by rw [hdisc]; exact hDpos) (by rw [hdisc]; exact hDns)
  rw [hdisc] at hg
  have hac : (g • Q).a * (g • Q).c < 0 :=
    (BinaryQuadraticForm.isGaussReduced_iff.mp
      (BinaryQuadraticForm.mem_gaussReducedForms.mp hg).2).1
  let g' : SL(2, ℤ) := if (g • Q).a < 0 then g else ModularGroup.S * g
  have hmem : g' • Q ∈ zagierSeedReps D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g • Q, hg, ?_⟩,
      (BinaryQuadraticForm.discrim_smul g' Q).trans hdisc, ?_⟩
    · dsimp only [g']; split_ifs <;> simp [mul_smul]
    · dsimp only [g']; split_ifs with hga
      · exact hga
      · have hgc : (g • Q).c < 0 := by nlinarith
        simpa [mul_smul, BinaryQuadraticForm.S_smul] using hgc
  have hqdisc := (Finset.mem_filter.mp hmem).2.1
  have hqa := (Finset.mem_filter.mp hmem).2.2
  have hact : pglBQFAction (Matrix.SpecialLinearGroup.toPGL g') (g' • Q) = Q := by
    rw [← inv_inv g', pglBQFAction_toPGL_inv, inv_inv, inv_smul_smul]
  exact ⟨g' • Q, hmem, Matrix.SpecialLinearGroup.toPGL g', by
    rw [normBQF_eq_pglBQFAction_of_neg (by rw [hqdisc]; exact hDpos)
      (by rw [hqdisc]; exact hDns) hqa (by rw [hact]; exact ha), hact]⟩

private def zagierOrbitRel (D : ℤ)
    (q₁ q₂ : {q : BinaryQuadraticForm ℤ // q ∈ zagierSeedReps D}) : Prop :=
  ∃ γ : PGL2Z, normBQF γ q₁.1 = q₂.1

private def zagierOrbitSetoid (D : ℤ) :
    Setoid {q : BinaryQuadraticForm ℤ // q ∈ zagierSeedReps D} :=
  ⟨Relation.EqvGen (zagierOrbitRel D), Relation.EqvGen.is_equivalence _⟩

/-- Finite type of `PGL₂(ℤ)`-orbit classes of integral binary quadratic forms of discriminant
`D` with negative leading coefficient. -/
def ZagierOrbitClass (D : ℤ) : Type := Quotient (zagierOrbitSetoid D)

instance instFiniteZagierOrbitClass (D : ℤ) : Finite (ZagierOrbitClass D) :=
  Finite.of_surjective (Quotient.mk (zagierOrbitSetoid D)) Quotient.mk_surjective

noncomputable instance instFintypeZagierOrbitClass (D : ℤ) : Fintype (ZagierOrbitClass D) :=
  Fintype.ofFinite (ZagierOrbitClass D)

private noncomputable def outRep {D : ℤ} (i : ZagierOrbitClass D) :
    {q : BinaryQuadraticForm ℤ // q ∈ zagierSeedReps D} :=
  let qi : Quotient (zagierOrbitSetoid D) := i
  Quotient.out qi

/-- Chosen representative integral binary quadratic form for each orbit class. -/
noncomputable def zagierRep (D : ℤ) (i : ZagierOrbitClass D) : BinaryQuadraticForm ℤ :=
  (outRep i).1

theorem zagierRep_discrim (D : ℤ) (i : ZagierOrbitClass D) : (zagierRep D i).discrim = D :=
  (Finset.mem_filter.mp (outRep i).2).2.1

theorem zagierRep_a_neg (D : ℤ) (i : ZagierOrbitClass D) : (zagierRep D i).a < 0 :=
  (Finset.mem_filter.mp (outRep i).2).2.2

private lemma zagierRep_discrim_pos {D : ℤ} (hDpos : 0 < D) (i : ZagierOrbitClass D) :
    0 < (zagierRep D i).discrim := by rw [zagierRep_discrim]; exact hDpos

private lemma zagierRep_discrim_not_isSquare {D : ℤ} (hDns : ¬ IsSquare D)
    (i : ZagierOrbitClass D) : ¬ IsSquare (zagierRep D i).discrim := by
  rw [zagierRep_discrim]; exact hDns

/-- Each chosen orbit representative satisfies `IsTwoRootPiecewisePoly 1`. -/
theorem zagierRep_isTwoRoot {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (i : ZagierOrbitClass D) : IsTwoRootPiecewisePoly 1 (quadFun (zagierRep D i)) :=
  isTwoRoot_quadFun (zagierRep_discrim_pos hDpos i) (zagierRep_discrim_not_isSquare hDns i)
    (zagierRep_a_neg D i)

private lemma eqvGen_zagierOrbitRel_imp {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {q₁ q₂ : {q : BinaryQuadraticForm ℤ // q ∈ zagierSeedReps D}}
    (h : Relation.EqvGen (zagierOrbitRel D) q₁ q₂) : ∃ γ : PGL2Z, normBQF γ q₁.1 = q₂.1 := by
  induction h with
  | rel _ _ hrel => exact hrel
  | refl q =>
    have hq := (Finset.mem_filter.mp q.2).2
    exact ⟨1, normBQF_one (by rw [hq.1]; exact hDpos) (by rw [hq.1]; exact hDns) hq.2⟩
  | symm x _ _ ih =>
    rcases ih with ⟨γ, hγ⟩; have hx := (Finset.mem_filter.mp x.2).2
    refine ⟨γ⁻¹, ?_⟩
    rw [← hγ, normBQF_mul (by rw [hx.1]; exact hDpos) (by rw [hx.1]; exact hDns) hx.2,
      mul_inv_cancel, normBQF_one (by rw [hx.1]; exact hDpos) (by rw [hx.1]; exact hDns) hx.2]
  | trans x _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨γ₁, hγ₁⟩; rcases ih₂ with ⟨γ₂, hγ₂⟩
    have hx := (Finset.mem_filter.mp x.2).2
    exact ⟨γ₁ * γ₂, by
      rw [← normBQF_mul (by rw [hx.1]; exact hDpos) (by rw [hx.1]; exact hDns) hx.2, hγ₁, hγ₂]⟩

private lemma exists_normBQF_zagierRep {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {Q : BinaryQuadraticForm ℤ} (hdisc : Q.discrim = D) (ha : Q.a < 0) :
    ∃ (i : ZagierOrbitClass D) (γ : PGL2Z), normBQF γ (zagierRep D i) = Q := by
  obtain ⟨q, hq, γ₀, hγ₀⟩ := exists_zagierSeedRep_bqf hDpos hDns hdisc ha
  let qi : Quotient (zagierOrbitSetoid D) := Quotient.mk (zagierOrbitSetoid D) ⟨q, hq⟩
  let i : ZagierOrbitClass D := qi
  obtain ⟨σ, hσ⟩ := eqvGen_zagierOrbitRel_imp hDpos hDns (Quotient.exact (Quotient.out_eq qi))
  refine ⟨i, σ * γ₀, ?_⟩
  rw [← normBQF_mul (zagierRep_discrim_pos hDpos i)
    (zagierRep_discrim_not_isSquare hDns i) (zagierRep_a_neg D i)]
  change normBQF γ₀ (normBQF σ qi.out.1) = Q
  rw [hσ, hγ₀]

theorem zagierRep_distinctOrbits {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D) :
    DistinctOrbits (fun i : ZagierOrbitClass D ↦ zagierRep_isTwoRoot hDpos hDns i) := by
  rw [distinctOrbits_def]
  intro i j hij γ₁ γ₂ heq
  apply hij
  have hq : normBQF γ₁ (zagierRep D i) = normBQF γ₂ (zagierRep D j) := by
    apply quadFun_injective; funext x
    rw [← normTransform_quadFun (zagierRep_discrim_pos hDpos i)
        (zagierRep_discrim_not_isSquare hDns i) (zagierRep_a_neg D i) γ₁ x,
      ← normTransform_quadFun (zagierRep_discrim_pos hDpos j)
        (zagierRep_discrim_not_isSquare hDns j) (zagierRep_a_neg D j) γ₂ x]
    exact congrFun heq x
  have hrel : Relation.EqvGen (zagierOrbitRel D) (outRep i) (outRep j) := by
    refine Relation.EqvGen.rel _ _ ⟨γ₁ * γ₂⁻¹, ?_⟩
    change normBQF (γ₁ * γ₂⁻¹) (zagierRep D i) = zagierRep D j
    rw [← normBQF_mul (zagierRep_discrim_pos hDpos i) (zagierRep_discrim_not_isSquare hDns i)
        (zagierRep_a_neg D i),
      hq, normBQF_mul (zagierRep_discrim_pos hDpos j) (zagierRep_discrim_not_isSquare hDns j)
        (zagierRep_a_neg D j),
      mul_inv_cancel, normBQF_one (zagierRep_discrim_pos hDpos j)
        (zagierRep_discrim_not_isSquare hDns j) (zagierRep_a_neg D j)]
  let qi : Quotient (zagierOrbitSetoid D) := i
  let qj : Quotient (zagierOrbitSetoid D) := j
  exact (Quotient.out_eq qi).symm.trans ((Quotient.sound hrel).trans (Quotient.out_eq qj))

private lemma normBQF_eq_of_toCoset_eq {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (i : ZagierOrbitClass D) {γ₁ γ₂ : PGL2Z}
    (hc : toCoset (zagierRep_isTwoRoot hDpos hDns i) γ₁ =
      toCoset (zagierRep_isTwoRoot hDpos hDns i) γ₂) :
    normBQF γ₁ (zagierRep D i) = normBQF γ₂ (zagierRep D i) := by
  apply quadFun_injective; funext x
  rw [← normTransform_quadFun (zagierRep_discrim_pos hDpos i)
      (zagierRep_discrim_not_isSquare hDns i) (zagierRep_a_neg D i) γ₁ x,
    ← normTransform_quadFun (zagierRep_discrim_pos hDpos i)
      (zagierRep_discrim_not_isSquare hDns i) (zagierRep_a_neg D i) γ₂ x,
    ← cosetNormTransform_toCoset (zagierRep_isTwoRoot hDpos hDns i) γ₁ x,
    ← cosetNormTransform_toCoset (zagierRep_isTwoRoot hDpos hDns i) γ₂ x, hc]

private lemma quadFun_normBQF_surjInv {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (i : ZagierOrbitClass D) (c : RightCoset (zagierRep_isTwoRoot hDpos hDns i)) (x : ℝ) :
    quadFun (normBQF (Function.surjInv
        (toCoset_surjective (zagierRep_isTwoRoot hDpos hDns i)) c) (zagierRep D i)) x =
      cosetNormTransform (zagierRep_isTwoRoot hDpos hDns i) c x := by
  rw [cosetNormTransform_surjInv, normTransform_quadFun (zagierRep_discrim_pos hDpos i)
    (zagierRep_discrim_not_isSquare hDns i) (zagierRep_a_neg D i)]

private noncomputable def zagierFormInvFun {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D) :
    (Σ i : ZagierOrbitClass D, RightCoset (zagierRep_isTwoRoot hDpos hDns i)) →
      {Q : BinaryQuadraticForm ℤ // Q.discrim = D ∧ Q.a < 0} :=
  fun p ↦ ⟨normBQF (Function.surjInv (toCoset_surjective (zagierRep_isTwoRoot hDpos hDns p.1))
      p.2) (zagierRep D p.1),
    (discrim_normBQF _ _).trans (zagierRep_discrim D p.1),
    normBQF_a_neg (zagierRep_discrim_not_isSquare hDns p.1) _⟩

/-- Explicit bijection between integral quadratics of discriminant `D` with `a < 0` and
coset pairs `(i, c)` over `ZagierOrbitClass D`. -/
noncomputable def zagierFormEquiv {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D) :
    {Q : BinaryQuadraticForm ℤ // Q.discrim = D ∧ Q.a < 0} ≃
      Σ i : ZagierOrbitClass D, RightCoset (zagierRep_isTwoRoot hDpos hDns i) :=
  let hP := fun i : ZagierOrbitClass D ↦ zagierRep_isTwoRoot hDpos hDns i
  let invFun := zagierFormInvFun hDpos hDns
  let toFun : {Q : BinaryQuadraticForm ℤ // Q.discrim = D ∧ Q.a < 0} →
      Σ i : ZagierOrbitClass D, RightCoset (hP i) := fun Q ↦
    let hex := exists_normBQF_zagierRep hDpos hDns Q.2.1 Q.2.2
    ⟨hex.choose, toCoset (hP hex.choose) hex.choose_spec.choose⟩
  have hinv_inj : Function.Injective invFun := by
    rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
    have hcos : cosetNormTransform (hP i₁) c₁ = cosetNormTransform (hP i₂) c₂ := by
      funext x
      rw [← quadFun_normBQF_surjInv hDpos hDns i₁ c₁ x,
        ← quadFun_normBQF_surjInv hDpos hDns i₂ c₂ x]
      exact congrArg (fun Q ↦ quadFun Q.1 x) h
    by_cases hij : i₁ = i₂
    · subst hij; congr 1; exact cosetNormTransform_injective (hP i₁) hcos
    · exfalso
      apply (distinctOrbits_def _).mp (zagierRep_distinctOrbits hDpos hDns) hij
        (Function.surjInv (toCoset_surjective (hP i₁)) c₁)
        (Function.surjInv (toCoset_surjective (hP i₂)) c₂)
      funext x
      rw [← cosetNormTransform_surjInv (hP i₁) c₁ x,
        ← cosetNormTransform_surjInv (hP i₂) c₂ x, hcos]
  have hleft : Function.LeftInverse invFun toFun := by
    intro Q; ext1
    let hex := exists_normBQF_zagierRep hDpos hDns Q.2.1 Q.2.2
    have hrep := Function.surjInv_eq (toCoset_surjective (hP hex.choose))
      (toCoset (hP hex.choose) hex.choose_spec.choose)
    exact (normBQF_eq_of_toCoset_eq hDpos hDns hex.choose hrep).trans hex.choose_spec.choose_spec
  { toFun := toFun, invFun := invFun, left_inv := hleft,
    right_inv := fun p ↦ hinv_inj (hleft (invFun p)) }

theorem quadFun_zagierFormEquiv_symm {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (p : Σ i : ZagierOrbitClass D, RightCoset (zagierRep_isTwoRoot hDpos hDns i)) (x : ℝ) :
    quadFun ((zagierFormEquiv hDpos hDns).symm p).1 x =
      cosetNormTransform (zagierRep_isTwoRoot hDpos hDns p.1) p.2 x :=
  quadFun_normBQF_surjInv hDpos hDns p.1 p.2 x

/-! ### Zagier's Sums and Constancy Theorems -/

/-- Ordinary Zagier sum `∑_{Q ∈ F_D} Q_+(x)` over integral quadratics of discriminant `D`
with negative leading coefficient. -/
noncomputable def zagierSum (D : ℤ) (x : ℝ) : ℝ :=
  ∑' Q : {Q : BinaryQuadraticForm ℤ // Q.discrim = D ∧ Q.a < 0}, max (quadFun Q.1 x) 0

theorem zagierSum_def (D : ℤ) (x : ℝ) :
    zagierSum D x =
      ∑' Q : {Q : BinaryQuadraticForm ℤ // Q.discrim = D ∧ Q.a < 0}, max (quadFun Q.1 x) 0 := by
  rfl

/-- Constant-weighted Zagier sum over `PGL₂(ℤ)`-orbit classes `ZagierOrbitClass D`. -/
noncomputable def zagierWeightedSum {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (w : ZagierOrbitClass D → ℝ) (x : ℝ) : ℝ :=
  ∑ i : ZagierOrbitClass D, cosetTsum (zagierRep_isTwoRoot hDpos hDns i) (fun _ _ ↦ w i) x

theorem zagierWeightedSum_def {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (w : ZagierOrbitClass D → ℝ) (x : ℝ) :
    zagierWeightedSum hDpos hDns w x =
      ∑ i : ZagierOrbitClass D,
        cosetTsum (zagierRep_isTwoRoot hDpos hDns i) (fun _ _ ↦ w i) x := by rfl

private lemma zagier_hasProp3 {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (i : ZagierOrbitClass D) : HasCosetProp3 (zagierRep_isTwoRoot hDpos hDns i) :=
  hasProp3_quadFun (zagierRep_discrim_pos hDpos i) (zagierRep_discrim_not_isSquare hDns i)
    (zagierRep_a_neg D i)

private lemma summable_zagierSum_sigma {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (x : ℝ) :
    Summable (fun p : (Σ i : ZagierOrbitClass D,
      RightCoset (zagierRep_isTwoRoot hDpos hDns i)) ↦
      max (cosetNormTransform (zagierRep_isTwoRoot hDpos hDns p.1) p.2 x) 0) :=
  (summable_sigma_of_nonneg fun _ ↦ le_max_right _ _).mpr ⟨fun i ↦ by
    obtain ⟨_, _, hC⟩ := summable_cosetTsum (zagierRep_isTwoRoot hDpos hDns i)
      (fun _ _ ↦ zero_le_one) (const_isCompatibleCosetWeight _ _)
      (const_hasCosetProp1 _ _) (zagier_hasProp3 hDpos hDns i)
    simpa using (hC x).1, Summable.of_finite⟩

theorem zagierSum_eq_weighted {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D) (x : ℝ) :
    zagierSum D x = zagierWeightedSum hDpos hDns (fun _ ↦ 1) x := by
  have hsig := summable_zagierSum_sigma hDpos hDns x
  rw [zagierSum_def, zagierWeightedSum_def, ← (zagierFormEquiv hDpos hDns).symm.tsum_eq]
  simp_rw [quadFun_zagierFormEquiv_symm]
  rw [hsig.tsum_sigma' hsig.sigma_factor, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [cosetTsum_def]; simp only [one_mul]

private noncomputable def zagierWeightedRsum {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (w : ZagierOrbitClass D → ℝ) (x : ℝ) : ℝ :=
  ∑ i : ZagierOrbitClass D, cosetRsum (zagierRep_isTwoRoot hDpos hDns i) (fun _ _ ↦ w i) x

private lemma zagierWeightedRsum_neg {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (w : ZagierOrbitClass D → ℝ) (x : ℝ) :
    zagierWeightedRsum hDpos hDns w (-x) = zagierWeightedRsum hDpos hDns w x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let hP := zagierRep_isTwoRoot hDpos hDns i
  let f : {c : RightCoset hP // 0 < cosetNormTransform hP c 0} →
      {c : RightCoset hP // 0 < cosetNormTransform hP c 0} := fun c ↦
    ⟨cosetMul hP c.1 genV, by rw [cosetNormTransform_mul_genV, neg_zero]; exact c.2⟩
  have hf : Function.LeftInverse f f := fun c ↦ by
    ext; simp [f, cosetMul_mul, genV_mul_self, cosetMul_one]
  rw [cosetRsum_def, cosetRsum_def, ← (Equiv.mk f f hf hf).tsum_eq]
  refine tsum_congr fun c ↦ ?_
  change w i * cosetNormTransform hP (cosetMul hP c.1 genV) (-x) =
    w i * cosetNormTransform hP c.1 x
  rw [cosetNormTransform_mul_genV, neg_neg]

private lemma cosetRsum_const_eq_quad {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    (i : ZagierOrbitClass D) (wi : ℝ) :
    ∃ a b c : ℝ, ∀ x : ℝ,
      cosetRsum (zagierRep_isTwoRoot hDpos hDns i) (fun _ _ ↦ wi) x =
        a * x ^ 2 + b * x + c := by
  let hP := zagierRep_isTwoRoot hDpos hDns i
  have : Finite {c : RightCoset hP // 0 < cosetNormTransform hP c 0} :=
    ((hasProp3_def hP).mp (zagier_hasProp3 hDpos hDns i)).to_subtype
  cases nonempty_fintype {c : RightCoset hP // 0 < cosetNormTransform hP c 0}
  let Qof : {c : RightCoset hP // 0 < cosetNormTransform hP c 0} → BinaryQuadraticForm ℤ :=
    fun c ↦ normBQF (Function.surjInv (toCoset_surjective hP) c.1) (zagierRep D i)
  refine ⟨∑ c, wi * ((Qof c).a : ℝ), ∑ c, wi * ((Qof c).b : ℝ),
      ∑ c, wi * ((Qof c).c : ℝ), fun x ↦ ?_⟩
  rw [cosetRsum_def, tsum_fintype, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [← quadFun_normBQF_surjInv hDpos hDns i c.1 x, quadFun_def]; ring

private lemma zagierWeightedRsum_eq_even_quadratic {D : ℤ} (hDpos : 0 < D)
    (hDns : ¬ IsSquare D) (w : ZagierOrbitClass D → ℝ) :
    ∃ A C : ℝ, ∀ x : ℝ, zagierWeightedRsum hDpos hDns w x = A * x ^ 2 + C := by
  choose a b c habc using fun i ↦ cosetRsum_const_eq_quad hDpos hDns i (w i)
  let A : ℝ := ∑ i : ZagierOrbitClass D, a i
  let B : ℝ := ∑ i : ZagierOrbitClass D, b i
  let C : ℝ := ∑ i : ZagierOrbitClass D, c i
  have hpoly : ∀ x : ℝ, zagierWeightedRsum hDpos hDns w x = A * x ^ 2 + B * x + C := fun x ↦ by
    dsimp only [zagierWeightedRsum, A, B, C]
    simp_rw [habc, Finset.sum_add_distrib, Finset.sum_mul]
  have hB : B = 0 := by
    have hev := zagierWeightedRsum_neg hDpos hDns w 1
    rw [hpoly (-1), hpoly 1] at hev; linarith
  exact ⟨A, C, fun x ↦ by rw [hpoly x, hB, zero_mul, add_zero]⟩

private lemma zagierWeightedSum_add_int {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {w : ZagierOrbitClass D → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ℝ) (k : ℤ) :
    zagierWeightedSum hDpos hDns w (x + (k : ℝ)) = zagierWeightedSum hDpos hDns w x := by
  have hper : ∀ y : ℝ, zagierWeightedSum hDpos hDns w (y + 1) =
      zagierWeightedSum hDpos hDns w y := fun y ↦
    Finset.sum_congr rfl fun i _ ↦ cosetTsum_add_one (zagierRep_isTwoRoot hDpos hDns i)
      (fun _ _ ↦ hw i) (const_isCompatibleCosetWeight _ _) (const_hasCosetProp1 _ _)
      (zagier_hasProp3 hDpos hDns i) y
  have hnat : ∀ (m : ℕ) (y : ℝ),
      zagierWeightedSum hDpos hDns w (y + (m : ℝ)) = zagierWeightedSum hDpos hDns w y := by
    intro m y; induction m generalizing y with
    | zero => simp
    | succ n ih =>
      rw [show y + ((n + 1 : ℕ) : ℝ) = (y + 1) + (n : ℝ) by push_cast; ring, ih (y + 1), hper y]
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact hnat m x
  · have h := hnat m (x + (-m : ℤ))
    rw [show x + (-m : ℤ) + (m : ℝ) = x by push_cast; ring] at h; exact h.symm

private lemma zagierWeightedSum_rat_const {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {w : ZagierOrbitClass D → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ q : ℚ, zagierWeightedSum hDpos hDns w (q : ℝ) = zagierWeightedSum hDpos hDns w 0 := by
  obtain ⟨A, C, hRpoly⟩ := zagierWeightedRsum_eq_even_quadratic hDpos hDns w
  have hC : C = zagierWeightedSum hDpos hDns w 0 := by
    have h0 := hRpoly 0; simp only [zero_pow two_ne_zero, mul_zero, zero_add] at h0
    rw [← h0]; exact Finset.sum_congr rfl fun i _ ↦ cosetRsum_zero_eq_cosetTsum_zero
      (zagierRep_isTwoRoot hDpos hDns i) (zagier_hasProp3 hDpos hDns i) (fun _ _ ↦ w i)
  have hRlim : Tendsto (fun x ↦ zagierWeightedRsum hDpos hDns w x / x ^ 2) atTop
      (𝓝 (-zagierWeightedSum hDpos hDns w 0)) := by
    have hterm : ∀ i : ZagierOrbitClass D,
        Tendsto (fun x ↦ cosetRsum (zagierRep_isTwoRoot hDpos hDns i) (fun _ _ ↦ w i) x / x ^ 2)
          atTop (𝓝 (-cosetTsum (zagierRep_isTwoRoot hDpos hDns i) (fun _ _ ↦ w i) 0)) := fun i ↦ by
      simpa using tendsto_cosetRsum_div_pow_atTop (zagierRep_isTwoRoot hDpos hDns i)
        (const_isCompatibleCosetWeight _ (w i)) (const_hasCosetProp1 _ (w i))
        (zagier_hasProp3 hDpos hDns i)
    simpa [zagierWeightedRsum, zagierWeightedSum_def, Finset.sum_div,
      Finset.sum_neg_distrib] using tendsto_finset_sum' Finset.univ fun i _ ↦ hterm i
  have hAlim : Tendsto (fun x ↦ zagierWeightedRsum hDpos hDns w x / x ^ 2) atTop (𝓝 A) := by
    refine Tendsto.congr' ((eventually_ne_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).inv_tendsto_atTop))
    dsimp only; rw [hRpoly x]; field_simp [hx]
  have hR_eq : ∀ x : ℝ, zagierWeightedRsum hDpos hDns w x =
      -zagierWeightedSum hDpos hDns w 0 * x ^ 2 + zagierWeightedSum hDpos hDns w 0 := fun x ↦ by
    rw [hRpoly x, tendsto_nhds_unique hAlim hRlim, hC]
  let Tstar : ℝ → ℝ := fun x ↦ zagierWeightedSum hDpos hDns w x - zagierWeightedSum hDpos hDns w 0
  have hstar_int : ∀ (x : ℝ) (k : ℤ), Tstar (x + (k : ℝ)) = Tstar x := fun x k ↦ by
    dsimp only [Tstar]; rw [zagierWeightedSum_add_int hDpos hDns hw x k]
  have hstar_inv : ∀ {x : ℝ}, x ≠ 0 → Tstar x = x ^ 2 * Tstar (1 / x) := fun {x} hx ↦ by
    have hinv : x ^ 2 * zagierWeightedSum hDpos hDns w (1 / x) -
        zagierWeightedSum hDpos hDns w x = -zagierWeightedRsum hDpos hDns w x := by
      rw [zagierWeightedSum_def, zagierWeightedSum_def, zagierWeightedRsum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simpa using cosetTsum_inv_sub (zagierRep_isTwoRoot hDpos hDns i) (fun _ _ ↦ hw i)
          (const_isCompatibleCosetWeight _ _) (const_hasCosetProp1 _ _)
          (zagier_hasProp3 hDpos hDns i) hx
    rw [hR_eq _] at hinv; dsimp only [Tstar]; linarith
  have hunit : ∀ d : ℕ, ∀ q : ℚ, q.den = d → 0 ≤ q → q < 1 → Tstar (q : ℝ) = 0 := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro q hden hq0 hq1
      by_cases hqz : q = 0
      · simp [hqz, Tstar]
      · have hqnum_pos : 0 < q.num := Rat.num_pos.mpr (lt_of_le_of_ne hq0 (Ne.symm hqz))
        have hqnum_lt : q.num.toNat < d := by
          have hlt : q.num < (q.den : ℤ) := by
            exact_mod_cast (div_lt_one (by exact_mod_cast Rat.pos q : (0 : ℚ) < q.den)).mp
              ((by exact_mod_cast Rat.num_div_den q : (q.num : ℚ) / q.den = q).symm ▸ hq1)
          omega
        let q' : ℚ := Int.fract (1 / q)
        have hq'den_lt : q'.den < d := by
          have hnum_ne : q.num.toNat ≠ 0 := by omega
          have h1q : 1 / q = (q.den : ℚ) / (q.num : ℚ) := by
            conv_lhs => rw [← Rat.num_div_den q, one_div, inv_div]
          have hq'eq : q' = ((q.den : ℤ) - ⌊1 / q⌋ * q.num : ℤ) / ((q.num.toNat : ℕ) : ℚ) := by
            change 1 / q - (⌊1 / q⌋ : ℚ) = _
            rw [h1q, show ((q.num.toNat : ℕ) : ℚ) = q.num from
              by exact_mod_cast Int.toNat_of_nonneg hqnum_pos.le]
            have hnz : (q.num : ℚ) ≠ 0 := by exact_mod_cast hqnum_pos.ne'
            field_simp [hnz]; push_cast; ring
          exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hnum_ne)
            ((Rat.den_dvd_iff_exists_eq_intCast_div hnum_ne).mpr ⟨_, hq'eq⟩)) hqnum_lt
        have hinv_eq : (q' : ℝ) + (⌊1 / q⌋ : ℝ) = 1 / (q : ℝ) := by
          exact_mod_cast Int.fract_add_floor (1 / q)
        rw [hstar_inv (by exact_mod_cast hqz : (q : ℝ) ≠ 0), ← hinv_eq,
          hstar_int (q' : ℝ) ⌊1 / q⌋,
          ih q'.den hq'den_lt q' rfl (Int.fract_nonneg _) (Int.fract_lt_one _), mul_zero]
  intro q; refine sub_eq_zero.mp ?_; change Tstar (q : ℝ) = 0
  rw [show (q : ℝ) = ((Int.fract q : ℚ) : ℝ) + (⌊q⌋ : ℝ) from by
    exact_mod_cast (Int.fract_add_floor q).symm, hstar_int _ ⌊q⌋]
  exact hunit (Int.fract q).den (Int.fract q) rfl (Int.fract_nonneg q) (Int.fract_lt_one q)

/-- Constant-weighted Zagier constancy theorem for any nonnegative weights `w` on the
orbit classes `ZagierOrbitClass D`. -/
theorem zagier_constancy_weighted {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {w : ZagierOrbitClass D → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∀ x : ℝ, ∀ i : ZagierOrbitClass D,
      Summable (fun c : RightCoset (zagierRep_isTwoRoot hDpos hDns i) ↦
        w i * max (cosetNormTransform (zagierRep_isTwoRoot hDpos hDns i) c x) 0)) ∧
      Continuous (zagierWeightedSum hDpos hDns w) ∧
      ∀ x : ℝ, zagierWeightedSum hDpos hDns w x = zagierWeightedSum hDpos hDns w 0 := by
  have hcont : Continuous (zagierWeightedSum hDpos hDns w) := by
    rw [show zagierWeightedSum hDpos hDns w = fun x ↦ ∑ i : ZagierOrbitClass D,
        cosetTsum (zagierRep_isTwoRoot hDpos hDns i) (fun _ _ ↦ w i) x from
      funext (zagierWeightedSum_def hDpos hDns w)]
    exact continuous_finset_sum' Finset.univ fun i _ ↦
      continuous_cosetTsum (zagierRep_isTwoRoot hDpos hDns i) (fun _ _ ↦ hw i)
        (const_isCompatibleCosetWeight _ _) (const_hasCosetProp1 _ _)
        (zagier_hasProp3 hDpos hDns i)
  refine ⟨fun x i ↦ ((summable_cosetTsum (zagierRep_isTwoRoot hDpos hDns i) (fun _ _ ↦ hw i)
    (const_isCompatibleCosetWeight _ _) (const_hasCosetProp1 _ _)
    (zagier_hasProp3 hDpos hDns i)).choose_spec.2 x).1, hcont,
    congrFun (Rat.denseRange_cast.equalizer hcont continuous_const
      (funext (zagierWeightedSum_rat_const hDpos hDns hw)))⟩

/-- Zagier's constancy theorem: for positive nonsquare discriminant `D`, `zagierSum D` is
summable at every real point, continuous, and constant on `ℝ`. -/
theorem zagier_constancy {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D) :
    (∀ x : ℝ, Summable (fun Q : {Q : BinaryQuadraticForm ℤ // Q.discrim = D ∧ Q.a < 0} ↦
      max (quadFun Q.1 x) 0)) ∧
      Continuous (zagierSum D) ∧ ∀ x : ℝ, zagierSum D x = zagierSum D 0 := by
  obtain ⟨_, hcont_w, hconst_w⟩ :=
    zagier_constancy_weighted hDpos hDns (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  have hfn : zagierSum D = zagierWeightedSum hDpos hDns (fun _ ↦ 1) :=
    funext (zagierSum_eq_weighted hDpos hDns)
  refine ⟨fun x ↦ (zagierFormEquiv hDpos hDns).symm.summable_iff.mp ?_,
    by simpa [hfn] using hcont_w, fun x ↦ by rw [hfn, hconst_w x]⟩
  simp only [Function.comp_def, quadFun_zagierFormEquiv_symm]
  exact summable_zagierSum_sigma hDpos hDns x

end Papers.arxiv_2609_24469
