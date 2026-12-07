module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan
   Zhou, Jose Blanchet, "Robust Assortment Optimization from Observational Data",
   arXiv:2602.10696 (v3), https://arxiv.org/abs/2602.10696. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10696.Defs

/-!
# Dual Objectives and Constrained Assortment Optimization

This module defines the dual objective functions (`pmfDualObj`, `constDualObj`, `varyingDualObj`,
`varyingDualBound`, `pr2bvObj`) and cardinality-constrained assortment optimization primitives
(`feasibleAssortments`, `IsOptAssortment`, `optAssortmentValue`, `subOpt`, `symmDiffCard`)
for Lu, Han, Zhong, Zhou, and Blanchet, *Robust Assortment Optimization from Observational Data*
(`arXiv:2602.10696v3`).

## Main declarations

* `Papers.arxiv_2602_10696.pmfDualObj`, `Papers.arxiv_2602_10696.constDualObj`,
  `Papers.arxiv_2602_10696.varyingDualObj`, `Papers.arxiv_2602_10696.varyingDualBound`,
  `Papers.arxiv_2602_10696.pr2bvObj`: dual representations and dual variable bounds.
* `Papers.arxiv_2602_10696.feasibleAssortments`, `Papers.arxiv_2602_10696.IsOptAssortment`,
  `Papers.arxiv_2602_10696.optAssortmentValue`, `Papers.arxiv_2602_10696.subOpt`:
  constrained assortment optimality and suboptimality gap.
* `Papers.arxiv_2602_10696.symmDiffCard`: symmetric difference cardinality `Δ(A, B)`.

## Source correspondence

* `tex/introduction.tex`: Section 1.3 (`Notations`, symmetric difference `Δ(A, B)`).
* `tex/preliminaries.tex`: Section 2.1 (`prop:_dual`, `eq: optimal robust assortment`),
  Section 2.3 (`subsec: data driven`).
* `tex/algorithm.tex`: Section 4.3 (`eq: h tilde`, `eq: dual new`, `eq: object new`).
* `tex/appendix/computation.tex`: Appendix A (`varyingDualBound` `B(S, v)`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `B(S, v)` monotonicity and
related discrepancies.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators

section DualObjectives

variable {N : ℕ}

/-- Dual objective `-λ log(E_{i ~ P}[exp(-r_i / λ)]) - λ ρ` for a discrete distribution `P`
(Proposition 1, `prop:_dual`). Evaluates to `0` at `λ = 0`. -/
noncomputable def pmfDualObj (r : Fin N → ℝ) (P : PMF (Fin (N + 1))) (ρ lam : ℝ) : ℝ :=
  -lam * Real.log (∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / lam)) -
    lam * ρ

lemma pmfDualObj_def (r : Fin N → ℝ) (P : PMF (Fin (N + 1))) (ρ lam : ℝ) :
    pmfDualObj r P ρ lam =
      -lam * Real.log (∑ x : Fin (N + 1), (P x).toReal * Real.exp (-extRevenue r x / lam)) -
        lam * ρ := by rfl

@[simp]
lemma pmfDualObj_zero (r : Fin N → ℝ) (P : PMF (Fin (N + 1))) (ρ : ℝ) :
    pmfDualObj r P ρ 0 = 0 := by simp [pmfDualObj]

/-- Dual objective `H_ρ(S, λ; v)` for the constant robust set size MNL model (Example 1). -/
noncomputable def constDualObj (r v : Fin N → ℝ) (ρ : ℝ) (S : Finset (Fin N)) (lam : ℝ) : ℝ :=
  -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / totalAttr v S) - lam * ρ

lemma constDualObj_def (r v : Fin N → ℝ) (ρ : ℝ) (S : Finset (Fin N)) (lam : ℝ) :
    constDualObj r v ρ S lam =
      -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / totalAttr v S) -
        lam * ρ := by rfl

@[simp]
lemma constDualObj_zero (r v : Fin N → ℝ) (ρ : ℝ) (S : Finset (Fin N)) :
    constDualObj r v ρ S 0 = 0 := by simp [constDualObj]

lemma pmfDualObj_mnlPMF_eq_constDualObj (r v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (ρ : ℝ)
    (S : Finset (Fin N)) (lam : ℝ) :
    pmfDualObj r (mnlPMF v hv S) ρ lam = constDualObj r v ρ S lam := by
  unfold pmfDualObj constDualObj
  congr 2
  have hsum :
      ∑ x : Fin (N + 1), (mnlPMF v hv S x).toReal * Real.exp (-extRevenue r x / lam) =
        (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / totalAttr v S := by
    rw [Fin.sum_univ_succ]
    simp only [toReal_mnlPMF_apply, mnlWeight_zero, extRevenue_zero, neg_zero, zero_div,
      Real.exp_zero, mul_one, extRevenue_succ]
    have hsplit :
        ∑ i : Fin N, mnlWeight v S i.succ * Real.exp (-r i / lam) =
          (∑ i ∈ S, v i * Real.exp (-r i / lam)) / totalAttr v S := by
      rw [Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [mnlWeight_succ_of_mem v hi, div_mul_eq_mul_div]
      · intro i _ hi
        rw [mnlWeight_succ_of_notMem v hi, zero_mul]
    rw [hsplit, ← add_div]
  rw [hsum]

/-- Dual objective `\tilde{H}(S, λ; v)` for the varying robust set size model (`eq: h tilde`),
parameterized by known total attraction `vTotVal`. -/
noncomputable def varyingDualObj (r v : Fin N → ℝ) (vTotVal ρ₀ : ℝ) (S : Finset (Fin N))
    (lam : ℝ) : ℝ :=
  -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / totalAttr v S) - lam * ρ₀ +
    lam * Real.log (Real.exp ρ₀ - (Real.exp ρ₀ - 1) * (1 + vTotVal) / totalAttr v S)

lemma varyingDualObj_def (r v : Fin N → ℝ) (vTotVal ρ₀ : ℝ) (S : Finset (Fin N)) (lam : ℝ) :
    varyingDualObj r v vTotVal ρ₀ S lam =
      -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / totalAttr v S) - lam * ρ₀ +
        lam * Real.log (Real.exp ρ₀ - (Real.exp ρ₀ - 1) * (1 + vTotVal) / totalAttr v S) := by
  rfl

@[simp]
lemma varyingDualObj_zero (r v : Fin N → ℝ) (vTotVal ρ₀ : ℝ) (S : Finset (Fin N)) :
    varyingDualObj r v vTotVal ρ₀ S 0 = 0 := by simp [varyingDualObj]

lemma varyingDualObj_eq_constDualObj (r v : Fin N → ℝ) (ρ₀ : ℝ) (S : Finset (Fin N)) (lam : ℝ) :
    varyingDualObj r v (vTot v) ρ₀ S lam = constDualObj r v (varyingRadius v ρ₀ S) S lam := by
  unfold varyingDualObj constDualObj
  rw [varyingRadius_def, vAll_def]
  ring

private lemma exp_sub_factor_eq' (x y ρ₀ : ℝ) (hx : x ≠ 0) :
    Real.exp ρ₀ - (Real.exp ρ₀ - 1) * (1 + y) / x =
      Real.exp ρ₀ * ((x - aDagger y ρ₀) / x) := by
  have he : Real.exp ρ₀ ≠ 0 := (Real.exp_pos ρ₀).ne'
  rw [aDagger_def, Real.exp_neg]
  field_simp [hx, he]

/-- Simplified single-logarithm form of `\tilde{H}(S, λ; v)` (`computation.tex`, line 80). -/
theorem varyingDualObj_eq_neg_mul_log {r v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (ha : aDagger vTotVal ρ₀ < 1) (S : Finset (Fin N)) (lam : ℝ) :
    varyingDualObj r v vTotVal ρ₀ S lam =
      -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
        (totalAttr v S - aDagger vTotVal ρ₀)) := by
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have h1S : 1 ≤ totalAttr v S := one_le_totalAttr hv S
  have hnum_pos : 0 < 1 + ∑ i ∈ S, v i * Real.exp (-r i / lam) := by
    have h0 : 0 ≤ ∑ i ∈ S, v i * Real.exp (-r i / lam) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (le_of_lt (Real.exp_pos _))
    linarith
  have hden_pos : 0 < totalAttr v S - aDagger vTotVal ρ₀ := by linarith
  have he : 0 < Real.exp ρ₀ := Real.exp_pos ρ₀
  rw [varyingDualObj, exp_sub_factor_eq' (totalAttr v S) vTotVal ρ₀ (ne_of_gt hS),
    Real.log_mul (ne_of_gt he) (ne_of_gt (div_pos hden_pos hS)),
    Real.log_exp, Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hS),
    Real.log_div (ne_of_gt hden_pos) (ne_of_gt hS),
    Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos)]
  ring

/-- Upper bound `B(S, v)` on the dual variable `λ` for the varying robust set size model. -/
noncomputable def varyingDualBound (rMax : ℝ) (v : Fin N → ℝ) (vTotVal ρ₀ : ℝ)
    (S : Finset (Fin N)) : ℝ :=
  rMax / Real.log (totalAttr v S / (totalAttr v S - aDagger vTotVal ρ₀))

lemma varyingDualBound_def (rMax : ℝ) (v : Fin N → ℝ) (vTotVal ρ₀ : ℝ)
    (S : Finset (Fin N)) :
    varyingDualBound rMax v vTotVal ρ₀ S =
      rMax / Real.log (totalAttr v S / (totalAttr v S - aDagger vTotVal ρ₀)) := by rfl

lemma varyingDualBound_eq_div_varyingRadius {rMax : ℝ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {ρ₀ : ℝ} (ha : aDagger (vTot v) ρ₀ < 1) (S : Finset (Fin N)) :
    varyingDualBound rMax v (vTot v) ρ₀ S = rMax / varyingRadius v ρ₀ S := by
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have hden : 0 < totalAttr v S - aDagger (vTot v) ρ₀ := by
    linarith [one_le_totalAttr hv S]
  rw [varyingDualBound, varyingRadius_eq_neg_log hv ha S]
  congr 1
  have h1 : 1 - aDagger (vTot v) ρ₀ / totalAttr v S =
      (totalAttr v S - aDagger (vTot v) ρ₀) / totalAttr v S := by
    field_simp [ne_of_gt hS]
  rw [h1, Real.log_div (ne_of_gt hS) (ne_of_gt hden), Real.log_div (ne_of_gt hden) (ne_of_gt hS)]
  ring

/-- Dual supremum objective `sup_{λ ≥ 0} \tilde{H}(S, λ; v)` used by Algorithm 2 (PR²B-V). -/
noncomputable def pr2bvObj (r v : Fin N → ℝ) (vTotVal ρ₀ : ℝ) (S : Finset (Fin N)) : ℝ :=
  sSup (varyingDualObj r v vTotVal ρ₀ S '' Set.Ici 0)

lemma pr2bvObj_def (r v : Fin N → ℝ) (vTotVal ρ₀ : ℝ) (S : Finset (Fin N)) :
    pr2bvObj r v vTotVal ρ₀ S = sSup (varyingDualObj r v vTotVal ρ₀ S '' Set.Ici 0) := by rfl

lemma varyingDualObj_nonpos_of_nonneg {r v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (ha : aDagger vTotVal ρ₀ < 1) {S : Finset (Fin N)} {lam : ℝ}
    (hlam : 0 ≤ lam) :
    varyingDualObj r v vTotVal ρ₀ S lam ≤
      -lam * Real.log (1 / (totalAttr v S - aDagger vTotVal ρ₀)) := by
  rw [varyingDualObj_eq_neg_mul_log hv ha S lam]
  have hS : 0 < totalAttr v S := totalAttr_pos hv S
  have h1S : 1 ≤ totalAttr v S := one_le_totalAttr hv S
  have hden : 0 < totalAttr v S - aDagger vTotVal ρ₀ := by linarith
  have hsum : 1 ≤ 1 + ∑ i ∈ S, v i * Real.exp (-r i / lam) := by
    have h0 : 0 ≤ ∑ i ∈ S, v i * Real.exp (-r i / lam) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (le_of_lt (Real.exp_pos _))
    linarith
  have hdiv : 1 / (totalAttr v S - aDagger vTotVal ρ₀) ≤
      (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - aDagger vTotVal ρ₀) :=
    div_le_div_of_nonneg_right hsum (le_of_lt hden)
  have hlog : Real.log (1 / (totalAttr v S - aDagger vTotVal ρ₀)) ≤
      Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
        (totalAttr v S - aDagger vTotVal ρ₀)) :=
    Real.log_le_log (div_pos zero_lt_one hden) hdiv
  nlinarith

lemma varyingDualObj_le_rMax {r v : Fin N → ℝ} {rMax : ℝ} (hrMax : 0 ≤ rMax)
    (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ}
    (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 ≤ ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    {S : Finset (Fin N)} {lam : ℝ} (hlam : 0 ≤ lam) :
    varyingDualObj r v vTotVal ρ₀ S lam ≤ rMax := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simpa using hrMax
  · rw [varyingDualObj_eq_neg_mul_log hv ha S lam]
    have hS : 0 < totalAttr v S := totalAttr_pos hv S
    have h1S : 1 ≤ totalAttr v S := one_le_totalAttr hv S
    have hden : 0 < totalAttr v S - aDagger vTotVal ρ₀ := by linarith
    have ha0 : 0 ≤ aDagger vTotVal ρ₀ := aDagger_nonneg hvTot hρ₀
    have hden_le : totalAttr v S - aDagger vTotVal ρ₀ ≤ totalAttr v S := by linarith
    have hexp : ∀ i ∈ S, Real.exp (-rMax / lam) ≤ Real.exp (-r i / lam) := by
      intro i _
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hrm i)) hlam_pos.le)
    have hlow : (totalAttr v S) * Real.exp (-rMax / lam) ≤
        1 + ∑ i ∈ S, v i * Real.exp (-r i / lam) := by
      have he1 : Real.exp (-rMax / lam) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax) hlam_pos.le)
      calc totalAttr v S * Real.exp (-rMax / lam)
          = 1 * Real.exp (-rMax / lam) + (∑ i ∈ S, v i) * Real.exp (-rMax / lam) := by
            rw [totalAttr_def, add_mul]
        _ ≤ 1 + ∑ i ∈ S, v i * Real.exp (-r i / lam) := by
            rw [Finset.sum_mul, one_mul]
            refine add_le_add he1 (Finset.sum_le_sum fun i hi ↦ ?_)
            exact mul_le_mul_of_nonneg_left (hexp i hi) (hv i)
    have hratio : Real.exp (-rMax / lam) ≤
        (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - aDagger vTotVal ρ₀) := by
      calc Real.exp (-rMax / lam) = totalAttr v S * Real.exp (-rMax / lam) / totalAttr v S := by
            field_simp [ne_of_gt hS]
        _ ≤ totalAttr v S * Real.exp (-rMax / lam) / (totalAttr v S - aDagger vTotVal ρ₀) :=
            div_le_div_of_nonneg_left (mul_nonneg hS.le (Real.exp_pos _).le) hden hden_le
        _ ≤ (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - aDagger vTotVal ρ₀) :=
            div_le_div_of_nonneg_right hlow hden.le
    have hlog : -rMax / lam ≤ Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
        (totalAttr v S - aDagger vTotVal ρ₀)) := by
      calc -rMax / lam = Real.log (Real.exp (-rMax / lam)) := (Real.log_exp _).symm
        _ ≤ Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
            (totalAttr v S - aDagger vTotVal ρ₀)) :=
          Real.log_le_log (Real.exp_pos _) hratio
    have hmul := mul_le_mul_of_nonneg_left hlog hlam_pos.le
    have hcancel : lam * (-rMax / lam) = -rMax := mul_div_cancel₀ (-rMax) hlam_pos.ne'
    linarith

lemma bddAbove_varyingDualObj {r v : Fin N → ℝ} {rMax : ℝ} (hrMax : 0 ≤ rMax)
    (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ}
    (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 ≤ ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    (S : Finset (Fin N)) :
    BddAbove (varyingDualObj r v vTotVal ρ₀ S '' Set.Ici 0) :=
  ⟨rMax, by rintro _ ⟨lam, hlam, rfl⟩; exact varyingDualObj_le_rMax hrMax hrm hv hvTot hρ₀ ha hlam⟩

end DualObjectives

section Optimization

/-- Collection of all assortments of `Fin N` satisfying the cardinality constraint `|S| ≤ K`. -/
def feasibleAssortments (N K : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun S : Finset (Fin N) ↦ S.card ≤ K

lemma feasibleAssortments_def (N K : ℕ) :
    feasibleAssortments N K = Finset.univ.filter fun S : Finset (Fin N) ↦ S.card ≤ K := by rfl

@[simp]
lemma mem_feasibleAssortments {N K : ℕ} {S : Finset (Fin N)} :
    S ∈ feasibleAssortments N K ↔ S.card ≤ K := by
  simp [feasibleAssortments]

lemma empty_mem_feasibleAssortments (N K : ℕ) : (∅ : Finset (Fin N)) ∈ feasibleAssortments N K :=
  mem_feasibleAssortments.mpr (by simp)

lemma feasibleAssortments_nonempty (N K : ℕ) : (feasibleAssortments N K).Nonempty :=
  ⟨∅, empty_mem_feasibleAssortments N K⟩

/-- `S` is an optimal assortment for objective `obj` under cardinality constraint `K`. -/
def IsOptAssortment {N : ℕ} (obj : Finset (Fin N) → ℝ) (K : ℕ) (S : Finset (Fin N)) : Prop :=
  S.card ≤ K ∧ ∀ S' : Finset (Fin N), S'.card ≤ K → obj S' ≤ obj S

lemma isOptAssortment_iff {N : ℕ} {obj : Finset (Fin N) → ℝ} {K : ℕ} {S : Finset (Fin N)} :
    IsOptAssortment obj K S ↔
      S.card ≤ K ∧ ∀ S' : Finset (Fin N), S'.card ≤ K → obj S' ≤ obj S := by rfl

/-- Optimal objective value `max_{|S| ≤ K} obj(S)` over feasible assortments. -/
noncomputable def optAssortmentValue {N : ℕ} (obj : Finset (Fin N) → ℝ) (K : ℕ) : ℝ :=
  (feasibleAssortments N K).sup' (feasibleAssortments_nonempty N K) obj

lemma optAssortmentValue_def {N : ℕ} (obj : Finset (Fin N) → ℝ) (K : ℕ) :
    optAssortmentValue obj K =
      (feasibleAssortments N K).sup' (feasibleAssortments_nonempty N K) obj := by rfl

lemma le_optAssortmentValue {N : ℕ} (obj : Finset (Fin N) → ℝ) {K : ℕ} {S : Finset (Fin N)}
    (hS : S.card ≤ K) : obj S ≤ optAssortmentValue obj K :=
  Finset.le_sup' obj (mem_feasibleAssortments.mpr hS)

lemma exists_isOptAssortment {N : ℕ} (obj : Finset (Fin N) → ℝ) (K : ℕ) :
    ∃ S : Finset (Fin N), IsOptAssortment obj K S := by
  obtain ⟨S, hSm, hmax⟩ :=
    Finset.exists_max_image (feasibleAssortments N K) obj (feasibleAssortments_nonempty N K)
  exact ⟨S, mem_feasibleAssortments.mp hSm, fun S' hS' ↦ hmax S' (mem_feasibleAssortments.mpr hS')⟩

lemma IsOptAssortment.obj_eq_optAssortmentValue {N : ℕ} {obj : Finset (Fin N) → ℝ} {K : ℕ}
    {S : Finset (Fin N)} (hS : IsOptAssortment obj K S) :
    obj S = optAssortmentValue obj K := by
  apply le_antisymm (le_optAssortmentValue obj hS.1)
  exact Finset.sup'_le _ _ fun S' hS' ↦ hS.2 S' (mem_feasibleAssortments.mp hS')

/-- Suboptimality gap `SubOpt(S) = max_{|S'| ≤ K} obj(S') - obj(S)`. -/
noncomputable def subOpt {N : ℕ} (obj : Finset (Fin N) → ℝ) (K : ℕ) (S : Finset (Fin N)) : ℝ :=
  optAssortmentValue obj K - obj S

lemma subOpt_def {N : ℕ} (obj : Finset (Fin N) → ℝ) (K : ℕ) (S : Finset (Fin N)) :
    subOpt obj K S = optAssortmentValue obj K - obj S := by rfl

lemma subOpt_eq_sub {N : ℕ} {obj : Finset (Fin N) → ℝ} {K : ℕ} {S_star S : Finset (Fin N)}
    (hS : IsOptAssortment obj K S_star) :
    subOpt obj K S = obj S_star - obj S := by
  rw [subOpt, hS.obj_eq_optAssortmentValue]

lemma subOpt_nonneg {N : ℕ} (obj : Finset (Fin N) → ℝ) {K : ℕ} {S : Finset (Fin N)}
    (hS : S.card ≤ K) : 0 ≤ subOpt obj K S :=
  sub_nonneg.mpr (le_optAssortmentValue obj hS)

/-- Symmetric difference cardinality `Δ(A, B) = |(A ∪ B) \ (A ∩ B)|` between assortments. -/
def symmDiffCard {N : ℕ} (A B : Finset (Fin N)) : ℕ :=
  (symmDiff A B).card

lemma symmDiffCard_def {N : ℕ} (A B : Finset (Fin N)) :
    symmDiffCard A B = (symmDiff A B).card := by rfl

lemma symmDiffCard_comm {N : ℕ} (A B : Finset (Fin N)) :
    symmDiffCard A B = symmDiffCard B A := by
  rw [symmDiffCard, symmDiff_comm, symmDiffCard]

lemma symmDiffCard_self {N : ℕ} (A : Finset (Fin N)) : symmDiffCard A A = 0 := by
  simp [symmDiffCard]

lemma symmDiffCard_eq_add_sub_two_mul_inter {N : ℕ} (A B : Finset (Fin N)) :
    symmDiffCard A B + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := by rfl
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_sdiff] at hx1 hx2
    exact hx1.2 hx2.1
  rw [symmDiffCard, h1, Finset.card_union_of_disjoint hdisj]
  have hA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at hB
  omega

lemma symmDiffCard_triangle {N : ℕ} (A B C : Finset (Fin N)) :
    symmDiffCard A C ≤ symmDiffCard A B + symmDiffCard B C := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
    intro x hx
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    by_cases hB : x ∈ B <;> tauto
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

end Optimization

end Papers.arxiv_2602_10696
