module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Papers.arxiv_2609_10894.FiniteGroupFourierTV
public import Papers.arxiv_2609_10894.LocalRingCokernel

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Real

/-!
# Product-Measure Conditioning, Mod-`𝔪` Rank Concentration, and Minor Extraction

Product-measure disintegration inequalities on finite index sets, mod-`𝔪` row-span rank
concentration for i.i.d. random matrices over finite local rings, and lifting invertible
`r × r` minors from the residue field.

## Main declarations

* Product-measure conditioning helpers:
  `Papers.arxiv_2609_10894.matOfPair`, `Papers.arxiv_2609_10894.iidMatMeasure`,
  `Papers.arxiv_2609_10894.piSumEquiv`, `Papers.arxiv_2609_10894.measureReal_pi_singleton`,
  `Papers.arxiv_2609_10894.measureReal_eq_sum_filter`,
  `Papers.arxiv_2609_10894.sum_pi_real_univ`,
  `Papers.arxiv_2609_10894.sum_pi_real_mul_piSumEquiv`,
  `Papers.arxiv_2609_10894.measureReal_pi_cond_le_of_equiv`.
* Invertible minor extraction:
  `Papers.arxiv_2609_10894.exists_submatrix_det_ne_zero_of_le_finrank_span`,
  `Papers.arxiv_2609_10894.exists_isUnit_submatrix_of_le_finrank_span`.
* Mod-`𝔪` rank concentration:
  `Papers.arxiv_2609_10894.rowSpan`, `Papers.arxiv_2609_10894.failSet`,
  `Papers.arxiv_2609_10894.prob_residue_comp_mem_submodule_le`,
  `Papers.arxiv_2609_10894.prob_finrank_rowSpan_lt_le_of_maximalIdeal`,
  `Papers.arxiv_2609_10894.prob_finrank_rowSpan_lt_le`.

## Source correspondence

* Supports the pivot-extraction and high-rank concentration bounds underlying Equation (2.2)
  (lines 233–253) in Section 2 of Nikita Lvov, *A dynamic point of view on universality for
  random matrices over finite local rings* (`arXiv:2609.10894v1`).

## Formalization Notes

* `prob_finrank_rowSpan_lt_le_of_maximalIdeal` requires non-concentration only on cosets of the
  maximal ideal $\mathfrak{m}$; `prob_finrank_rowSpan_lt_le` specializes this to the stronger
  additive-subgroup coset bound.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2609_10894

/-! ### 1. Product-measure conditioning helpers -/

section ProductConditioning

/-- Matrix associated to a function `Fin n × Fin m → R`. -/
@[expose]
def matOfPair {R : Type*} {n m : ℕ} (x : Fin n × Fin m → R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦ x (i, j)

/-- Definitional unfolding of `matOfPair`. -/
theorem matOfPair_def {R : Type*} {n m : ℕ} (x : Fin n × Fin m → R) :
    matOfPair x = Matrix.of fun i j ↦ x (i, j) := rfl

@[simp, grind =]
theorem matOfPair_apply {R : Type*} {n m : ℕ} (x : Fin n × Fin m → R) (i : Fin n) (j : Fin m) :
    matOfPair x i j = x (i, j) := rfl

/-- Product probability measure `ξ^{\otimes (n × m)}` on `Fin n × Fin m → R`. -/
@[expose]
noncomputable def iidMatMeasure {R : Type*} [MeasurableSpace R] (ξ : Measure R) (n m : ℕ) :
    Measure (Fin n × Fin m → R) :=
  Measure.pi fun _ ↦ ξ

/-- Definitional unfolding of `iidMatMeasure`. -/
theorem iidMatMeasure_def {R : Type*} [MeasurableSpace R] (ξ : Measure R) (n m : ℕ) :
    iidMatMeasure ξ n m = Measure.pi fun _ ↦ ξ := rfl

instance isProbabilityMeasure_iidMatMeasure {R : Type*} [MeasurableSpace R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] (n m : ℕ) : IsProbabilityMeasure (iidMatMeasure ξ n m) := by
  rw [iidMatMeasure_def]; infer_instance

/-- Real singleton mass of a finite product measure `Measure.pi`. -/
theorem measureReal_pi_singleton {R ι : Type*} [Fintype ι] [MeasurableSpace R]
    (ξ : Measure R) [IsFiniteMeasure ξ] (x : ι → R) :
    (Measure.pi fun _ : ι ↦ ξ).real {x} = ∏ i : ι, ξ.real {x i} := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl

/-- Real measure of `{x | P x}` as a finite filtered sum on a `Fintype`. -/
theorem measureReal_eq_sum_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (P : α → Prop)
    [DecidablePred P] :
    μ.real {x | P x} = ∑ x ∈ Finset.univ.filter P, μ.real {x} := by
  rw [sum_measureReal_singleton]; congr 1; ext x; simp

/-- Total real singleton sum for a finite product probability measure equals `1`. -/
theorem sum_pi_real_univ {R ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] :
    (∑ x : ι → R, (Measure.pi fun _ : ι ↦ ξ).real {x}) = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Splitting `ι → R` along a sum equivalence `α ⊕ β ≃ ι`. -/
@[expose]
def piSumEquiv {R ι α β : Type*} (e : α ⊕ β ≃ ι) :
    (ι → R) ≃ (α → R) × (β → R) where
  toFun x := (fun a ↦ x (e (.inl a)), fun b ↦ x (e (.inr b)))
  invFun p i := Sum.elim p.1 p.2 (e.symm i)
  left_inv x := funext fun i ↦ by
    cases h : e.symm i with
    | inl a =>
      have hi : e (.inl a) = i := by rw [← h, e.apply_symm_apply]
      rw [← hi]; simp
    | inr b =>
      have hi : e (.inr b) = i := by rw [← h, e.apply_symm_apply]
      rw [← hi]; simp
  right_inv p := by ext <;> simp

private lemma measureReal_pi_piSumEquiv {R ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [MeasurableSpace R] (ξ : Measure R) [IsFiniteMeasure ξ] (e : α ⊕ β ≃ ι)
    (x : ι → R) :
    (Measure.pi fun _ : ι ↦ ξ).real {x} =
      (Measure.pi fun _ : α ↦ ξ).real {(piSumEquiv e x).1} *
        (Measure.pi fun _ : β ↦ ξ).real {(piSumEquiv e x).2} := by
  rw [measureReal_pi_singleton, measureReal_pi_singleton, measureReal_pi_singleton,
    ← e.prod_comp (fun i ↦ ξ.real {x i}), Fintype.prod_sum_type]
  rfl

/-- Iterated expectation factorization along `piSumEquiv e`. -/
theorem sum_pi_real_mul_piSumEquiv {R ι α β E : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [Fintype R] [MeasurableSpace R]
    (ξ : Measure R) [IsFiniteMeasure ξ] [AddCommMonoid E] [Module ℝ E]
    (e : α ⊕ β ≃ ι) (f : (ι → R) → E) :
    ∑ x : ι → R, (Measure.pi fun _ : ι ↦ ξ).real {x} • f x =
      ∑ y : β → R, (Measure.pi fun _ : β ↦ ξ).real {y} •
        ∑ u : α → R, (Measure.pi fun _ : α ↦ ξ).real {u} •
          f ((piSumEquiv e).symm (u, y)) := by
  rw [Fintype.sum_equiv (piSumEquiv e) _
    (fun p ↦ ((Measure.pi fun _ : α ↦ ξ).real {p.1} *
      (Measure.pi fun _ : β ↦ ξ).real {p.2}) • f ((piSumEquiv e).symm p))]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_comm, mul_smul]
  · intro x; rw [measureReal_pi_piSumEquiv ξ e x, (piSumEquiv e).symm_apply_apply]

private lemma measureReal_pi_marginal_eq {R ι α β : Type*} [Fintype ι] [Finite α] [Fintype β]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] (e : α ⊕ β ≃ ι) (P : (β → R) → Prop) :
    (Measure.pi fun _ : ι ↦ ξ).real {x | P (piSumEquiv e x).2} =
      (Measure.pi fun _ : β ↦ ξ).real {y | P y} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype R := Fintype.ofFinite R
  rw [measureReal_eq_sum_filter, Finset.sum_filter, measureReal_eq_sum_filter, Finset.sum_filter]
  have h1 : (∑ x : ι → R, if P (piSumEquiv e x).2 then (Measure.pi fun _ ↦ ξ).real {x} else 0) =
      ∑ x : ι → R, (Measure.pi fun _ ↦ ξ).real {x} •
        (if P (piSumEquiv e x).2 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  rw [h1, sum_pi_real_mul_piSumEquiv ξ e]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [(piSumEquiv e).apply_symm_apply]
  rw [smul_eq_mul]
  by_cases hy : P y <;> simp [hy]

/-- Conditional probability bound along a coordinate partition `e : α ⊕ β ≃ ι`. -/
theorem measureReal_pi_cond_le_of_equiv {R ι α β : Type*} [Fintype ι] [Fintype α] [Finite β]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] (e : α ⊕ β ≃ ι) (P : (ι → R) → Prop) {B : ℝ}
    (hB : ∀ y : β → R,
      (Measure.pi fun _ : α ↦ ξ).real {u : α → R | P ((piSumEquiv e).symm (u, y))} ≤ B) :
    (Measure.pi fun _ : ι ↦ ξ).real {x | P x} ≤ B := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let _ : Fintype R := Fintype.ofFinite R
  rw [measureReal_eq_sum_filter, Finset.sum_filter]
  have h1 : (∑ x : ι → R, if P x then (Measure.pi fun _ ↦ ξ).real {x} else 0) =
      ∑ x : ι → R, (Measure.pi fun _ ↦ ξ).real {x} • (if P x then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  rw [h1, sum_pi_real_mul_piSumEquiv ξ e]
  calc ∑ y : β → R, (Measure.pi fun _ : β ↦ ξ).real {y} •
        ∑ u : α → R, (Measure.pi fun _ : α ↦ ξ).real {u} •
          (if P ((piSumEquiv e).symm (u, y)) then (1 : ℝ) else 0)
      ≤ ∑ y : β → R, (Measure.pi fun _ : β ↦ ξ).real {y} * B := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        calc ∑ u : α → R, (Measure.pi fun _ : α ↦ ξ).real {u} •
              (if P ((piSumEquiv e).symm (u, y)) then (1 : ℝ) else 0)
            = (Measure.pi fun _ : α ↦ ξ).real {u | P ((piSumEquiv e).symm (u, y))} := by
              rw [measureReal_eq_sum_filter, Finset.sum_filter]
              exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
          _ ≤ B := hB y
    _ = B := by rw [← Finset.sum_mul, sum_pi_real_univ, one_mul]

private lemma measureReal_pi_indep_le_of_equiv {R ι α β : Type*} [Fintype ι] [Fintype α]
    [Fintype β] [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] (e : α ⊕ β ≃ ι) (P₁ : (β → R) → Prop) (P₂ : (ι → R) → Prop)
    {B : ℝ}
    (hB : ∀ y : β → R, P₁ y →
      (Measure.pi fun _ : α ↦ ξ).real {u : α → R | P₂ ((piSumEquiv e).symm (u, y))} ≤ B) :
    (Measure.pi fun _ : ι ↦ ξ).real {x | P₁ ((piSumEquiv e x).2) ∧ P₂ x} ≤
      (Measure.pi fun _ : β ↦ ξ).real {y | P₁ y} * B := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  rw [measureReal_eq_sum_filter, Finset.sum_filter]
  have h1 : (∑ x : ι → R, if P₁ ((piSumEquiv e x).2) ∧ P₂ x then
        (Measure.pi fun _ ↦ ξ).real {x} else 0) =
      ∑ x : ι → R, (Measure.pi fun _ ↦ ξ).real {x} •
        (if P₁ ((piSumEquiv e x).2) ∧ P₂ x then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  rw [h1, sum_pi_real_mul_piSumEquiv ξ e]
  calc ∑ y : β → R, (Measure.pi fun _ : β ↦ ξ).real {y} •
        ∑ u : α → R, (Measure.pi fun _ : α ↦ ξ).real {u} •
          (if P₁ ((piSumEquiv e ((piSumEquiv e).symm (u, y))).2) ∧
              P₂ ((piSumEquiv e).symm (u, y)) then (1 : ℝ) else 0)
      ≤ ∑ y : β → R, (if P₁ y then (Measure.pi fun _ : β ↦ ξ).real {y} else 0) * B := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        simp_rw [(piSumEquiv e).apply_symm_apply]
        rw [smul_eq_mul]
        by_cases hy : P₁ y
        · simp only [hy, true_and, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          calc ∑ u : α → R, (Measure.pi fun _ : α ↦ ξ).real {u} •
                (if P₂ ((piSumEquiv e).symm (u, y)) then (1 : ℝ) else 0)
              = (Measure.pi fun _ : α ↦ ξ).real {u | P₂ ((piSumEquiv e).symm (u, y))} := by
                rw [measureReal_eq_sum_filter, Finset.sum_filter]
                exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
            _ ≤ B := hB y hy
        · simp [hy]
    _ = (Measure.pi fun _ : β ↦ ξ).real {y | P₁ y} * B := by
        rw [← Finset.sum_mul, measureReal_eq_sum_filter, Finset.sum_filter]

end ProductConditioning

/-! ### 2. Invertible minor extraction and mod-`𝔪` rank concentration -/

section RankConcentration

private lemma exists_determining_finset_card_le {k : Type*} [Field k] {m : ℕ}
    (W : Submodule k (Fin m → k)) :
    ∃ S : Finset (Fin m), S.card ≤ Module.finrank k W ∧
      ∀ w ∈ W, (∀ j ∈ S, w j = 0) → w = 0 := by
  classical
  let IsDet (S : Finset (Fin m)) : Prop := ∀ w ∈ W, (∀ j ∈ S, w j = 0) → w = 0
  have huniv : IsDet Finset.univ := fun w _ hw ↦ funext fun j ↦ hw j (Finset.mem_univ j)
  let cands : Finset (Finset (Fin m)) := Finset.univ.filter IsDet
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image cands Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  have hS_det : IsDet S := (Finset.mem_filter.mp hS_mem).2
  have hchoice : ∀ s : {j : Fin m // j ∈ S},
      ∃ w : W, (w : Fin m → k) s.1 ≠ 0 ∧ ∀ j ∈ S, j ≠ s.1 → (w : Fin m → k) j = 0 := by
    intro ⟨s, hs⟩
    have hnot : ¬ IsDet (S.erase s) := fun hdet ↦ by
      have hcard := hS_min (S.erase s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet⟩)
      have hlt : (S.erase s).card < S.card := Finset.card_erase_lt_of_mem hs
      omega
    dsimp only [IsDet] at hnot; push Not at hnot
    obtain ⟨w, hwW, hw0, hwne⟩ := hnot
    refine ⟨⟨w, hwW⟩, fun hws ↦ hwne (hS_det w hwW fun j hj ↦ ?_),
      fun j hj hjs ↦ hw0 j (Finset.mem_erase.mpr ⟨hjs, hj⟩)⟩
    by_cases hjs : j = s
    · subst hjs; exact hws
    · exact hw0 j (Finset.mem_erase.mpr ⟨hjs, hj⟩)
  choose w hw_ne hw_zero using hchoice
  have hli : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hev : (∑ t : {j // j ∈ S}, c t • (w t : Fin m → k)) s.1 = 0 := by
      simpa using congrArg (fun x : W ↦ (x : Fin m → k) s.1) hc
    rw [Finset.sum_apply, Finset.sum_eq_single s] at hev
    · simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at hev
      exact hev.resolve_right (hw_ne s)
    · intro t _ hts
      have hne : s.1 ≠ t.1 := fun h ↦ hts (Subtype.ext h.symm)
      simp [hw_zero t s.1 s.2 hne]
    · intro hs_mem; exact absurd (Finset.mem_univ s) hs_mem
  exact ⟨S, by simpa using hli.fintype_card_le_finrank, hS_det⟩

/-- Over a field `k`, if the row span of `A : Matrix (Fin n) (Fin m) k` has dimension at least
`r`, then `A` admits an `r × r` submatrix with nonzero determinant. -/
theorem exists_submatrix_det_ne_zero_of_le_finrank_span {k : Type*} [Field k] {n m r : ℕ}
    (A : Matrix (Fin n) (Fin m) k)
    (hr : r ≤ Module.finrank k (Submodule.span k (Set.range (fun i : Fin n ↦ A i)))) :
    ∃ (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m), (A.submatrix I J).det ≠ 0 := by
  classical
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent k (Set.range (fun i : Fin n ↦ A i))
  have hb_fin : Finite b := Set.Finite.to_subtype (Set.Finite.subset (Set.finite_range _) hb_sub)
  let _ : Fintype b := Fintype.ofFinite b
  have hb_card : Fintype.card b =
      Module.finrank k (Submodule.span k (Set.range (fun i : Fin n ↦ A i))) := by
    have hrank := finrank_span_eq_card hb_li
    rw [Subtype.range_coe, hb_span] at hrank
    exact hrank.symm
  let eI : Fin r ↪ b :=
    (Fin.castLEEmb (hb_card.symm ▸ hr)).trans (Fintype.equivFin b).symm.toEmbedding
  choose iFun hiFun using fun x : Fin r ↦ hb_sub (eI x).2
  let I : Fin r ↪ Fin n := ⟨iFun, fun x₁ x₂ h ↦
    eI.injective (Subtype.ext (by rw [← hiFun x₁, ← hiFun x₂, h]))⟩
  have hI_li : LinearIndependent k (fun x : Fin r ↦ A (I x)) := by
    have h1 : (fun x : Fin r ↦ A (I x)) = (fun y : b ↦ (y : Fin m → k)) ∘ eI := funext hiFun
    rw [h1]
    exact hb_li.comp eI eI.injective
  let C : Fin m → (Fin r → k) := fun j x ↦ A (I x) j
  have hC_span : Submodule.span k (Set.range C) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let c : Fin r → k := fun x ↦ φ (Pi.single x 1)
    have hc_sum : ∑ x : Fin r, c x • A (I x) = 0 := by
      ext j; rw [Finset.sum_apply]
      have h0 := hφ_ker (Submodule.subset_span ⟨j, rfl⟩)
      have hC_dec : C j = ∑ x : Fin r, A (I x) j • Pi.single x (1 : k) := by
        ext y; simp [C, Pi.single_apply]
      rw [LinearMap.mem_ker, hC_dec, map_sum] at h0
      simpa [c, mul_comm] using h0
    have hc_zero := (Fintype.linearIndependent_iff.mp hI_li) c hc_sum
    apply hφ_ne
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ x : Fin r, v x • Pi.single x (1 : k) := by ext y; simp [Pi.single_apply]
    rw [hv, map_sum]; simp [c, hc_zero]
  obtain ⟨bc, hbc_sub, hbc_span, hbc_li⟩ := exists_linearIndependent k (Set.range C)
  have hbc_fin : Finite bc :=
    Set.Finite.to_subtype (Set.Finite.subset (Set.finite_range _) hbc_sub)
  let _ : Fintype bc := Fintype.ofFinite bc
  have hbc_card : Fintype.card bc = r := by
    have hrank := finrank_span_eq_card hbc_li
    rw [Subtype.range_coe, hbc_span, hC_span, finrank_top, Module.finrank_fin_fun] at hrank
    exact hrank.symm
  let eJ : Fin r ≃ bc := (Fintype.equivFinOfCardEq hbc_card).symm
  choose jFun hjFun using fun y : Fin r ↦ hbc_sub (eJ y).2
  let J : Fin r ↪ Fin m := ⟨jFun, fun y₁ y₂ h ↦
    eJ.injective (Subtype.ext (by rw [← hjFun y₁, ← hjFun y₂, h]))⟩
  have hJ_li : LinearIndependent k (fun y : Fin r ↦ C (J y)) := by
    have h1 : (fun y : Fin r ↦ C (J y)) = (fun z : bc ↦ (z : Fin r → k)) ∘ eJ := funext hjFun
    rw [h1]
    exact hbc_li.comp eJ eJ.injective
  refine ⟨I, J, ?_⟩
  have hinj : Function.Injective (A.submatrix I J).mulVec := by
    change Function.Injective (A.submatrix I J).mulVecLin
    rw [injective_iff_map_eq_zero]; intro v hv
    have hsum : ∑ y : Fin r, v y • C (J y) = 0 := by
      ext x; simpa [Matrix.mulVec, dotProduct, C, I, J, mul_comm] using congrFun hv x
    exact funext ((Fintype.linearIndependent_iff.mp hJ_li) v hsum)
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj) |>.ne_zero

/-- Lifting invertible `r × r` minor extraction from `IsLocalRing.ResidueField R` to `R`. -/
theorem exists_isUnit_submatrix_of_le_finrank_span {R : Type*} [CommRing R] [IsLocalRing R]
    {n m r : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (hr : r ≤ Module.finrank (IsLocalRing.ResidueField R)
      (Submodule.span (IsLocalRing.ResidueField R)
        (Set.range (fun i : Fin n ↦ (M.map (IsLocalRing.residue R)) i)))) :
    ∃ (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin m), IsUnit (M.submatrix I J) := by
  obtain ⟨I, J, hdet⟩ :=
    exists_submatrix_det_ne_zero_of_le_finrank_span (M.map (IsLocalRing.residue R)) hr
  refine ⟨I, J, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  apply isUnit_of_map_unit (IsLocalRing.residue R)
  rw [RingHom.map_det]
  change IsUnit ((M.submatrix I J).map (IsLocalRing.residue R)).det
  have hmap : (M.submatrix I J).map (IsLocalRing.residue R) =
      (M.map (IsLocalRing.residue R)).submatrix I J := rfl
  rw [hmap]; exact isUnit_iff_ne_zero.mpr hdet

private lemma prob_residue_eq_singleton_le {R : Type*} [CommRing R] [IsLocalRing R]
    [MeasurableSpace R] (ξ : Measure R) {η : ℝ}
    (hη : ∀ c : R, ξ.real ((c + ·) '' ((IsLocalRing.maximalIdeal R : Ideal R) : Set R)) ≤ 1 - η)
    (c : IsLocalRing.ResidueField R) :
    ξ.real {r : R | IsLocalRing.residue R r = c} ≤ 1 - η := by
  obtain ⟨r₀, rfl⟩ := IsLocalRing.residue_surjective c
  let H : AddSubgroup R := (IsLocalRing.maximalIdeal R).toAddSubgroup
  have hset : {r : R | IsLocalRing.residue R r = IsLocalRing.residue R r₀} =
      (r₀ + ·) '' (H : Set R) := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, H]
    refine ⟨fun h ↦ ⟨r - r₀, ?_, add_sub_cancel r₀ r⟩, fun ⟨h, hh, hadd⟩ ↦ ?_⟩
    · change r - r₀ ∈ IsLocalRing.maximalIdeal R
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, h, sub_self]
    · rw [← hadd, map_add, (IsLocalRing.residue_eq_zero_iff h).mpr hh, add_zero]
  rw [hset]; exact hη r₀

/-- Probability that an i.i.d. random row `v : Fin m → R` maps modulo `𝔪` into a fixed subspace
`W ≤ (Fin m → k)` is at most `(1 - η) ^ (m - finrank k W)`. -/
theorem prob_residue_comp_mem_submodule_le {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ c : R, ξ.real ((c + ·) '' ((IsLocalRing.maximalIdeal R : Ideal R) : Set R)) ≤ 1 - η)
    {m : ℕ} (W : Submodule (IsLocalRing.ResidueField R) (Fin m → IsLocalRing.ResidueField R)) :
    (Measure.pi fun _ : Fin m ↦ ξ).real
        {v : Fin m → R | (fun j ↦ IsLocalRing.residue R (v j)) ∈ W} ≤
      (1 - η) ^ (m - Module.finrank (IsLocalRing.ResidueField R) W) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨S, hS_card, hS_det⟩ := exists_determining_finset_card_le W
  let e : {j : Fin m // j ∉ S} ⊕ {j : Fin m // j ∈ S} ≃ Fin m :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ S))
  refine (measureReal_pi_cond_le_of_equiv ξ e _ (B := (1 - η) ^ (m - S.card)) fun y ↦ ?_).trans
    (pow_le_pow_of_le_one (sub_nonneg.mpr hη1) (sub_le_self _ hη0)
      (Nat.sub_le_sub_left hS_card m))
  by_cases hex : ∃ w ∈ W, ∀ j : {j // j ∈ S}, w j.1 = IsLocalRing.residue R (y j)
  · obtain ⟨w, hwW, hwx⟩ := hex
    have hsub : {u : {j // j ∉ S} → R |
          (fun j ↦ IsLocalRing.residue R (((piSumEquiv e).symm (u, y)) j)) ∈ W} ⊆
        {u | ∀ j : {j // j ∉ S}, IsLocalRing.residue R (u j) = w j.1} := by
      intro u hu j
      have hdiff : (fun i ↦ IsLocalRing.residue R (((piSumEquiv e).symm (u, y)) i)) - w ∈ W :=
        W.sub_mem hu hwW
      have hzero : ∀ i ∈ S,
          ((fun i ↦ IsLocalRing.residue R (((piSumEquiv e).symm (u, y)) i)) - w) i = 0 :=
        fun i hi ↦ by
          have he : e.symm i = Sum.inr ⟨i, hi⟩ := by
            simp [e, Equiv.sumCompl_symm_apply_of_pos hi]
          simp [piSumEquiv, he, hwx ⟨i, hi⟩]
      have hej : ((piSumEquiv e).symm (u, y)) j.1 = u j := by
        have he : e.symm j.1 = Sum.inl j := by
          simp [e, Equiv.sumCompl_symm_apply_of_neg j.2]
        simp [piSumEquiv, he]
      simpa [hej, sub_eq_zero] using congrFun (hS_det _ hdiff hzero) j.1
    refine (measureReal_mono hsub).trans ?_
    rw [measureReal_eq_sum_filter, Finset.sum_filter]
    calc ∑ u : {j // j ∉ S} → R,
          (if ∀ j, IsLocalRing.residue R (u j) = w j.1 then
            (Measure.pi fun _ ↦ ξ).real {u} else 0)
        = ∑ u : {j // j ∉ S} → R, ∏ j : {j // j ∉ S},
            if IsLocalRing.residue R (u j) = w j.1 then ξ.real {u j} else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs with hu
          · rw [measureReal_pi_singleton]
            exact (Finset.prod_congr rfl fun j _ ↦ by simp [hu j]).symm
          · obtain ⟨j, hj⟩ := not_forall.mp hu
            exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
      _ = ∏ j : {j // j ∉ S}, ξ.real {r : R | IsLocalRing.residue R r = w j.1} := by
          have hprod := Fintype.prod_sum
            (fun (j : {j // j ∉ S}) (r : R) ↦
              if IsLocalRing.residue R r = w j.1 then ξ.real {r} else 0)
          refine hprod.symm.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
          rw [measureReal_eq_sum_filter, Finset.sum_filter]
      _ ≤ ∏ _j : {j // j ∉ S}, (1 - η) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun j _ ↦
            prob_residue_eq_singleton_le ξ hη (w j.1)
      _ = (1 - η) ^ (m - S.card) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_coe]
  · have hempty : {u : {j // j ∉ S} → R |
        (fun j ↦ IsLocalRing.residue R (((piSumEquiv e).symm (u, y)) j)) ∈ W} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hu; refine hex ⟨_, hu, fun j ↦ ?_⟩
      have he : e.symm j.1 = Sum.inr j := by
        simp [e, Equiv.sumCompl_symm_apply_of_pos j.2]
      simp [piSumEquiv, he]
    rw [hempty, measureReal_empty]; exact pow_nonneg (sub_nonneg.mpr hη1) _

/-- Span of the first `t` rows of `M mod 𝔪`. -/
@[expose]
noncomputable def rowSpan {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (t : ℕ) :
    Submodule (IsLocalRing.ResidueField R) (Fin m → IsLocalRing.ResidueField R) :=
  Submodule.span (IsLocalRing.ResidueField R)
    {v | ∃ i : Fin n, i.1 < t ∧ v = (M.map (IsLocalRing.residue R)) i}

/-- Definitional unfolding of `rowSpan`. -/
theorem rowSpan_def {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (t : ℕ) :
    rowSpan M t = Submodule.span (IsLocalRing.ResidueField R)
      {v | ∃ i : Fin n, i.1 < t ∧ v = (M.map (IsLocalRing.residue R)) i} := rfl

/-- Set of row indices `i : Fin n` where row `i` of `M mod 𝔪` falls inside the span of earlier
rows. -/
noncomputable def failSet {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) : Finset (Fin n) :=
  @Finset.filter _ (fun i ↦ (M.map (IsLocalRing.residue R)) i ∈ rowSpan M i.1)
    (Classical.decPred _) Finset.univ

private lemma rowSpan_mono {R : Type*} [CommRing R] [IsLocalRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    rowSpan M t₁ ≤ rowSpan M t₂ :=
  Submodule.span_mono fun _ ⟨i, hi, heq⟩ ↦ ⟨i, lt_of_lt_of_le hi h, heq⟩

private lemma le_finrank_rowSpan_add_card_failSet {R : Type*} [CommRing R] [IsLocalRing R]
    {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    ∀ t ≤ n, t ≤ Module.finrank (IsLocalRing.ResidueField R) (rowSpan M t) +
      ((failSet M).filter fun i : Fin n ↦ i.1 < t).card := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have iht := ih (Nat.le_of_succ_le ht)
    let i₀ : Fin n := ⟨t, ht⟩
    by_cases hmem : i₀ ∈ failSet M
    · have hfilt : ((failSet M).filter fun i : Fin n ↦ i.1 < t + 1) =
          insert i₀ ((failSet M).filter fun i : Fin n ↦ i.1 < t) := by
        ext i; by_cases heq : i = i₀
        · subst heq; simp [hmem, i₀]
        · have hne : i.1 ≠ t := fun h ↦ heq (Fin.ext h)
          simp only [Finset.mem_filter, Finset.mem_insert, heq, false_or]
          exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨hi, by omega⟩, fun ⟨hi, hlt⟩ ↦ ⟨hi, by omega⟩⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp [i₀])]
      have hmono := Submodule.finrank_mono (rowSpan_mono M (Nat.le_add_right t 1))
      omega
    · have hfilt : ((failSet M).filter fun i : Fin n ↦ i.1 < t + 1) =
          (failSet M).filter fun i : Fin n ↦ i.1 < t := by
        ext i; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hi, hilt⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hilt⟩ ↦ ⟨hi, Nat.lt_succ_of_lt hilt⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
        · exact hlt
        · have : i = i₀ := Fin.ext heq
          rw [this] at hi
          exact absurd hi hmem
      rw [hfilt]
      have hnot_mem : (M.map (IsLocalRing.residue R)) i₀ ∉ rowSpan M t := by
        simpa [failSet, i₀] using hmem
      have hlt_sub : rowSpan M t < rowSpan M (t + 1) :=
        lt_of_le_of_ne (rowSpan_mono M (Nat.le_add_right t 1)) fun heq ↦
          hnot_mem (heq ▸ Submodule.subset_span ⟨i₀, Nat.lt_succ_self t, rfl⟩)
      have hstrict := Submodule.finrank_strictMono hlt_sub
      dsimp only at hstrict
      omega

private lemma prob_failSet_sub_le {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ c : R, ξ.real ((c + ·) '' ((IsLocalRing.maximalIdeal R : Ideal R) : Set R)) ≤ 1 - η)
    {n m r : ℕ} (F : Finset (Fin n)) (t : ℕ) (ht : t ≤ n) :
    (iidMatMeasure ξ n m).real
        {x | ∀ i : Fin n, i.1 < t → i ∈ F →
          ((matOfPair x).map (IsLocalRing.residue R)) i ∈ rowSpan (matOfPair x) i.1 ∧
            Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) i.1) < r} ≤
      (1 - η) ^ ((m + 1 - r) * (F.filter fun i : Fin n ↦ i.1 < t).card) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  induction t with
  | zero =>
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
      Finset.filter_false, Finset.card_empty, mul_zero, pow_zero]
    exact measureReal_le_one
  | succ t ih =>
    have iht := ih (Nat.le_of_succ_le ht)
    let i₀ : Fin n := ⟨t, ht⟩
    by_cases hi₀ : i₀ ∈ F
    · have hfilt : (F.filter fun i : Fin n ↦ i.1 < t + 1) =
          insert i₀ (F.filter fun i : Fin n ↦ i.1 < t) := by
        ext i; by_cases heq : i = i₀
        · subst heq; simp [hi₀, i₀]
        · have hne : i.1 ≠ t := fun h ↦ heq (Fin.ext h)
          simp only [Finset.mem_filter, Finset.mem_insert, heq, false_or]
          exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨hi, by omega⟩, fun ⟨hi, hlt⟩ ↦ ⟨hi, by omega⟩⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp [i₀]), mul_add, mul_one, pow_add]
      let p : Fin n × Fin m → Prop := fun a ↦ a.1 = i₀
      let eRow : Fin m ≃ {a : Fin n × Fin m // p a} :=
        { toFun := fun j ↦ ⟨(i₀, j), rfl⟩
          invFun := fun a ↦ a.1.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ha⟩ ↦ Subtype.ext (Prod.ext ha.symm rfl) }
      let e : Fin m ⊕ {a : Fin n × Fin m // ¬ p a} ≃ Fin n × Fin m :=
        (eRow.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl p)
      let P_prev := fun x : Fin n × Fin m → R ↦
        ∀ i : Fin n, i.1 < t → i ∈ F →
          ((matOfPair x).map (IsLocalRing.residue R)) i ∈ rowSpan (matOfPair x) i.1 ∧
            Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) i.1) < r
      let P_y := fun y : {a : Fin n × Fin m // ¬ p a} → R ↦ P_prev ((piSumEquiv e).symm (0, y))
      let W_y := fun y : {a : Fin n × Fin m // ¬ p a} → R ↦
        rowSpan (matOfPair ((piSumEquiv e).symm (0, y))) t
      have hrow_indep : ∀ (v : Fin m → R) (y : {a : Fin n × Fin m // ¬ p a} → R)
          (i : Fin n), i.1 < t →
          ((matOfPair ((piSumEquiv e).symm (v, y))).map (IsLocalRing.residue R)) i =
            ((matOfPair ((piSumEquiv e).symm (0, y))).map (IsLocalRing.residue R)) i :=
        fun v y i hilt ↦ by
          ext j
          have hne : ¬ p (i, j) := fun hp ↦ by
            have : i.1 = t := congrArg Fin.val hp
            omega
          have he : e.symm (i, j) = Sum.inr ⟨(i, j), hne⟩ := by
            simp [e, Equiv.sumCompl_symm_apply_of_neg hne]
          dsimp only [Matrix.map_apply, matOfPair, Matrix.of_apply]
          simp [piSumEquiv, he]
      have hspan_indep : ∀ (v : Fin m → R) (y : {a : Fin n × Fin m // ¬ p a} → R) (s : ℕ),
          s ≤ t → rowSpan (matOfPair ((piSumEquiv e).symm (v, y))) s =
            rowSpan (matOfPair ((piSumEquiv e).symm (0, y))) s := fun v y s hs ↦ by
        rw [rowSpan_def, rowSpan_def]
        congr 1; ext w; constructor <;> rintro ⟨i, hi, rfl⟩
        · exact ⟨i, hi, hrow_indep v y i (lt_of_lt_of_le hi hs)⟩
        · exact ⟨i, hi, (hrow_indep v y i (lt_of_lt_of_le hi hs)).symm⟩
      have hP_indep : ∀ x, P_prev x ↔ P_y (piSumEquiv e x).2 := fun x ↦ by
        let v := (piSumEquiv e x).1; let y := (piSumEquiv e x).2
        have hx : x = (piSumEquiv e).symm (v, y) := ((piSumEquiv e).symm_apply_apply x).symm
        change P_prev x ↔ P_prev ((piSumEquiv e).symm (0, y)); rw [hx]
        constructor <;> intro h i hilt hiF <;> obtain ⟨h1, h2⟩ := h i hilt hiF
        · rw [← hrow_indep v y i hilt, ← hspan_indep v y i.1 hilt.le]; exact ⟨h1, h2⟩
        · rw [hrow_indep v y i hilt, hspan_indep v y i.1 hilt.le]; exact ⟨h1, h2⟩
      have hP_y_prob : (Measure.pi fun _ : {a : Fin n × Fin m // ¬ p a} ↦ ξ).real {y | P_y y} =
          (iidMatMeasure ξ n m).real {x | P_prev x} := by
        rw [← measureReal_pi_marginal_eq ξ e P_y]
        congr 1; ext x; exact (hP_indep x).symm
      have hev_sub : {x : Fin n × Fin m → R |
            ∀ i : Fin n, i.1 < t + 1 → i ∈ F →
              ((matOfPair x).map (IsLocalRing.residue R)) i ∈ rowSpan (matOfPair x) i.1 ∧
                Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) i.1) < r} ⊆
          {x | P_y (piSumEquiv e x).2 ∧
            (((matOfPair x).map (IsLocalRing.residue R)) i₀ ∈ rowSpan (matOfPair x) t ∧
              Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) t) < r)} :=
        fun x hx ↦ ⟨(hP_indep x).mp fun i hilt hiF ↦ hx i (Nat.lt_succ_of_lt hilt) hiF,
          hx i₀ (Nat.lt_succ_self t) hi₀⟩
      refine (measureReal_mono hev_sub (measure_ne_top _ _)).trans ?_
      refine (measureReal_pi_indep_le_of_equiv ξ e P_y
        (fun x ↦ ((matOfPair x).map (IsLocalRing.residue R)) i₀ ∈ rowSpan (matOfPair x) t ∧
          Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) t) < r)
        (B := (1 - η) ^ (m + 1 - r)) fun y _ ↦ ?_).trans ?_
      · by_cases hdim : Module.finrank (IsLocalRing.ResidueField R) (W_y y) < r
        · have hsub : {v : Fin m → R |
                ((matOfPair ((piSumEquiv e).symm (v, y))).map (IsLocalRing.residue R)) i₀ ∈
                  rowSpan (matOfPair ((piSumEquiv e).symm (v, y))) t ∧
                Module.finrank (IsLocalRing.ResidueField R)
                  (rowSpan (matOfPair ((piSumEquiv e).symm (v, y))) t) < r} ⊆
              {v : Fin m → R | (fun j ↦ IsLocalRing.residue R (v j)) ∈ W_y y} := by
            intro v ⟨hmem, _⟩
            rw [hspan_indep v y t le_rfl] at hmem
            have hrow : ((matOfPair ((piSumEquiv e).symm (v, y))).map
                  (IsLocalRing.residue R)) i₀ =
                fun j ↦ IsLocalRing.residue R (v j) := by
              ext j
              have hp : p (i₀, j) := rfl
              have he : e.symm (i₀, j) = Sum.inl j := by
                simp [e, Equiv.sumCompl_symm_apply_of_pos hp, eRow]
              dsimp only [Matrix.map_apply, matOfPair, Matrix.of_apply]
              simp [piSumEquiv, he]
            rwa [hrow] at hmem
          refine (measureReal_mono hsub (measure_ne_top _ _)).trans
            ((prob_residue_comp_mem_submodule_le ξ hη0 hη1 hη (W_y y)).trans ?_)
          exact pow_le_pow_of_le_one (sub_nonneg.mpr hη1) (sub_le_self _ hη0) (by omega)
        · have hempty : {v : Fin m → R |
                ((matOfPair ((piSumEquiv e).symm (v, y))).map (IsLocalRing.residue R)) i₀ ∈
                  rowSpan (matOfPair ((piSumEquiv e).symm (v, y))) t ∧
                Module.finrank (IsLocalRing.ResidueField R)
                  (rowSpan (matOfPair ((piSumEquiv e).symm (v, y))) t) < r} = ∅ := by
            ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, hlt⟩; rw [hspan_indep v y t le_rfl] at hlt; exact hdim hlt
          rw [hempty, measureReal_empty]; exact pow_nonneg (sub_nonneg.mpr hη1) _
      · rw [hP_y_prob]
        exact mul_le_mul_of_nonneg_right iht (pow_nonneg (sub_nonneg.mpr hη1) _)
    · have hfilt : (F.filter fun i : Fin n ↦ i.1 < t + 1) =
          F.filter fun i : Fin n ↦ i.1 < t := by
        ext i; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hi, hilt⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hilt⟩ ↦ ⟨hi, Nat.lt_succ_of_lt hilt⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
        · exact hlt
        · have : i = i₀ := Fin.ext heq
          rw [this] at hi
          exact absurd hi hi₀
      rw [hfilt]
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans iht
      intro x hx i hilt hiF
      exact hx i (Nat.lt_succ_of_lt hilt) hiF

/-- Mod-`𝔪` rank concentration assuming only maximal-ideal coset non-concentration. -/
theorem prob_finrank_rowSpan_lt_le_of_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ c : R, ξ.real ((c + ·) '' ((IsLocalRing.maximalIdeal R : Ideal R) : Set R)) ≤ 1 - η)
    (n m r : ℕ) :
    (iidMatMeasure ξ n m).real
        {x | Module.finrank (IsLocalRing.ResidueField R)
          (rowSpan (matOfPair x) n) < r} ≤
      (2 : ℝ) ^ n * (1 - η) ^ ((m + 1 - r) * (n + 1 - r)) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let badSets : Finset (Finset (Fin n)) := Finset.univ.filter fun F ↦ n + 1 - r ≤ F.card
  have hcover :
      {x : Fin n × Fin m → R | Module.finrank (IsLocalRing.ResidueField R)
        (rowSpan (matOfPair x) n) < r} ⊆
        ⋃ F ∈ badSets,
          {x | ∀ i : Fin n, i.1 < n → i ∈ F →
            ((matOfPair x).map (IsLocalRing.residue R)) i ∈ rowSpan (matOfPair x) i.1 ∧
              Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) i.1) < r} := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨failSet (matOfPair x), ?_, ?_⟩
    · simp only [badSets, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard := le_finrank_rowSpan_add_card_failSet (matOfPair x) n le_rfl
      have hfilt : (failSet (matOfPair x)).filter (fun i : Fin n ↦ i.1 < n) =
          failSet (matOfPair x) := by ext i; simp
      rw [hfilt] at hcard; simp only [Set.mem_ofPred_eq] at hx; omega
    · intro i _ hi
      exact ⟨by simpa [failSet] using hi,
        lt_of_le_of_lt (Submodule.finrank_mono (rowSpan_mono (matOfPair x) i.2.le)) hx⟩
  calc (iidMatMeasure ξ n m).real
        {x | Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) n) < r}
      ≤ (iidMatMeasure ξ n m).real (⋃ F ∈ badSets,
          {x | ∀ i : Fin n, i.1 < n → i ∈ F →
            ((matOfPair x).map (IsLocalRing.residue R)) i ∈ rowSpan (matOfPair x) i.1 ∧
              Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) i.1) < r}) :=
        measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ F ∈ badSets, (iidMatMeasure ξ n m).real
          {x | ∀ i : Fin n, i.1 < n → i ∈ F →
            ((matOfPair x).map (IsLocalRing.residue R)) i ∈ rowSpan (matOfPair x) i.1 ∧
              Module.finrank (IsLocalRing.ResidueField R) (rowSpan (matOfPair x) i.1) < r} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ F ∈ badSets, (1 - η) ^ ((m + 1 - r) * (n + 1 - r)) := by
        refine Finset.sum_le_sum fun F hF ↦ ?_
        have hFcard : n + 1 - r ≤ F.card := (Finset.mem_filter.mp hF).2
        have hfilt : (F.filter fun i : Fin n ↦ i.1 < n) = F := by ext i; simp
        refine (prob_failSet_sub_le ξ hη0 hη1 hη F n le_rfl).trans ?_
        rw [hfilt]
        exact pow_le_pow_of_le_one (sub_nonneg.mpr hη1) (sub_le_self _ hη0)
          (Nat.mul_le_mul_left _ hFcard)
    _ ≤ (2 : ℝ) ^ n * (1 - η) ^ ((m + 1 - r) * (n + 1 - r)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr hη1) _)
        have hcard_le : badSets.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hcard_le
        exact_mod_cast hcard_le

/-- Mod-`𝔪` rank concentration: for any `n m r : ℕ`, the probability that
`M ~ ξ^{\otimes (n × m)}` has mod-`𝔪` row-span dimension `< r` is at most
`2 ^ n * (1 - η) ^ ((m + 1 - r) * (n + 1 - r))`. -/
theorem prob_finrank_rowSpan_lt_le {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ (H : AddSubgroup R), H ≠ ⊤ → ∀ c : R, ξ.real ((c + ·) '' (H : Set R)) ≤ 1 - η)
    (n m r : ℕ) :
    (iidMatMeasure ξ n m).real
        {x | Module.finrank (IsLocalRing.ResidueField R)
          (rowSpan (matOfPair x) n) < r} ≤
      (2 : ℝ) ^ n * (1 - η) ^ ((m + 1 - r) * (n + 1 - r)) :=
  prob_finrank_rowSpan_lt_le_of_maximalIdeal ξ hη0 hη1
    (fun c ↦ hη (IsLocalRing.maximalIdeal R).toAddSubgroup
      (fun htop ↦ (IsLocalRing.maximalIdeal.isMaximal R).ne_top <| by
        rw [Ideal.eq_top_iff_one]; change (1 : R) ∈ (IsLocalRing.maximalIdeal R).toAddSubgroup
        rw [htop]; trivial) c) n m r

end RankConcentration

end Papers.arxiv_2609_10894
