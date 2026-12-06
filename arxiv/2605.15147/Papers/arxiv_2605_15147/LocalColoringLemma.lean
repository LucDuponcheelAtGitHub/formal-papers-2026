module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Miyazaki, Eion Mulrenin, Cosmin
   Pohoata, Michael Zheng, "Improved Ramsey bounds for generalized Schur equations",
   arXiv:2605.15147, https://arxiv.org/abs/2605.15147v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.SimpleGraph.DistanceLayerColoring
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases

/-!
# Sharpened Local Edge-Coloring Size Bound and Odd-Cycle Ramsey Corollary

This module formalizes Section 2 of Miyazaki, Mulrenin, Pohoata, and Zheng (`arXiv:2605.15147`),
establishing the sharpened size bound `(Fintype.card V : ℝ) ≤ (χ : ℝ) ^ q * (q.factorial : ℝ) ^
(1 / (ℓ : ℝ))` for `q`-local edge colorings of complete graphs with monochromatic `ℓ`-ball
chromatic number at most `χ`, together with the resulting multicolor odd-cycle Ramsey bound
`r(C_{2ℓ+1}; q) ≤ (4ℓ - 2)^q (q!)^{1/ℓ} + 1`. All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_15147.factorialLocalWeight`: the sharpened vertex weight
  `(((χ : ℝ) ^ (C.colorDegree x)) * ((C.colorDegree x).factorial : ℝ) ^ (1 / (ℓ : ℝ)))⁻¹`, with
  `factorialLocalWeight_def`, `factorialLocalWeight_apply`,
  `factorialLocalWeight_eq_one_of_colorDegree_eq_zero`, `factorialLocalWeight_pos`,
  `factorialLocalWeight_nonneg`, `factorialLocalWeight_anti`, and
  `mul_factorialLocalWeight_le_of_colorDegree_drop`.
- `Papers.arxiv_2605_15147.sum_factorialLocalWeight_le_one`: the total factorial local vertex
  weight on `TopEdgeLabeling V K` is at most `1` whenever every monochromatic closed `ℓ`-ball is
  `χ`-colorable, proved by strong induction on `Fintype.card V` via a vertex of minimum color
  degree `d` with the `d = 1` and `2 ≤ d` case split.
- `Papers.arxiv_2605_15147.card_le_of_isLocalEdgeColoring_factorial`,
  `Papers.arxiv_2605_15147.card_le_of_isLocalEdgeColoring_factorial_of_colorable`, and
  `Papers.arxiv_2605_15147.natCard_le_of_isLocalEdgeColoring_factorial`: complete-graph vertex
  bounds for `q`-local edge colorings.
- `Papers.arxiv_2605_15147.factorial_rpow_lt_pow_div`,
  `Papers.arxiv_2605_15147.pow_mul_factorial_rpow_lt_pow_mul_pow_div`,
  `Papers.arxiv_2605_15147.card_le_of_cycleGraph_free_edgeLabeling`,
  `Papers.arxiv_2605_15147.edgeRamseyNumber_oddCycle_le`, and
  `Papers.arxiv_2605_15147.edgeRamseyNumber_oddCycle_lt_pow_bound`: strict improvement of the
  `(q!)^{1/ℓ}` factor over `q^{q/ℓ}` for `2 ≤ q` and `1 ≤ ℓ`, and the multicolor odd-cycle Ramsey
  bound `(edgeRamseyNumber (fun _ : Fin q ↦ cycleGraph (2 * ℓ + 1)) : ℝ) ≤
  (4 * (ℓ : ℝ) - 2) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) + 1`.
- `Papers.arxiv_2605_15147.exists_sharp_factorial_localEdgeColoring_fin_two` and
  `Papers.arxiv_2605_15147.exists_rainbow_factorial_localEdgeColoring_fin_three`: sharpness and
  non-degenerate `2`-local witnesses.

## Source correspondence

- Section 2 (lines 284–410 of
  `IMPROVED_RAMSEY_BOUNDS_FOR_GENERALIZED_SCHUR_EQUATIONS.tex`):
  - Vertex weight definition (lines 311–316): `factorialLocalWeight`.
  - Total weight bound `w(V(G)) ≤ 1` (lines 319–398): `sum_factorialLocalWeight_le_one`.
  - Lemma 2.1 (lines 297–307): `card_le_of_isLocalEdgeColoring_factorial`,
    `card_le_of_isLocalEdgeColoring_factorial_of_colorable`, and
    `natCard_le_of_isLocalEdgeColoring_factorial`.
  - Remark 2.2 (lines 282, 292–295, and 400–409):
    `factorial_rpow_lt_pow_div`, `pow_mul_factorial_rpow_lt_pow_mul_pow_div`,
    `card_le_of_cycleGraph_free_edgeLabeling`, `edgeRamseyNumber_oddCycle_le`, and
    `edgeRamseyNumber_oddCycle_lt_pow_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15147

open SimpleGraph

section FactorialWeight

/-- Sharpened factorial local vertex weight
`(((χ : ℝ) ^ (C.colorDegree x)) * ((C.colorDegree x).factorial : ℝ) ^ (1 / (ℓ : ℝ)))⁻¹`
assigned to a vertex `x` under an edge labeling `C`. -/
@[nolint defsWithUnderscore]
noncomputable def factorialLocalWeight {V K : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (ℓ χ : ℕ) (x : V) : ℝ :=
  (((χ : ℝ) ^ (C.colorDegree x)) * ((C.colorDegree x).factorial : ℝ) ^ (1 / (ℓ : ℝ)))⁻¹

/-- Unapplied definitional equation for `factorialLocalWeight`. -/
lemma factorialLocalWeight_def {V K : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (ℓ χ : ℕ) :
    factorialLocalWeight C ℓ χ = fun x ↦
      (((χ : ℝ) ^ (C.colorDegree x)) * ((C.colorDegree x).factorial : ℝ) ^ (1 / (ℓ : ℝ)))⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `factorialLocalWeight`. -/
@[simp, grind =]
lemma factorialLocalWeight_apply {V K : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (ℓ χ : ℕ) (x : V) :
    factorialLocalWeight C ℓ χ x =
      (((χ : ℝ) ^ (C.colorDegree x)) * ((C.colorDegree x).factorial : ℝ) ^ (1 / (ℓ : ℝ)))⁻¹ := by
  rfl

/-- At any vertex of color degree `0`, the factorial local vertex weight equals `1`. -/
lemma factorialLocalWeight_eq_one_of_colorDegree_eq_zero {V K : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (ℓ χ : ℕ) {x : V} (hx : C.colorDegree x = 0) :
    factorialLocalWeight C ℓ χ x = 1 := by
  rw [factorialLocalWeight_apply, hx]
  simp

/-- Positivity of `factorialLocalWeight` whenever `1 ≤ χ`. -/
lemma factorialLocalWeight_pos {V K : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling K)
    {ℓ : ℕ} {χ : ℕ} (hχ : 1 ≤ χ) (x : V) :
    0 < factorialLocalWeight C ℓ χ x := by
  rw [factorialLocalWeight_apply]
  have hχ_pos : (0 : ℝ) < χ := Nat.cast_pos.mpr hχ
  have hfac_pos : (0 : ℝ) < (C.colorDegree x).factorial :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact inv_pos.mpr (mul_pos (pow_pos hχ_pos _) (Real.rpow_pos_of_pos hfac_pos _))

/-- Nonnegativity of `factorialLocalWeight` for all parameters `ℓ` and `χ`. -/
lemma factorialLocalWeight_nonneg {V K : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling K)
    (ℓ χ : ℕ) (x : V) :
    0 ≤ factorialLocalWeight C ℓ χ x := by
  rw [factorialLocalWeight_apply]
  exact inv_nonneg.mpr (mul_nonneg (pow_nonneg (Nat.cast_nonneg χ) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Antitonicity of `factorialLocalWeight` with respect to color degree when `1 ≤ χ`. -/
lemma factorialLocalWeight_anti {V₁ V₂ K₁ K₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {C₁ : G₁.EdgeLabeling K₁} {C₂ : G₂.EdgeLabeling K₂}
    {ℓ χ : ℕ} (hχ : 1 ≤ χ) {v₁ : V₁} {v₂ : V₂}
    (hdeg : C₁.colorDegree v₁ ≤ C₂.colorDegree v₂) :
    factorialLocalWeight C₂ ℓ χ v₂ ≤ factorialLocalWeight C₁ ℓ χ v₁ := by
  rw [factorialLocalWeight_apply, factorialLocalWeight_apply]
  have hχ1 : (1 : ℝ) ≤ χ := by exact_mod_cast hχ
  have hχ_pos : (0 : ℝ) < χ := Nat.cast_pos.mpr hχ
  have hpow : (χ : ℝ) ^ (C₁.colorDegree v₁) ≤ (χ : ℝ) ^ (C₂.colorDegree v₂) :=
    pow_right_mono₀ hχ1 hdeg
  have hfac : ((C₁.colorDegree v₁).factorial : ℝ) ^ (1 / (ℓ : ℝ)) ≤
      ((C₂.colorDegree v₂).factorial : ℝ) ^ (1 / (ℓ : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le hdeg)
      (one_div_nonneg.mpr (Nat.cast_nonneg ℓ))
  have hpos₁ : 0 < (χ : ℝ) ^ (C₁.colorDegree v₁) *
      ((C₁.colorDegree v₁).factorial : ℝ) ^ (1 / (ℓ : ℝ)) :=
    mul_pos (pow_pos hχ_pos _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
  exact inv_anti₀ hpos₁ (mul_le_mul hpow hfac
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg χ) _))

/-- Color-degree drop amplification for `factorialLocalWeight`: if `1 ≤ χ`,
`d ≤ C₁.colorDegree v₁`, and `C₂.colorDegree v₂ + 1 ≤ C₁.colorDegree v₁`, then reducing the color
degree from `C₁.colorDegree v₁` to `C₂.colorDegree v₂` multiplies the factorial local weight by at
least `(χ : ℝ) * (d : ℝ) ^ (1 / (ℓ : ℝ))`. -/
lemma mul_factorialLocalWeight_le_of_colorDegree_drop
    {V₁ V₂ K₁ K₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {C₁ : G₁.EdgeLabeling K₁} {C₂ : G₂.EdgeLabeling K₂}
    {ℓ χ d : ℕ} (hχ : 1 ≤ χ) {v₁ : V₁} {v₂ : V₂}
    (hd : d ≤ C₁.colorDegree v₁)
    (hdrop : C₂.colorDegree v₂ + 1 ≤ C₁.colorDegree v₁) :
    (χ : ℝ) * (d : ℝ) ^ (1 / (ℓ : ℝ)) * factorialLocalWeight C₁ ℓ χ v₁ ≤
      factorialLocalWeight C₂ ℓ χ v₂ := by
  let k₀ : ℕ := C₁.colorDegree v₁
  let k₁ : ℕ := C₂.colorDegree v₂
  have hk₁_le : k₁ ≤ k₀ - 1 := by omega
  have hχ1 : (1 : ℝ) ≤ χ := by exact_mod_cast hχ
  have hχ_pos : (0 : ℝ) < χ := Nat.cast_pos.mpr hχ
  let A : ℝ := (χ : ℝ) * (d : ℝ) ^ (1 / (ℓ : ℝ))
  let D₀ : ℝ := (χ : ℝ) ^ k₀ * (k₀.factorial : ℝ) ^ (1 / (ℓ : ℝ))
  let D₁ : ℝ := (χ : ℝ) ^ k₁ * (k₁.factorial : ℝ) ^ (1 / (ℓ : ℝ))
  have hD₀_pos : 0 < D₀ := mul_pos (pow_pos hχ_pos _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
  have hD₁_pos : 0 < D₁ := mul_pos (pow_pos hχ_pos _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
  have hpow : (χ : ℝ) * (χ : ℝ) ^ k₁ ≤ (χ : ℝ) ^ k₀ := by
    calc (χ : ℝ) * (χ : ℝ) ^ k₁ = (χ : ℝ) ^ (k₁ + 1) := (pow_succ' (χ : ℝ) k₁).symm
      _ ≤ (χ : ℝ) ^ k₀ := pow_right_mono₀ hχ1 hdrop
  have hnat_fac : d * k₁.factorial ≤ k₀.factorial := by
    calc d * k₁.factorial ≤ k₀ * (k₀ - 1).factorial :=
          Nat.mul_le_mul hd (Nat.factorial_le hk₁_le)
      _ = k₀.factorial := Nat.mul_factorial_pred (by omega)
  have hfac : (d : ℝ) ^ (1 / (ℓ : ℝ)) * (k₁.factorial : ℝ) ^ (1 / (ℓ : ℝ)) ≤
      (k₀.factorial : ℝ) ^ (1 / (ℓ : ℝ)) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg _))
      (by exact_mod_cast hnat_fac) (one_div_nonneg.mpr (Nat.cast_nonneg ℓ))
  have hmul_le : A * D₁ ≤ D₀ := by
    calc A * D₁
        = ((χ : ℝ) * (χ : ℝ) ^ k₁) *
            ((d : ℝ) ^ (1 / (ℓ : ℝ)) * (k₁.factorial : ℝ) ^ (1 / (ℓ : ℝ))) := by
            simp only [A, D₁]; ring
      _ ≤ (χ : ℝ) ^ k₀ * (k₀.factorial : ℝ) ^ (1 / (ℓ : ℝ)) :=
          mul_le_mul hpow hfac
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (pow_nonneg (Nat.cast_nonneg χ) _)
  rw [factorialLocalWeight_apply, factorialLocalWeight_apply]
  change A * D₀⁻¹ ≤ D₁⁻¹
  calc A * D₀⁻¹
      = A * (D₁ * D₁⁻¹) * D₀⁻¹ := by rw [mul_inv_cancel₀ hD₁_pos.ne', mul_one]
    _ = (A * D₁) * (D₁⁻¹ * D₀⁻¹) := by ring
    _ ≤ D₀ * (D₁⁻¹ * D₀⁻¹) :=
        mul_le_mul_of_nonneg_right hmul_le (mul_nonneg (inv_nonneg.mpr hD₁_pos.le)
          (inv_nonneg.mpr hD₀_pos.le))
    _ = D₁⁻¹ * (D₀ * D₀⁻¹) := by ring
    _ = D₁⁻¹ := by rw [mul_inv_cancel₀ hD₀_pos.ne', mul_one]

end FactorialWeight

section TotalWeightBound

variable {V V' K : Type*}

private def labelGraphHomPullback {C : TopEdgeLabeling V K} (f : V' ↪ V) (c : K) :
    ((C.pullback f).labelGraph c) →g (C.labelGraph c) where
  toFun := f
  map_rel' {x y} hxy := by
    rw [TopEdgeLabeling.labelGraph_adj] at hxy ⊢
    exact ⟨f.injective.ne hxy.1, hxy.2⟩

private lemma colorable_induce_metricBall_pullback {C : TopEdgeLabeling V K} {χ ℓ : ℕ}
    (f : V' ↪ V)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).Colorable χ)
    (u : V') (c : K) :
    (((C.pullback f).labelGraph c).induce
      (((C.pullback f).labelGraph c).metricBall u ℓ)).Colorable χ := by
  let φ : ((C.pullback f).labelGraph c) →g (C.labelGraph c) := labelGraphHomPullback f c
  have hmem : ∀ y ∈ ((C.pullback f).labelGraph c).metricBall u ℓ,
      f y ∈ (C.labelGraph c).metricBall (f u) ℓ := fun y hy ↦
    (φ.edist_le u y).trans (mem_metricBall_iff.mp hy)
  let ψ : (((C.pullback f).labelGraph c).induce
      (((C.pullback f).labelGraph c).metricBall u ℓ)) →g
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall (f u) ℓ)) :=
    { toFun := fun y ↦ ⟨f y.1, hmem y.1 y.2⟩
      map_rel' := fun hxy ↦ φ.map_adj hxy }
  exact (hcol (f u) c).of_hom ψ

private noncomputable def setSum [Fintype V] (s : Set V) (w : V → ℝ) : ℝ := by
  classical
  exact ∑ u : V, if u ∈ s then w u else 0

private lemma setSum_def [Fintype V] (s : Set V) (w : V → ℝ) :
    setSum s w = @Finset.sum V ℝ _ Finset.univ
      (fun u ↦ @ite ℝ (u ∈ s) (Classical.propDecidable _) (w u) 0) := rfl

private lemma setSum_eq_sum_ite [Fintype V] (s : Set V) [DecidablePred (· ∈ s)] (w : V → ℝ) :
    setSum s w = ∑ u : V, if u ∈ s then w u else 0 := by
  rw [setSum_def]
  congr 1
  ext u
  split_ifs <;> rfl

private lemma setSum_univ [Fintype V] (w : V → ℝ) : setSum Set.univ w = ∑ u : V, w u := by
  classical
  rw [setSum_eq_sum_ite]
  simp

private lemma setSum_singleton [Fintype V] (v : V) (w : V → ℝ) : setSum {v} w = w v := by
  classical
  rw [setSum_eq_sum_ite]
  simp

private lemma setSum_nonneg [Fintype V] {s : Set V} {w : V → ℝ} (hw0 : ∀ x, 0 ≤ w x) :
    0 ≤ setSum s w := by
  classical
  rw [setSum_eq_sum_ite]
  exact Finset.sum_nonneg fun u _ ↦ by split_ifs <;> [exact hw0 u; exact le_rfl]

private lemma setSum_mono [Fintype V] {s t : Set V} (hst : s ⊆ t) {w : V → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) : setSum s w ≤ setSum t w := by
  classical
  rw [setSum_eq_sum_ite, setSum_eq_sum_ite]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hs : u ∈ s
  · simp [hs, hst hs]
  · by_cases ht : u ∈ t <;> simp [hs, ht, hw0 u]

private lemma setSum_le_setSum [Fintype V] {s : Set V} {f g : V → ℝ}
    (hfg : ∀ x ∈ s, f x ≤ g x) : setSum s f ≤ setSum s g := by
  classical
  rw [setSum_eq_sum_ite, setSum_eq_sum_ite]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hs : u ∈ s <;> simp [hs, hfg]

private lemma setSum_mul_left [Fintype V] (s : Set V) (c : ℝ) (w : V → ℝ) :
    c * setSum s w = setSum s (fun x ↦ c * w x) := by
  classical
  rw [setSum_eq_sum_ite, setSum_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> simp

private lemma setSum_union [Fintype V] {s t : Set V} (hdisj : Disjoint s t) (w : V → ℝ) :
    setSum (s ∪ t) w = setSum s w + setSum t w := by
  classical
  rw [setSum_eq_sum_ite, setSum_eq_sum_ite, setSum_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hs : u ∈ s
  · simp [hs, Set.disjoint_left.mp hdisj hs]
  · by_cases ht : u ∈ t <;> simp [hs, ht]

private lemma setSum_add_compl [Fintype V] (s : Set V) (w : V → ℝ) :
    setSum s w + setSum sᶜ w = ∑ u : V, w u := by
  rw [← setSum_union disjoint_compl_right, Set.union_compl_self, setSum_univ]

private lemma setSum_biUnion_le [Fintype V] {ι : Type*} (I : Finset ι) (f : ι → Set V)
    {w : V → ℝ} (hw0 : ∀ x, 0 ≤ w x) :
    setSum (⋃ c ∈ I, f c) w ≤ ∑ c ∈ I, setSum (f c) w := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [setSum_eq_sum_ite]
    simp
  | @insert a s has ih =>
    have hunion : (⋃ c ∈ insert a s, f c) = f a ∪ (⋃ c ∈ s, f c) := by ext u; simp
    have hsplit : setSum (f a ∪ (⋃ c ∈ s, f c)) w ≤
        setSum (f a) w + setSum (⋃ c ∈ s, f c) w := by
      rw [setSum_eq_sum_ite, setSum_eq_sum_ite, setSum_eq_sum_ite, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases ha : u ∈ f a <;> by_cases hs : u ∈ ⋃ c ∈ s, f c <;> simp [ha, hs, hw0 u]
    rw [hunion, Finset.sum_insert has]
    exact hsplit.trans (by gcongr)

private lemma setSum_metricBall_succ [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ)
    (w : V → ℝ) :
    setSum (G.metricBall v (r + 1)) w =
      setSum (G.metricBall v r) w + setSum (G.metricSphere v (r + 1)) w := by
  have hunion : G.metricBall v (r + 1) = G.metricBall v r ∪ G.metricSphere v (r + 1) := by
    ext u
    simp only [Set.mem_union, mem_metricBall_iff, mem_metricSphere_iff]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with heq | hlt
      · exact Or.inr heq
      · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
        rw [← hd] at hlt ⊢
        exact Or.inl (by exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hlt))
    · rintro (h | h)
      · exact h.trans (Nat.cast_le.mpr (Nat.le_succ r))
      · exact h.le
  have hdisj : Disjoint (G.metricBall v r) (G.metricSphere v (r + 1)) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    rw [mem_metricBall_iff] at h1
    rw [mem_metricSphere_iff] at h2
    rw [h2] at h1
    have hlt : (r : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self r
    exact absurd (hlt.trans_le h1) (lt_irrefl _)
  rw [hunion, setSum_union hdisj]

private lemma setSum_subtype [Fintype V] {U A : Set V} [Fintype {x : V // x ∈ U}]
    (hAU : A ⊆ U) (w : V → ℝ) :
    setSum {x : {x : V // x ∈ U} | x.1 ∈ A} (fun x ↦ w x.1) = setSum A w := by
  classical
  rw [setSum_eq_sum_ite, setSum_eq_sum_ite, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hAU (Finset.mem_filter.mp hx).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma exists_indep_subset_weight_ge [Fintype V]
    {G : SimpleGraph V} {χ : ℕ} (hχ : 1 ≤ χ) {S : Set V}
    (hcol : (G.induce S).Colorable χ) (w : V → ℝ) (hw0 : ∀ x, 0 ≤ w x) :
    ∃ S' : Set V, S' ⊆ S ∧ G.IsIndepSet S' ∧ setSum S w ≤ (χ : ℝ) * setSum S' w := by
  classical
  let col : (G.induce S).Coloring (Fin χ) := Classical.choice hcol
  let part : Fin χ → Set V := fun a ↦ {x : V | ∃ hx : x ∈ S, col ⟨x, hx⟩ = a}
  have hcov : S ⊆ ⋃ a ∈ (Finset.univ : Finset (Fin χ)), part a := fun x hxS ↦
    Set.mem_iUnion₂.mpr ⟨col ⟨x, hxS⟩, Finset.mem_univ _, hxS, rfl⟩
  have hsum : setSum S w ≤ ∑ a : Fin χ, setSum (part a) w :=
    (setSum_mono hcov hw0).trans (setSum_biUnion_le Finset.univ part hw0)
  have hne : (Finset.univ : Finset (Fin χ)).Nonempty := ⟨⟨0, hχ⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, hamax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin χ))
    (fun b ↦ setSum (part b) w) hne
  refine ⟨part a, fun x ⟨hxS, _⟩ ↦ hxS, ?_, ?_⟩
  · rintro x ⟨hxS, hxc⟩ y ⟨hyS, hyc⟩ _ hadj
    have hadj' : (G.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
    exact col.valid hadj' (hxc.trans hyc.symm)
  · calc setSum S w ≤ ∑ b : Fin χ, setSum (part b) w := hsum
      _ ≤ ∑ _b : Fin χ, setSum (part a) w := Finset.sum_le_sum fun b hb ↦ hamax b hb
      _ = (χ : ℝ) * setSum (part a) w := by simp

private lemma mem_incidentColorSet_of_mem_metricBall
    {C : TopEdgeLabeling V K} {v x : V} {c : K} {i : ℕ}
    (hc : c ∈ C.incidentColorSet v) (hx : x ∈ (C.labelGraph c).metricBall v i) :
    c ∈ C.incidentColorSet x := by
  by_cases hxv : x = v
  · exact hxv ▸ hc
  · have hne_top : (C.labelGraph c).edist x v ≠ ⊤ := by
      rw [edist_comm]
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top i) (mem_metricBall_iff.mp hx)
    obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top hne_top
    cases p with
    | nil => exact absurd rfl hxv
    | @cons _ y _ hxy _ =>
      exact EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj.mpr ⟨y, hxy⟩

private lemma colorDegree_pullback_subtype_add_one_le {C : TopEdgeLabeling V K}
    {U : Set V} [Finite V] (x : {z : V // z ∈ U}) {c : K}
    (hc : c ∈ C.incidentColorSet x.1)
    (hno : ∀ z ∈ U, ¬ (C.labelGraph c).Adj x.1 z) :
    (C.pullback (Function.Embedding.subtype (· ∈ U))).colorDegree x + 1 ≤
      C.colorDegree x.1 := by
  have hfin : (C.incidentColorSet x.1).Finite := C.finite_incidentColorSet_of_finite x.1
  have hsub : (C.pullback (Function.Embedding.subtype (· ∈ U))).incidentColorSet x ⊆
      C.incidentColorSet x.1 \ {c} := by
    rintro d ⟨u, hu, rfl⟩
    refine ⟨⟨u.1, Subtype.coe_ne_coe.mpr hu, rfl⟩, fun hd ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hd
    exact hno u.1 u.2
      ((TopEdgeLabeling.labelGraph_adj x.1 u.1).mpr ⟨Subtype.coe_ne_coe.mpr hu, hd⟩)
  have hle := Set.ncard_le_ncard hsub hfin.sdiff
  rw [Set.ncard_sdiff_singleton_of_mem hc] at hle
  have hpos : 0 < (C.incidentColorSet x.1).ncard := (Set.ncard_pos hfin).mpr ⟨c, hc⟩
  rw [EdgeLabeling.colorDegree_def, EdgeLabeling.colorDegree_def]
  omega

private lemma exists_color_sphere_one_bound_colorDegree [Fintype V]
    {C : TopEdgeLabeling V K} {ℓ χ : ℕ} (v u₀ : V) (hu₀ : u₀ ≠ v) :
    ∃ c ∈ C.incidentColorSet v,
      setSum ({v}ᶜ : Set V) (factorialLocalWeight C ℓ χ) ≤
        (C.colorDegree v : ℝ) *
          setSum ((C.labelGraph c).metricSphere v 1) (factorialLocalWeight C ℓ χ) := by
  classical
  let w : V → ℝ := factorialLocalWeight C ℓ χ
  have hw0 : ∀ x, 0 ≤ w x := factorialLocalWeight_nonneg C ℓ χ
  have hfin : (C.incidentColorSet v).Finite := C.finite_incidentColorSet_of_finite v
  let I : Finset K := hfin.toFinset
  have hI_card : I.card = C.colorDegree v := by
    rw [EdgeLabeling.colorDegree_def, Set.ncard_eq_toFinset_card _ hfin]
  let N : K → Set V := fun c ↦ (C.labelGraph c).metricSphere v 1
  have hI_ne : I.Nonempty :=
    ⟨C.get v u₀ hu₀.symm, hfin.mem_toFinset.mpr (C.mem_incidentColorSet_of_adj hu₀.symm)⟩
  have hcov : ({v}ᶜ : Set V) ⊆ ⋃ c ∈ I, N c := by
    intro u hu
    have huv : v ≠ u := Ne.symm hu
    refine Set.mem_iUnion₂.mpr ⟨C.get v u huv,
      hfin.mem_toFinset.mpr (C.mem_incidentColorSet_of_adj huv), ?_⟩
    rw [mem_metricSphere_iff, Nat.cast_one, edist_eq_one_iff_adj, TopEdgeLabeling.labelGraph_adj]
    exact ⟨huv, rfl⟩
  obtain ⟨c, hcI, hcmax⟩ := Finset.exists_max_image I (fun c ↦ setSum (N c) w) hI_ne
  refine ⟨c, hfin.mem_toFinset.mp hcI, ?_⟩
  calc setSum ({v}ᶜ : Set V) w
      ≤ ∑ a ∈ I, setSum (N a) w := (setSum_mono hcov hw0).trans (setSum_biUnion_le I N hw0)
    _ ≤ ∑ _a ∈ I, setSum (N c) w := Finset.sum_le_sum fun a ha ↦ hcmax a ha
    _ = (I.card : ℝ) * setSum (N c) w := by simp
    _ = (C.colorDegree v : ℝ) * setSum (N c) w := by rw [hI_card]

private lemma exists_ball_step_le_of_two_le [Fintype V]
    {C : TopEdgeLabeling V K} {d ℓ χ : ℕ} (hd2 : 2 ≤ d) (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ)
    {v : V} {c : K}
    (hsphere : setSum ({v}ᶜ : Set V) (factorialLocalWeight C ℓ χ) ≤
      (d : ℝ) * setSum ((C.labelGraph c).metricSphere v 1) (factorialLocalWeight C ℓ χ)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ ℓ ∧
      setSum ((C.labelGraph c).metricSphere v (i + 1)) (factorialLocalWeight C ℓ χ) ≤
        ((d : ℝ) ^ (1 / (ℓ : ℝ)) - 1) *
          setSum ((C.labelGraph c).metricBall v i) (factorialLocalWeight C ℓ χ) := by
  let Gc := C.labelGraph c
  let w : V → ℝ := factorialLocalWeight C ℓ χ
  have hw0 : ∀ x, 0 ≤ w x := factorialLocalWeight_nonneg C ℓ χ
  have hd_gt : (1 : ℝ) < d := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hd2
  have htotal_lt : ∑ u : V, w u < (d : ℝ) * setSum (Gc.metricBall v 1) w := by
    have hsplit : ∑ u : V, w u = w v + setSum ({v}ᶜ : Set V) w := by
      simpa [setSum_singleton] using (setSum_add_compl ({v} : Set V) w).symm
    have hB1 : setSum (Gc.metricBall v 1) w = w v + setSum (Gc.metricSphere v 1) w := by
      simpa [metricBall_zero, setSum_singleton] using setSum_metricBall_succ Gc v 0 w
    rw [hsplit, hB1, mul_add]
    exact add_lt_add_of_lt_of_le
      (lt_mul_of_one_lt_left (factorialLocalWeight_pos C hχ v) hd_gt) hsphere
  by_contra hno
  push Not at hno
  let α : ℝ := (d : ℝ) ^ (1 / (ℓ : ℝ))
  have hα_nonneg : 0 ≤ α := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hstep : ∀ i : ℕ, 1 ≤ i → i ≤ ℓ →
      α * setSum (Gc.metricBall v i) w < setSum (Gc.metricBall v (i + 1)) w := by
    intro i hi1 hiℓ
    have hlt := hno i hi1 hiℓ
    rw [setSum_metricBall_succ Gc v i w]
    dsimp only [α, Gc, w] at hlt ⊢
    linarith
  have hchain : ∀ j : ℕ, 1 ≤ j → j ≤ ℓ →
      α ^ j * setSum (Gc.metricBall v 1) w ≤ setSum (Gc.metricBall v (1 + j)) w := by
    intro j hj1
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjℓ
      by_cases hj0 : j = 0
      · subst hj0
        simpa using (hstep 1 le_rfl hℓ).le
      · have ih' := ih (Nat.pos_of_ne_zero hj0) (Nat.le_of_succ_le hjℓ)
        have hs := hstep (1 + j) (by omega) (by omega)
        calc α ^ (j + 1) * setSum (Gc.metricBall v 1) w
            = α * (α ^ j * setSum (Gc.metricBall v 1) w) := by ring
          _ ≤ α * setSum (Gc.metricBall v (1 + j)) w := mul_le_mul_of_nonneg_left ih' hα_nonneg
          _ ≤ setSum (Gc.metricBall v (1 + j + 1)) w := hs.le
  have hℓ_pow : α ^ ℓ = (d : ℝ) := by
    have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc α ^ ℓ = ((d : ℝ) ^ (1 / (ℓ : ℝ))) ^ (ℓ : ℝ) := by rw [Real.rpow_natCast]
      _ = (d : ℝ) ^ ((1 / (ℓ : ℝ)) * (ℓ : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg d)]
      _ = (d : ℝ) := by rw [one_div_mul_cancel hℓ0, Real.rpow_one]
  have hcontra : ∑ u : V, w u < ∑ u : V, w u :=
    htotal_lt.trans_le (by
      rw [← hℓ_pow]
      exact (hchain ℓ hℓ le_rfl).trans
        ((setSum_mono (Set.subset_univ _) hw0).trans_eq (setSum_univ w)))
  exact lt_irrefl _ hcontra

private lemma sum_factorialLocalWeight_le_one_aux (ℓ χ : ℕ) (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {K : Type*} (C : TopEdgeLabeling V K),
      Fintype.card V = n →
      (∀ (v : V) (c : K),
        ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).Colorable χ) →
      ∑ v : V, factorialLocalWeight C ℓ χ v ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ K C hcard hcol
    classical
    by_cases hn0 : n = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
      simp
    by_cases hn1 : n = 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      have huniq : Finset.univ = ({v₀} : Finset V) :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_univ v₀, fun x _ ↦ Subsingleton.elim x v₀⟩
      have hdeg : C.colorDegree v₀ = 0 := by
        have hemp : C.incidentColorSet v₀ = ∅ := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_empty_iff_false,
            iff_false, not_exists]
          intro u hu
          exact absurd (Subsingleton.elim v₀ u) hu
        simp [EdgeLabeling.colorDegree_def, hemp]
      rw [huniq, Finset.sum_singleton,
        factorialLocalWeight_eq_one_of_colorDegree_eq_zero C ℓ χ hdeg]
    have hn2 : 2 ≤ Fintype.card V := by omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn2
    obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image Finset.univ
      (fun x ↦ C.colorDegree x) Finset.univ_nonempty
    let d : ℕ := C.colorDegree v
    have hd_min : ∀ x : V, d ≤ C.colorDegree x := fun x ↦ hv_min x (Finset.mem_univ x)
    obtain ⟨u₀, hu₀⟩ := exists_ne v
    have hfin_v : (C.incidentColorSet v).Finite := C.finite_incidentColorSet_of_finite v
    have hd_pos : 1 ≤ d := (Set.ncard_pos hfin_v).mpr
      ⟨C.get v u₀ hu₀.symm, C.mem_incidentColorSet_of_adj hu₀.symm⟩
    let w : V → ℝ := factorialLocalWeight C ℓ χ
    have hw0 : ∀ x, 0 ≤ w x := factorialLocalWeight_nonneg C ℓ χ
    rcases eq_or_lt_of_le hd_pos with hd_eq1 | hd_gt1
    · -- Case 1: minimum color degree `d = 1`
      have hncard1 : (C.incidentColorSet v).ncard = 1 := hd_eq1.symm
      obtain ⟨c, hc_eq⟩ := Set.ncard_eq_one.mp hncard1
      have hc_mem : c ∈ C.incidentColorSet v := by simp [hc_eq]
      let Gc := C.labelGraph c
      have hadj_all : ∀ u : V, v ≠ u → Gc.Adj v u := by
        intro u huv
        have hmem_c : C.get v u huv ∈ C.incidentColorSet v := C.mem_incidentColorSet_of_adj huv
        rw [hc_eq, Set.mem_singleton_iff] at hmem_c
        exact (TopEdgeLabeling.labelGraph_adj v u).mpr ⟨huv, hmem_c⟩
      have hball_univ : Gc.metricBall v 1 = Set.univ := by
        ext u
        simp only [Set.mem_univ, iff_true, mem_metricBall_iff]
        by_cases huv : v = u
        · subst huv; simp
        · rw [edist_eq_one_iff_adj.mpr (hadj_all u huv)]; simp
      have huniv_sub : (Set.univ : Set V) ⊆ Gc.metricBall v ℓ :=
        hball_univ.symm.subset.trans (Gc.metricBall_mono hℓ)
      let ι : (Gc.induce Set.univ) →g (Gc.induce (Gc.metricBall v ℓ)) :=
        ⟨fun x ↦ ⟨x.1, huniv_sub x.2⟩, fun hxy ↦ hxy⟩
      obtain ⟨S, _, hS_indep, hS_wt⟩ :=
        exists_indep_subset_weight_ge hχ ((hcol v c).of_hom ι) w hw0
      let V' := {x : V // x ∈ S}
      let C' : TopEdgeLabeling V' K := C.pullback (Function.Embedding.subtype (· ∈ S))
      have hS_lt : Fintype.card V' < n := by
        have hvu₀ : Gc.Adj v u₀ := hadj_all u₀ hu₀.symm
        have hex : ∃ z : V, z ∉ S := by
          by_cases hvS : v ∈ S
          · exact ⟨u₀, fun hu₀S ↦ hS_indep hvS hu₀S hu₀.symm hvu₀⟩
          · exact ⟨v, hvS⟩
        obtain ⟨z, hz⟩ := hex
        rw [← hcard]
        exact Fintype.card_subtype_lt hz
      have hIH := ih (Fintype.card V') hS_lt C' rfl
        (colorable_induce_metricBall_pullback (Function.Embedding.subtype (· ∈ S)) hcol)
      have hw_S : ∀ x : V', (χ : ℝ) * w x.1 ≤ factorialLocalWeight C' ℓ χ x := by
        intro x
        have hx_ball : x.1 ∈ Gc.metricBall v 1 := hball_univ.symm ▸ Set.mem_univ x.1
        have hc_x : c ∈ C.incidentColorSet x.1 :=
          mem_incidentColorSet_of_mem_metricBall hc_mem hx_ball
        have hno : ∀ z ∈ S, ¬ Gc.Adj x.1 z := fun z hz hxz ↦
          hS_indep x.2 hz hxz.ne hxz
        have hdrop : C'.colorDegree x + 1 ≤ C.colorDegree x.1 :=
          colorDegree_pullback_subtype_add_one_le x hc_x hno
        have h1 : 1 ≤ C.colorDegree x.1 := hd_pos.trans (hd_min x.1)
        have hstep := mul_factorialLocalWeight_le_of_colorDegree_drop (ℓ := ℓ) hχ h1 hdrop
        simpa [w] using hstep
      have hsum_S : (χ : ℝ) * setSum S w ≤ ∑ x : V', factorialLocalWeight C' ℓ χ x := by
        have huniv' : ({x : V' | x.1 ∈ S} : Set V') = Set.univ := by
          ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
        rw [← setSum_subtype (U := S) Set.Subset.rfl w, setSum_mul_left, ← setSum_univ, ← huniv']
        exact setSum_le_setSum fun x _ ↦ hw_S x
      calc ∑ u : V, w u
          = setSum Set.univ w := (setSum_univ w).symm
        _ ≤ (χ : ℝ) * setSum S w := hS_wt
        _ ≤ ∑ x : V', factorialLocalWeight C' ℓ χ x := hsum_S
        _ ≤ 1 := hIH
    · -- Case 2: minimum color degree `2 ≤ d`
      have hd2 : 2 ≤ d := hd_gt1
      obtain ⟨c, hc, hsphere⟩ := exists_color_sphere_one_bound_colorDegree (ℓ := ℓ) (χ := χ)
        v u₀ hu₀
      obtain ⟨i, hi1, hiℓ, hstep⟩ := exists_ball_step_le_of_two_le hd2 hℓ hχ hsphere
      let Gc := C.labelGraph c
      let S : Set V := Gc.metricBall v i
      have hS_sub : S ⊆ Gc.metricBall v ℓ := Gc.metricBall_mono hiℓ
      let ι : (Gc.induce S) →g (Gc.induce (Gc.metricBall v ℓ)) :=
        ⟨fun x ↦ ⟨x.1, hS_sub x.2⟩, fun hxy ↦ hxy⟩
      obtain ⟨S', hS'_sub, hS'_indep, hS'_wt⟩ :=
        exists_indep_subset_weight_ge hχ ((hcol v c).of_hom ι) w hw0
      let U : Set V := S' ∪ (Gc.metricBall v (i + 1))ᶜ
      let V' := {x : V // x ∈ U}
      let C' : TopEdgeLabeling V' K := C.pullback (Function.Embedding.subtype (· ∈ U))
      have hU_lt : Fintype.card V' < n := by
        obtain ⟨w₀, hw₀⟩ := EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj.mp hc
        have hw₀S : w₀ ∈ S := mem_metricBall_iff.mpr (by
          rw [edist_eq_one_iff_adj.mpr hw₀]; exact_mod_cast hi1)
        have hex : ∃ z : V, z ∉ U := by
          by_cases hvS' : v ∈ S'
          · refine ⟨w₀, ?_⟩
            rintro (hw₀S' | hw₀C)
            · exact hS'_indep hvS' hw₀S' hw₀.ne hw₀
            · exact hw₀C (Gc.metricBall_mono (Nat.le_succ i) hw₀S)
          · refine ⟨v, ?_⟩
            rintro (hvS'' | hvC)
            · exact hvS' hvS''
            · exact hvC (Gc.self_mem_metricBall v (i + 1))
        obtain ⟨z, hz⟩ := hex
        rw [← hcard]
        exact Fintype.card_subtype_lt hz
      have hIH := ih (Fintype.card V') hU_lt C' rfl
        (colorable_induce_metricBall_pullback (Function.Embedding.subtype (· ∈ U)) hcol)
      let α : ℝ := (d : ℝ) ^ (1 / (ℓ : ℝ))
      let B : ℝ := (χ : ℝ) * α
      have hα_nonneg : 0 ≤ α := Real.rpow_nonneg (Nat.cast_nonneg d) _
      have hdisj : Disjoint S' (Gc.metricBall v (i + 1))ᶜ := by
        rw [Set.disjoint_compl_right_iff_subset]
        exact hS'_sub.trans (Gc.metricBall_mono (Nat.le_succ i))
      have hw_S' : ∀ x : V', x.1 ∈ S' → B * w x.1 ≤ factorialLocalWeight C' ℓ χ x := by
        intro x hxS'
        have hxS : x.1 ∈ S := hS'_sub hxS'
        have hno : ∀ z ∈ U, ¬ Gc.Adj x.1 z := by
          rintro z (hzS' | hzC) hxz
          · exact hS'_indep hxS' hzS' hxz.ne hxz
          · exact hzC (Gc.adj_mem_metricBall_succ hxS hxz)
        have hdrop : C'.colorDegree x + 1 ≤ C.colorDegree x.1 :=
          colorDegree_pullback_subtype_add_one_le x
            (mem_incidentColorSet_of_mem_metricBall hc hxS) hno
        exact mul_factorialLocalWeight_le_of_colorDegree_drop hχ (hd_min x.1) hdrop
      have hw_other : ∀ x : V', x.1 ∈ (Gc.metricBall v (i + 1))ᶜ →
          w x.1 ≤ factorialLocalWeight C' ℓ χ x := fun x _ ↦
        factorialLocalWeight_anti hχ (C.colorDegree_pullback_hom_le
          ⟨Function.Embedding.subtype (· ∈ U), fun h ↦ Subtype.coe_ne_coe.mpr h⟩
          (C.finite_incidentColorSet_of_finite x.1))
      let A₁ : Set V' := {x : V' | x.1 ∈ S'}
      let A₂ : Set V' := {x : V' | x.1 ∈ (Gc.metricBall v (i + 1))ᶜ}
      have hdisj' : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦
        Set.disjoint_left.mp hdisj h1 h2
      have huniv' : A₁ ∪ A₂ = Set.univ := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
      have hV'_split : ∑ x : V', factorialLocalWeight C' ℓ χ x =
          setSum A₁ (factorialLocalWeight C' ℓ χ) +
            setSum A₂ (factorialLocalWeight C' ℓ χ) := by
        rw [← setSum_union hdisj', huniv', setSum_univ]
      have hsum_S' : B * setSum S' w ≤ setSum A₁ (factorialLocalWeight C' ℓ χ) := by
        rw [← setSum_subtype (U := U) Set.subset_union_left w, setSum_mul_left]
        exact setSum_le_setSum fun x hx ↦ hw_S' x hx
      have hsum_C : setSum (Gc.metricBall v (i + 1))ᶜ w ≤
          setSum A₂ (factorialLocalWeight C' ℓ χ) := by
        rw [← setSum_subtype (U := U) Set.subset_union_right w]
        exact setSum_le_setSum fun x hx ↦ hw_other x hx
      have hsplit_all : ∑ x : V, w x =
          setSum S w + setSum (Gc.metricSphere v (i + 1)) w +
            setSum (Gc.metricBall v (i + 1))ᶜ w := by
        rw [← setSum_metricBall_succ Gc v i w, setSum_add_compl]
      calc ∑ x : V, w x
          = setSum S w + setSum (Gc.metricSphere v (i + 1)) w +
              setSum (Gc.metricBall v (i + 1))ᶜ w := hsplit_all
        _ ≤ setSum S w + (α - 1) * setSum S w + setSum (Gc.metricBall v (i + 1))ᶜ w := by gcongr
        _ = α * setSum S w + setSum (Gc.metricBall v (i + 1))ᶜ w := by ring
        _ ≤ α * ((χ : ℝ) * setSum S' w) + setSum (Gc.metricBall v (i + 1))ᶜ w := by gcongr
        _ = B * setSum S' w + setSum (Gc.metricBall v (i + 1))ᶜ w := by simp only [B]; ring
        _ ≤ setSum A₁ (factorialLocalWeight C' ℓ χ) +
              setSum A₂ (factorialLocalWeight C' ℓ χ) := add_le_add hsum_S' hsum_C
        _ = ∑ x : V', factorialLocalWeight C' ℓ χ x := hV'_split.symm
        _ ≤ 1 := hIH

/-- **Factorial Complete-Graph Weight Sum Bound**: for `1 ≤ ℓ`, `1 ≤ χ`, and any edge labeling `C`
of the complete graph on a finite vertex type `V` such that every monochromatic closed `ℓ`-ball
induces a `χ`-colorable subgraph, the sum of factorial local vertex weights over `V` is at most
`1`. -/
theorem sum_factorialLocalWeight_le_one {V K : Type*} [Fintype V] {ℓ χ : ℕ}
    (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ) (C : TopEdgeLabeling V K)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).Colorable χ) :
    ∑ v : V, factorialLocalWeight C ℓ χ v ≤ 1 :=
  sum_factorialLocalWeight_le_one_aux ℓ χ hℓ hχ (Fintype.card V) C rfl hcol

end TotalWeightBound

section MainSizeBounds

/-- **Sharpened Complete-Graph Size Bound for `q`-Local Edge Colorings (`Colorable` form)**: if
`1 ≤ ℓ`, `1 ≤ χ`, and `C : TopEdgeLabeling V K` is a `q`-local edge coloring on a finite vertex
type `V` whose monochromatic closed `ℓ`-balls induce `χ`-colorable subgraphs, then
`(Fintype.card V : ℝ) ≤ (χ : ℝ) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ))`. -/
theorem card_le_of_isLocalEdgeColoring_factorial_of_colorable {V K : Type*} [Fintype V]
    {q ℓ χ : ℕ} (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ) (C : TopEdgeLabeling V K)
    (hC : C.IsLocalEdgeColoring q)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).Colorable χ) :
    (Fintype.card V : ℝ) ≤ (χ : ℝ) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) := by
  let D : ℝ := (χ : ℝ) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ))
  have hχ1 : (1 : ℝ) ≤ χ := by exact_mod_cast hχ
  have hχ_pos : (0 : ℝ) < χ := Nat.cast_pos.mpr hχ
  have hD_pos : 0 < D := mul_pos (pow_pos hχ_pos q)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos q)) _)
  have hpt : ∀ v : V, D⁻¹ ≤ factorialLocalWeight C ℓ χ v := by
    intro v
    rw [factorialLocalWeight_apply]
    have hdeg : C.colorDegree v ≤ q := hC.colorDegree_le v
    have hpow : (χ : ℝ) ^ (C.colorDegree v) ≤ (χ : ℝ) ^ q := pow_right_mono₀ hχ1 hdeg
    have hfac : ((C.colorDegree v).factorial : ℝ) ^ (1 / (ℓ : ℝ)) ≤
        (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le hdeg)
        (one_div_nonneg.mpr (Nat.cast_nonneg ℓ))
    have hpos_v : 0 < (χ : ℝ) ^ (C.colorDegree v) *
        ((C.colorDegree v).factorial : ℝ) ^ (1 / (ℓ : ℝ)) :=
      mul_pos (pow_pos hχ_pos _)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
    exact inv_anti₀ hpos_v (mul_le_mul hpow hfac
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg χ) _))
  have hsum : (Fintype.card V : ℝ) * D⁻¹ ≤ 1 := by
    calc (Fintype.card V : ℝ) * D⁻¹ = ∑ _v : V, D⁻¹ := by simp
      _ ≤ ∑ v : V, factorialLocalWeight C ℓ χ v := Finset.sum_le_sum fun v _ ↦ hpt v
      _ ≤ 1 := sum_factorialLocalWeight_le_one hℓ hχ C hcol
  calc (Fintype.card V : ℝ)
      = (Fintype.card V : ℝ) * D⁻¹ * D := by
          rw [mul_assoc, inv_mul_cancel₀ hD_pos.ne', mul_one]
    _ ≤ 1 * D := mul_le_mul_of_nonneg_right hsum hD_pos.le
    _ = D := one_mul D

/-- **Sharpened Complete-Graph Size Bound for `q`-Local Edge Colorings**: if `1 ≤ ℓ`, `2 ≤ χ`, and
`C : TopEdgeLabeling V K` is a `q`-local edge coloring of the complete graph on a finite vertex
type `V` such that for every vertex `v` and color `c` the monochromatic subgraph induced by the
closed `ℓ`-ball `(C.labelGraph c).metricBall v ℓ` has chromatic number at most `χ`, then
`(Fintype.card V : ℝ) ≤ (χ : ℝ) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ))`. -/
theorem card_le_of_isLocalEdgeColoring_factorial {V K : Type*} [Fintype V] {q ℓ χ : ℕ}
    (hℓ : 1 ≤ ℓ) (hχ : 2 ≤ χ) (C : TopEdgeLabeling V K) (hC : C.IsLocalEdgeColoring q)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).chromaticNumber ≤ χ) :
    (Fintype.card V : ℝ) ≤ (χ : ℝ) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) :=
  card_le_of_isLocalEdgeColoring_factorial_of_colorable hℓ (by omega) C hC
    fun v c ↦ chromaticNumber_le_iff_colorable.mp (hcol v c)

/-- `Nat.card` and `Colorable` form of `card_le_of_isLocalEdgeColoring_factorial_of_colorable` for
`[Finite V]`. -/
theorem natCard_le_of_isLocalEdgeColoring_factorial_of_colorable {V K : Type*} [Finite V]
    {q ℓ χ : ℕ} (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ) (C : TopEdgeLabeling V K)
    (hC : C.IsLocalEdgeColoring q)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).Colorable χ) :
    (Nat.card V : ℝ) ≤ (χ : ℝ) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) := by
  classical
  have := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using
    card_le_of_isLocalEdgeColoring_factorial_of_colorable hℓ hχ C hC hcol

/-- `Nat.card` form of `card_le_of_isLocalEdgeColoring_factorial` for `[Finite V]`. -/
theorem natCard_le_of_isLocalEdgeColoring_factorial {V K : Type*} [Finite V] {q ℓ χ : ℕ}
    (hℓ : 1 ≤ ℓ) (hχ : 2 ≤ χ) (C : TopEdgeLabeling V K) (hC : C.IsLocalEdgeColoring q)
    (hcol : ∀ (v : V) (c : K),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v ℓ)).chromaticNumber ≤ χ) :
    (Nat.card V : ℝ) ≤ (χ : ℝ) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) := by
  classical
  have := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using
    card_le_of_isLocalEdgeColoring_factorial hℓ hχ C hC hcol

/-- Strict improvement of the factorial factor `(q!)^{1/ℓ}` over `q^{q/ℓ}` whenever `2 ≤ q` and
`1 ≤ ℓ`. -/
theorem factorial_rpow_lt_pow_div {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) :
    (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) < (q : ℝ) ^ ((q : ℝ) / (ℓ : ℝ)) := by
  have hnat : q.factorial < q ^ q := by
    have hpred_pow : (q - 1) ^ (q - 1) < q ^ (q - 1) :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    calc q.factorial = q * (q - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      _ ≤ q * (q - 1) ^ (q - 1) := Nat.mul_le_mul_left q (Nat.factorial_le_pow (q - 1))
      _ < q * q ^ (q - 1) := Nat.mul_lt_mul_of_pos_left hpred_pow (by omega)
      _ = q ^ (q - 1 + 1) := (pow_succ' q (q - 1)).symm
      _ = q ^ q := by rw [Nat.sub_add_cancel (by omega)]
  have hcast : (q.factorial : ℝ) < (q : ℝ) ^ q := by exact_mod_cast hnat
  have hexp_pos : 0 < 1 / (ℓ : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hℓ)
  calc (q.factorial : ℝ) ^ (1 / (ℓ : ℝ))
      < ((q : ℝ) ^ q) ^ (1 / (ℓ : ℝ)) :=
        Real.rpow_lt_rpow (Nat.cast_nonneg _) hcast hexp_pos
    _ = ((q : ℝ) ^ (q : ℝ)) ^ (1 / (ℓ : ℝ)) := by rw [Real.rpow_natCast]
    _ = (q : ℝ) ^ ((q : ℝ) * (1 / (ℓ : ℝ))) := by rw [← Real.rpow_mul (Nat.cast_nonneg q)]
    _ = (q : ℝ) ^ ((q : ℝ) / (ℓ : ℝ)) := by rw [mul_one_div]

/-- Strict improvement of the full bound `(χ : ℝ) ^ q * (q!)^{1/ℓ}` over `(χ : ℝ) ^ q * q^{q/ℓ}`
whenever `2 ≤ q`, `1 ≤ ℓ`, and `1 ≤ χ`. -/
theorem pow_mul_factorial_rpow_lt_pow_mul_pow_div {q ℓ χ : ℕ}
    (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hχ : 1 ≤ χ) :
    (χ : ℝ) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) <
      (χ : ℝ) ^ q * (q : ℝ) ^ ((q : ℝ) / (ℓ : ℝ)) :=
  mul_lt_mul_of_pos_left (factorial_rpow_lt_pow_div hq hℓ) (pow_pos (Nat.cast_pos.mpr hχ) q)

/-- If an edge labeling `C : TopEdgeLabeling V (Fin q)` of the complete graph on `V` (`1 ≤ ℓ`)
contains no monochromatic odd cycle `cycleGraph (2 * ℓ + 1)`, then
`(Fintype.card V : ℝ) ≤ (4 * (ℓ : ℝ) - 2) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ))`. -/
theorem card_le_of_cycleGraph_free_edgeLabeling {V : Type*} [Fintype V] {ℓ q : ℕ} (hℓ : 1 ≤ ℓ)
    (C : TopEdgeLabeling V (Fin q))
    (hfree : ∀ c : Fin q, ¬ (cycleGraph (2 * ℓ + 1) ⊑ C.labelGraph c)) :
    (Fintype.card V : ℝ) ≤ (4 * (ℓ : ℝ) - 2) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) := by
  have hcast : ((4 * ℓ - 2 : ℕ) : ℝ) = 4 * (ℓ : ℝ) - 2 := by
    have hle : 2 ≤ 4 * ℓ := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [← hcast]
  exact card_le_of_isLocalEdgeColoring_factorial_of_colorable hℓ (by omega) C
    (EdgeLabeling.isLocalEdgeColoring_fin C) fun v c ↦
      colorable_induce_metricBall_of_free_cycleGraph hℓ (hfree c) v

/-- Sharpened multicolor odd-cycle Ramsey bound: for `1 ≤ ℓ` and any number of colors `q : ℕ`,
the `q`-color Ramsey number of the odd cycle `cycleGraph (2 * ℓ + 1)` satisfies
`(edgeRamseyNumber (fun _ : Fin q ↦ cycleGraph (2 * ℓ + 1)) : ℝ) ≤
  (4 * (ℓ : ℝ) - 2) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) + 1`. -/
theorem edgeRamseyNumber_oddCycle_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (q : ℕ) :
    (edgeRamseyNumber (fun _ : Fin q ↦ cycleGraph (2 * ℓ + 1)) : ℝ) ≤
      (4 * (ℓ : ℝ) - 2) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) + 1 := by
  let B : ℝ := (4 * (ℓ : ℝ) - 2) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ))
  have hbase_pos : 0 < 4 * (ℓ : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (pow_nonneg hbase_pos.le q) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let N : ℕ := ⌊B⌋₊ + 1
  have hB_lt_N : B < (N : ℝ) := by
    dsimp only [N]
    push_cast
    exact Nat.lt_floor_add_one B
  have hN_le : (N : ℝ) ≤ B + 1 := by
    dsimp only [N]
    push_cast
    linarith [Nat.floor_le hB_nonneg]
  have hramsey : edgeRamseyNumber (fun _ : Fin q ↦ cycleGraph (2 * ℓ + 1)) ≤ N := by
    rw [edgeRamseyNumber_le_iff, isEdgeRamsey_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨C, hC⟩ := hnot
    have hcard :=
      card_le_of_cycleGraph_free_edgeLabeling hℓ C fun c ↦ not_nonempty_iff.mpr (hC c)
    rw [Fintype.card_fin] at hcard
    exact not_lt_of_ge hcard hB_lt_N
  exact (Nat.cast_le.mpr hramsey).trans hN_le

/-- Strict improvement of the multicolor odd-cycle Ramsey bound over the unsharpened
`(4ℓ - 2)^q q^{q/ℓ} + 1` bound whenever `1 ≤ ℓ` and `2 ≤ q`. -/
theorem edgeRamseyNumber_oddCycle_lt_pow_bound {ℓ q : ℕ} (hℓ : 1 ≤ ℓ) (hq : 2 ≤ q) :
    (edgeRamseyNumber (fun _ : Fin q ↦ cycleGraph (2 * ℓ + 1)) : ℝ) <
      (4 * (ℓ : ℝ) - 2) ^ q * (q : ℝ) ^ ((q : ℝ) / (ℓ : ℝ)) + 1 := by
  have hcast : ((4 * ℓ - 2 : ℕ) : ℝ) = 4 * (ℓ : ℝ) - 2 := by
    have hle : 2 ≤ 4 * ℓ := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hlt : (4 * (ℓ : ℝ) - 2) ^ q * (q.factorial : ℝ) ^ (1 / (ℓ : ℝ)) <
      (4 * (ℓ : ℝ) - 2) ^ q * (q : ℝ) ^ ((q : ℝ) / (ℓ : ℝ)) := by
    rw [← hcast]
    exact pow_mul_factorial_rpow_lt_pow_mul_pow_div hq hℓ (by omega)
  linarith [edgeRamseyNumber_oddCycle_le hℓ q]

end MainSizeBounds

section Witnesses

/-- Sharpness witness for `card_le_of_isLocalEdgeColoring_factorial`: on `Fin 2` with the unique
`1`-color labeling and `(q, ℓ, χ) = (1, 1, 2)`, all hypotheses hold and the upper bound attains
equality `2 = 2^1 * (1!)^{1/1}`. -/
theorem exists_sharp_factorial_localEdgeColoring_fin_two :
    ∃ C : TopEdgeLabeling (Fin 2) (Fin 1),
      C.IsLocalEdgeColoring 1 ∧
      (∀ (v : Fin 2) (c : Fin 1),
        ((C.labelGraph c).induce ((C.labelGraph c).metricBall v 1)).chromaticNumber ≤
          (2 : ℕ)) ∧
      (Fintype.card (Fin 2) : ℝ) =
        (2 : ℝ) ^ (1 : ℕ) * ((1 : ℕ).factorial : ℝ) ^ (1 / (1 : ℝ)) := by
  classical
  let C : TopEdgeLabeling (Fin 2) (Fin 1) := fun _ ↦ 0
  refine ⟨C, EdgeLabeling.isLocalEdgeColoring_fin C, fun v c ↦ ?_, by norm_num [Nat.factorial]⟩
  rw [chromaticNumber_le_iff_colorable]
  let G₀ := (C.labelGraph c).induce ((C.labelGraph c).metricBall v 1)
  have hle : Fintype.card {x : Fin 2 // x ∈ (C.labelGraph c).metricBall v 1} ≤ 2 := by
    simpa using Fintype.card_subtype_le (fun x : Fin 2 ↦ x ∈ (C.labelGraph c).metricBall v 1)
  exact (colorable_of_fintype G₀).mono hle

/-- Non-degenerate `2`-local witness for `card_le_of_isLocalEdgeColoring_factorial`: the rainbow
edge labeling of $K_3$ on `Fin 3` is `2`-local and not `1`-local, every monochromatic closed
`1`-ball has chromatic number at most `2`, and the factorial bound `2^2 * (2!)^{1/1} = 8` strictly
improves `2^2 * 2^{2/1} = 16`. -/
theorem exists_rainbow_factorial_localEdgeColoring_fin_three :
    ∃ C : TopEdgeLabeling (Fin 3) (Fin 3),
      C.IsLocalEdgeColoring 2 ∧
      ¬ C.IsLocalEdgeColoring 1 ∧
      (∀ (v : Fin 3) (c : Fin 3),
        ((C.labelGraph c).induce ((C.labelGraph c).metricBall v 1)).chromaticNumber ≤
          (2 : ℕ)) ∧
      (Fintype.card (Fin 3) : ℝ) ≤
        (2 : ℝ) ^ (2 : ℕ) * ((2 : ℕ).factorial : ℝ) ^ (1 / (1 : ℝ)) ∧
      (2 : ℝ) ^ (2 : ℕ) * ((2 : ℕ).factorial : ℝ) ^ (1 / (1 : ℝ)) <
        (2 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ ((2 : ℝ) / (1 : ℝ)) := by
  let C : TopEdgeLabeling (Fin 3) (Fin 3) :=
    EdgeLabeling.mk (fun x y _ ↦ -(x + y)) (fun x y _ ↦ by rw [add_comm])
  have h2 : C.IsLocalEdgeColoring 2 :=
    fun v ↦ ⟨Set.toFinite _, (C.colorDegree_le_degree v).trans (by simp)⟩
  have hnot1 : ¬ C.IsLocalEdgeColoring 1 := by
    intro h1
    have h01 : C.get 0 1 (by decide) ∈ C.incidentColorSet 0 :=
      C.mem_incidentColorSet_of_adj (by decide)
    have h02 : C.get 0 2 (by decide) ∈ C.incidentColorSet 0 :=
      C.mem_incidentColorSet_of_adj (by decide)
    have hne : C.get 0 1 (by decide) ≠ C.get 0 2 (by decide) := by
      simp [C, EdgeLabeling.get_mk]
    let S : Finset (Fin 3) := {C.get 0 1 (by decide), C.get 0 2 (by decide)}
    have hsub : (S : Set (Fin 3)) ⊆ C.incidentColorSet 0 := by
      intro c hc
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl <;> assumption
    have hle := Set.ncard_le_ncard hsub (h1 0).1
    rw [Set.ncard_coe_finset, Finset.card_pair hne] at hle
    exact absurd (hle.trans (h1 0).2) (by decide)
  have hcol : ∀ (v : Fin 3) (c : Fin 3),
      ((C.labelGraph c).induce ((C.labelGraph c).metricBall v 1)).chromaticNumber ≤ (2 : ℕ) := by
    intro v c
    rw [chromaticNumber_le_iff_colorable]
    have hcol_full : (C.labelGraph c).Colorable 2 := by
      refine ⟨Coloring.mk (fun u : Fin 3 ↦ if u = c + 1 then (0 : Fin 2) else 1) ?_⟩
      intro x y hadj
      rw [TopEdgeLabeling.labelGraph_adj] at hadj
      obtain ⟨hne, hget⟩ := hadj
      simp only [C, EdgeLabeling.get_mk] at hget
      fin_cases c <;> fin_cases x <;> fin_cases y <;> revert hne hget <;> decide
    exact hcol_full.of_hom (Embedding.induce _).toHom
  refine ⟨C, h2, hnot1, hcol, ?_, ?_⟩
  · simpa using
      card_le_of_isLocalEdgeColoring_factorial (q := 2) (ℓ := 1) (χ := 2)
        (by decide) (by decide) C h2 hcol
  · simpa using
      pow_mul_factorial_rpow_lt_pow_mul_pow_div (q := 2) (ℓ := 1) (χ := 2)
        (by decide) (by decide) (by decide)

end Witnesses

end Papers.arxiv_2605_15147
