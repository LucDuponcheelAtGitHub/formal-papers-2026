module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.WassersteinDRO.Basic
public import PaperLib.Optimization.WassersteinDRO.DualNorm
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Problem Setup, Crammer–Singer Loss, and Wasserstein Ambiguity Sets

Formalizes Section 2 of `arXiv:2610.13631v1` (*"Private and
Distributionally Robust Federated Multiclass Classification"*):

1. **Frobenius inner product, outer products, and isometric Euclidean identification**:
   reuses `Matrix.frobeniusInnerProductSpace` (`TauCeti.Analysis.Matrix.Frobenius`) and
   `Matrix.vecMulVec` (`Mathlib.Data.Matrix.Mul`), proves `‖Matrix.vecMulVec u.ofLp v‖_F =
   ‖u‖_2 ‖v‖_2` (`norm_vecMulVec`), the adjoint identity `inner_vecMulVec`, and the linear
   isometric equivalence `matrixFrobeniusEquiv` between `EuclideanSpace ℝ (Fin K × Fin P)` and
   `Matrix (Fin K) (Fin P) ℝ` equipped with `Matrix.Norms.Frobenius`.
2. **One-hot label encoding and Crammer–Singer multiclass loss**: `oneHotLabel`, `oneHotLabelSet`,
   exact characterization `mem_oneHotLabelSet_iff`, pairwise distance `√2` between distinct
   one-hot vectors, and `crammerSingerLoss` with nonnegativity and continuity.
3. **Separable feature–label transportation metric and 1-Wasserstein ambiguity ball**:
   `separableTransportCost`, `MeasureTheory.uniformProbMeasure`
   (`PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling`), `wassersteinAmbiguitySet` built
   on `Optimization.transportAmbiguityBall`, `localRobustLoss`, and the dual-norm penalty
   `dualNormPenalty`.

## Main declarations

- `Papers.arxiv_2610_13631.matrixFrobeniusEquiv`,
  `Papers.arxiv_2610_13631.norm_vecMulVec`,
  `Papers.arxiv_2610_13631.inner_vecMulVec`.
- `Papers.arxiv_2610_13631.oneHotLabel`, `Papers.arxiv_2610_13631.oneHotLabelSet`,
  `Papers.arxiv_2610_13631.mem_oneHotLabelSet_iff`,
  `Papers.arxiv_2610_13631.norm_oneHotLabel_sub_oneHotLabel`.
- `Papers.arxiv_2610_13631.crammerSingerLoss`,
  `Papers.arxiv_2610_13631.crammerSingerLoss_oneHotLabel`,
  `Papers.arxiv_2610_13631.crammerSingerLoss_nonneg`,
  `Papers.arxiv_2610_13631.continuous_crammerSingerLoss`.
- `Papers.arxiv_2610_13631.separableTransportCost`,
  `Papers.arxiv_2610_13631.separableTransportCostENNReal`,
  `Papers.arxiv_2610_13631.wassersteinAmbiguitySet`,
  `Papers.arxiv_2610_13631.localRobustLoss`, `Papers.arxiv_2610_13631.dualNormPenalty`.

## Source correspondence

- `main.tex`, Section 2 (`arXiv:2610.13631v1`, lines 118–193).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2610_13631

/-! ### 1. Matrix Frobenius inner product, outer products, and Euclidean identification -/

section Frobenius

/-- Linear isometric equivalence identifying `EuclideanSpace ℝ (Fin K × Fin P)` with
`Matrix (Fin K) (Fin P) ℝ` equipped with the Frobenius norm. -/
@[expose]
noncomputable def matrixFrobeniusEquiv (K P : ℕ) :
    EuclideanSpace ℝ (Fin K × Fin P) ≃ₗᵢ[ℝ] Matrix (Fin K) (Fin P) ℝ where
  toFun v := Matrix.of fun i j ↦ v (i, j)
  invFun M := WithLp.toLp 2 fun p : Fin K × Fin P ↦ M p.1 p.2
  left_inv v := by
    ext ⟨i, j⟩
    rfl
  right_inv M := by
    ext i j
    rfl
  map_add' u v := by
    ext i j
    rfl
  map_smul' c u := by
    ext i j
    rfl
  norm_map' v := by
    rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    congr 1
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp [Real.norm_eq_abs, sq_abs]

@[simp]
theorem matrixFrobeniusEquiv_apply {K P : ℕ} (v : EuclideanSpace ℝ (Fin K × Fin P))
    (i : Fin K) (j : Fin P) :
    matrixFrobeniusEquiv K P v i j = v (i, j) :=
  rfl

@[simp]
theorem matrixFrobeniusEquiv_symm_apply {K P : ℕ} (M : Matrix (Fin K) (Fin P) ℝ)
    (p : Fin K × Fin P) :
    (matrixFrobeniusEquiv K P).symm M p = M p.1 p.2 :=
  rfl

/-- Frobenius norm of a rank-one outer product `Matrix.vecMulVec u.ofLp v.ofLp`:
`‖u vᵀ‖_F = ‖u‖_2 ‖v‖_2`. -/
theorem norm_vecMulVec {K P : ℕ} (u : EuclideanSpace ℝ (Fin K))
    (v : EuclideanSpace ℝ (Fin P)) :
    ‖Matrix.vecMulVec u.ofLp v.ofLp‖ = ‖u‖ * ‖v‖ := by
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 1
  simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  norm_num

/-- Adjoint identity `⟪Matrix.vecMulVec u.ofLp v, M⟫ = uᵀ M v`. -/
theorem inner_vecMulVec {K P : ℕ} (u : EuclideanSpace ℝ (Fin K)) (v : Fin P → ℝ)
    (M : Matrix (Fin K) (Fin P) ℝ) :
    ⟪Matrix.vecMulVec u.ofLp v, M⟫ = ∑ k : Fin K, u k * (M *ᵥ v) k := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Frobenius

/-! ### 2. One-hot label vectors and the Crammer–Singer multiclass loss -/

section LabelsAndLoss

/-- Standard one-hot label vector `v_{(k)} ∈ ℝ^K` for class `k : Fin K`. -/
@[expose]
def oneHotLabel {K : ℕ} (k : Fin K) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (Pi.single k (1 : ℝ))

@[simp]
theorem oneHotLabel_apply {K : ℕ} (k i : Fin K) :
    oneHotLabel k i = if i = k then (1 : ℝ) else 0 := by
  simp [oneHotLabel]

theorem oneHotLabel_injective {K : ℕ} : Function.Injective (@oneHotLabel K) := by
  intro i j hij
  have h : oneHotLabel i i = oneHotLabel j i :=
    congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin K) ↦ (z : Fin K → ℝ)) hij) i
  by_contra hne
  simp [hne] at h

/-- Set of one-hot encoded class label vectors
`𝒴 = { y ∈ ℝ^K : ∑ k, y_k = 1 ∧ ∀ k, y_k ∈ {0, 1} }` from Section 2.1. -/
@[expose]
def oneHotLabelSet (K : ℕ) : Set (EuclideanSpace ℝ (Fin K)) :=
  {y | (∑ k : Fin K, y k = 1) ∧ ∀ k : Fin K, y k = 0 ∨ y k = 1}

theorem oneHotLabelSet_def (K : ℕ) :
    oneHotLabelSet K = {y | (∑ k : Fin K, y k = 1) ∧ ∀ k : Fin K, y k = 0 ∨ y k = 1} :=
  rfl

/-- Every one-hot vector `oneHotLabel k` belongs to `oneHotLabelSet K`. -/
theorem oneHotLabel_mem_oneHotLabelSet {K : ℕ} (k : Fin K) :
    oneHotLabel k ∈ oneHotLabelSet K := by
  refine ⟨?_, fun i ↦ ?_⟩
  · simp
  · rw [oneHotLabel_apply]
    split_ifs <;> simp

/-- Characterization of `oneHotLabelSet K` as the image of `oneHotLabel : Fin K → ℝ^K`. -/
theorem mem_oneHotLabelSet_iff {K : ℕ} {y : EuclideanSpace ℝ (Fin K)} :
    y ∈ oneHotLabelSet K ↔ ∃ k : Fin K, y = oneHotLabel k := by
  refine ⟨fun ⟨hsum, hbin⟩ ↦ ?_, ?_⟩
  · have hex : ∃ k : Fin K, y k ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ k : Fin K, y k = 0 := Finset.sum_eq_zero fun k _ ↦ hnone k
      linarith
    obtain ⟨k, hk⟩ := hex
    have hk1 : y k = 1 := (hbin k).resolve_left hk
    have hother : ∀ i : Fin K, i ≠ k → y i = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨i, hik, hi0⟩ := hne
      have hi1 : y i = 1 := (hbin i).resolve_left hi0
      have hnonneg : ∀ j ∈ (Finset.univ.erase k).erase i, 0 ≤ y j := fun j _ ↦ by
        rcases hbin j with h0 | h1 <;> linarith
      have hsplit : ∑ j : Fin K, y j =
          y k + y i + ∑ j ∈ (Finset.univ.erase k).erase i, y j := by
        rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ k),
          ← Finset.add_sum_erase (Finset.univ.erase k) y
            (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)]
        ring
      have hge2 : 2 ≤ ∑ j : Fin K, y j := by
        rw [hsplit, hk1, hi1]
        have := Finset.sum_nonneg hnonneg
        linarith
      linarith
    refine ⟨k, ?_⟩
    ext i
    rw [oneHotLabel_apply]
    split_ifs with hik
    · subst hik; exact hk1
    · exact hother i hik
  · rintro ⟨k, rfl⟩
    exact oneHotLabel_mem_oneHotLabelSet k

/-- Exact Euclidean distance between two distinct one-hot label vectors:
`‖v_{(i)} - v_{(j)}‖_2 = √2` for `i ≠ j`. -/
theorem norm_oneHotLabel_sub_oneHotLabel {K : ℕ} {i j : Fin K} (hij : i ≠ j) :
    ‖oneHotLabel i - oneHotLabel j‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  have hsplit : ∑ k : Fin K, ‖(oneHotLabel i - oneHotLabel j) k‖ ^ 2 =
      ‖(oneHotLabel i - oneHotLabel j) i‖ ^ 2 + ‖(oneHotLabel i - oneHotLabel j) j‖ ^ 2 +
      ∑ k ∈ (Finset.univ.erase i).erase j, ‖(oneHotLabel i - oneHotLabel j) k‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  rw [hsplit]
  have hi : ‖(oneHotLabel i - oneHotLabel j) i‖ ^ 2 = 1 := by
    simp [PiLp.sub_apply, hij]
  have hj : ‖(oneHotLabel i - oneHotLabel j) j‖ ^ 2 = 1 := by
    simp [PiLp.sub_apply, hij.symm]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i).erase j, ‖(oneHotLabel i - oneHotLabel j) k‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [PiLp.sub_apply, hki, hkj]
  rw [hi, hj, hrest]
  norm_num

/-- Euclidean distance between any two valid one-hot label vectors is at most `√2`. -/
theorem norm_oneHotLabel_sub_le {K : ℕ} {y₁ y₂ : EuclideanSpace ℝ (Fin K)}
    (hy₁ : y₁ ∈ oneHotLabelSet K) (hy₂ : y₂ ∈ oneHotLabelSet K) :
    ‖y₁ - y₂‖ ≤ Real.sqrt 2 := by
  obtain ⟨i, rfl⟩ := mem_oneHotLabelSet_iff.mp hy₁
  obtain ⟨j, rfl⟩ := mem_oneHotLabelSet_iff.mp hy₂
  by_cases hij : i = j
  · subst hij
    simp [Real.sqrt_nonneg]
  · rw [norm_oneHotLabel_sub_oneHotLabel hij]

/-- Crammer–Singer multiclass classification loss (Section 2.1):
`ℓ_CS(M; x, y) := max_{k ∈ [K]} { v_{(k)}ᵀ (M x - y) + 1 } - yᵀ M x`. -/
@[expose]
def crammerSingerLoss {K P : ℕ} [NeZero K] (M : Matrix (Fin K) (Fin P) ℝ) (x : Fin P → ℝ)
    (y : EuclideanSpace ℝ (Fin K)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin K ↦ (∑ i : Fin K, oneHotLabel k i * ((M *ᵥ x) i - y i)) + 1) -
    ∑ i : Fin K, y i * (M *ᵥ x) i

private lemma sup'_add_const_real {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (c : ℝ) :
    s.sup' hs (fun i ↦ f i + c) = s.sup' hs f + c := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hs _ fun i hi ↦ add_le_add (Finset.le_sup' f hi) le_rfl
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hmax]
    exact Finset.le_sup' (fun i ↦ f i + c) hi

/-- Closed-form expression for `crammerSingerLoss` at a one-hot label vector `oneHotLabel j`:
`ℓ_CS(M; x, v_{(j)}) = max_{k ∈ [K]} { (M x)_k - (M x)_j + 1_{k ≠ j} }`. -/
theorem crammerSingerLoss_oneHotLabel {K P : ℕ} [NeZero K] (M : Matrix (Fin K) (Fin P) ℝ)
    (x : Fin P → ℝ) (j : Fin K) :
    crammerSingerLoss M x (oneHotLabel j) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ (M *ᵥ x) k - (M *ᵥ x) j + if k = j then 0 else 1) := by
  unfold crammerSingerLoss
  have h1 : ∀ k : Fin K, (∑ i : Fin K, oneHotLabel k i * ((M *ᵥ x) i - oneHotLabel j i)) + 1 =
      (M *ᵥ x) k - (M *ᵥ x) j + (if k = j then 0 else 1) + (M *ᵥ x) j := by
    intro k
    have hsum : ∑ i : Fin K, oneHotLabel k i * ((M *ᵥ x) i - oneHotLabel j i) =
        (M *ᵥ x) k - oneHotLabel j k := by
      simp [oneHotLabel_apply]
    rw [hsum, oneHotLabel_apply]
    split_ifs <;> ring
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin K ↦ (∑ i : Fin K, oneHotLabel k i * ((M *ᵥ x) i - oneHotLabel j i)) + 1) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ (M *ᵥ x) k - (M *ᵥ x) j + if k = j then 0 else 1) + (M *ᵥ x) j := by
    simp_rw [h1]
    exact sup'_add_const_real Finset.univ Finset.univ_nonempty _ ((M *ᵥ x) j)
  have h2 : ∑ i : Fin K, oneHotLabel j i * (M *ᵥ x) i = (M *ᵥ x) j := by
    simp [oneHotLabel_apply]
  rw [hsup, h2]
  ring

/-- Nonnegativity of `crammerSingerLoss M x y` for every valid one-hot label `y ∈ oneHotLabelSet K`.
-/
theorem crammerSingerLoss_nonneg {K P : ℕ} [NeZero K] (M : Matrix (Fin K) (Fin P) ℝ)
    (x : Fin P → ℝ) {y : EuclideanSpace ℝ (Fin K)} (hy : y ∈ oneHotLabelSet K) :
    0 ≤ crammerSingerLoss M x y := by
  obtain ⟨j, rfl⟩ := mem_oneHotLabelSet_iff.mp hy
  rw [crammerSingerLoss_oneHotLabel]
  have hj : (0 : ℝ) = (M *ᵥ x) j - (M *ᵥ x) j + if j = j then 0 else 1 := by simp
  calc
    (0 : ℝ) = (M *ᵥ x) j - (M *ᵥ x) j + if j = j then 0 else 1 := hj
    _ ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ (M *ᵥ x) k - (M *ᵥ x) j + if k = j then 0 else 1) :=
      Finset.le_sup' (fun k : Fin K ↦ (M *ᵥ x) k - (M *ᵥ x) j + if k = j then 0 else 1)
        (Finset.mem_univ j)

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `(M, x, y) ↦ crammerSingerLoss M x y`. -/
theorem continuous_crammerSingerLoss {K P : ℕ} [NeZero K] :
    Continuous (fun p : Matrix (Fin K) (Fin P) ℝ × (Fin P → ℝ) × EuclideanSpace ℝ (Fin K) ↦
      crammerSingerLoss p.1 p.2.1 p.2.2) := by
  unfold crammerSingerLoss
  have hmul : ∀ i : Fin K, Continuous
      (fun p : Matrix (Fin K) (Fin P) ℝ × (Fin P → ℝ) × EuclideanSpace ℝ (Fin K) ↦
        (p.1 *ᵥ p.2.1) i) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_sum_finset Finset.univ _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
  refine Continuous.sub ?_ ?_
  · refine Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
      Continuous.add ?_ continuous_const
    exact continuous_sum_finset Finset.univ _ fun i _ ↦
      continuous_const.mul ((hmul i).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) i).comp
          (continuous_snd.comp continuous_snd)))
  · exact continuous_sum_finset Finset.univ _ fun i _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) i).comp
        (continuous_snd.comp continuous_snd)).mul (hmul i)

end LabelsAndLoss

/-! ### 3. Separable feature–label transport metric and 1-Wasserstein ambiguity ball -/

section WassersteinSetup

/-- Separable feature–label transportation metric `d((x, y), (x', y')) := ‖x - x'‖ + κ 1_{y ≠ y'}`
(Section 2.2, equation (3)). -/
@[expose]
noncomputable def separableTransportCost {E : Type*} [NormedAddCommGroup E] {K : ℕ} (κ : ℝ)
    (ξ ξ' : E × EuclideanSpace ℝ (Fin K)) : ℝ :=
  ‖ξ.1 - ξ'.1‖ + if ξ.2 = ξ'.2 then 0 else κ

theorem separableTransportCost_def {E : Type*} [NormedAddCommGroup E] {K : ℕ} (κ : ℝ)
    (ξ ξ' : E × EuclideanSpace ℝ (Fin K)) :
    separableTransportCost κ ξ ξ' = ‖ξ.1 - ξ'.1‖ + if ξ.2 = ξ'.2 then 0 else κ :=
  rfl

@[simp]
theorem separableTransportCost_self {E : Type*} [NormedAddCommGroup E] {K : ℕ} (κ : ℝ)
    (ξ : E × EuclideanSpace ℝ (Fin K)) :
    separableTransportCost κ ξ ξ = 0 := by
  simp [separableTransportCost]

theorem separableTransportCost_nonneg {E : Type*} [NormedAddCommGroup E] {K : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) (ξ ξ' : E × EuclideanSpace ℝ (Fin K)) :
    0 ≤ separableTransportCost κ ξ ξ' := by
  unfold separableTransportCost
  split_ifs
  · exact add_nonneg (norm_nonneg _) le_rfl
  · exact add_nonneg (norm_nonneg _) hκ

theorem separableTransportCost_symm {E : Type*} [NormedAddCommGroup E] {K : ℕ} (κ : ℝ)
    (ξ ξ' : E × EuclideanSpace ℝ (Fin K)) :
    separableTransportCost κ ξ ξ' = separableTransportCost κ ξ' ξ := by
  simp only [separableTransportCost, norm_sub_rev, eq_comm]

theorem separableTransportCost_triangle {E : Type*} [NormedAddCommGroup E] {K : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) (ξ₁ ξ₂ ξ₃ : E × EuclideanSpace ℝ (Fin K)) :
    separableTransportCost κ ξ₁ ξ₃ ≤
      separableTransportCost κ ξ₁ ξ₂ + separableTransportCost κ ξ₂ ξ₃ := by
  unfold separableTransportCost
  have h1 : ‖ξ₁.1 - ξ₃.1‖ ≤ ‖ξ₁.1 - ξ₂.1‖ + ‖ξ₂.1 - ξ₃.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h2 : (if ξ₁.2 = ξ₃.2 then (0 : ℝ) else κ) ≤
      (if ξ₁.2 = ξ₂.2 then 0 else κ) + (if ξ₂.2 = ξ₃.2 then 0 else κ) := by
    by_cases h12 : ξ₁.2 = ξ₂.2
    · by_cases h23 : ξ₂.2 = ξ₃.2
      · rw [h12, h23]
        simp
      · rw [h12]
        simp [h23]
    · by_cases h23 : ξ₂.2 = ξ₃.2
      · rw [← h23]
        simp [h12]
      · split_ifs <;> linarith
  linarith

/-- Extended nonnegative separable transportation cost `ENNReal.ofReal (d(ξ, ξ'))`. -/
@[expose]
noncomputable def separableTransportCostENNReal {E : Type*} [NormedAddCommGroup E] {K : ℕ}
    (κ : ℝ) (z : (E × EuclideanSpace ℝ (Fin K)) × (E × EuclideanSpace ℝ (Fin K))) : ℝ≥0∞ :=
  ENNReal.ofReal (separableTransportCost κ z.1 z.2)

theorem measurable_separableTransportCostENNReal {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {K : ℕ} (κ : ℝ) :
    Measurable (separableTransportCostENNReal (E := E) (K := K) κ) := by
  refine ENNReal.measurable_ofReal.comp (Measurable.add ?_ ?_)
  · exact ((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd)).norm.measurable
  · have hdiag : MeasurableSet
        {z : (E × EuclideanSpace ℝ (Fin K)) × (E × EuclideanSpace ℝ (Fin K)) | z.1.2 = z.2.2} :=
      measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
    exact Measurable.ite hdiag measurable_const measurable_const

/-- Type-1 Wasserstein ambiguity ball `𝒜_{r, d, 1}(Ξ)` around nominal distribution `P₀` with
support `Ξ = E × 𝒴` and separable transportation cost `d` (Section 2.2, equation (2)). -/
@[expose]
noncomputable def wassersteinAmbiguitySet {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {K : ℕ} (r κ : ℝ) (P₀ : Measure (E × EuclideanSpace ℝ (Fin K))) :
    Set (Measure (E × EuclideanSpace ℝ (Fin K))) :=
  Optimization.transportAmbiguityBall (separableTransportCostENNReal κ)
    (Set.univ ×ˢ oneHotLabelSet K) P₀ r

theorem mem_wassersteinAmbiguitySet_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {K : ℕ} (r κ : ℝ) (P₀ Q : Measure (E × EuclideanSpace ℝ (Fin K))) :
    Q ∈ wassersteinAmbiguitySet r κ P₀ ↔
      IsProbabilityMeasure Q ∧
      Q (Set.univ ×ˢ oneHotLabelSet K)ᶜ = 0 ∧
      TauCeti.transportCost (separableTransportCostENNReal κ) P₀ Q ≤ ENNReal.ofReal r :=
  Optimization.mem_transportAmbiguityBall_iff

/-- Dual-norm constraint penalty `φ(M_g) := max_{i, j ∈ [K]} ‖(v_{(i)} - v_{(j)})ᵀ M_g‖_*`
(Section 3 Proposition 1 and Section 4). -/
@[expose]
noncomputable def dualNormPenalty {K P : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (M_g : Matrix (Fin K) (Fin P) ℝ) : ℝ :=
  ((Finset.univ.sup fun p : Fin K × Fin K ↦
    ‖Optimization.coordDotFunctional e (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)‖₊ :
    ℝ≥0) : ℝ)

theorem dualNormPenalty_nonneg {K P : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (M_g : Matrix (Fin K) (Fin P) ℝ) :
    0 ≤ dualNormPenalty e M_g :=
  NNReal.coe_nonneg _

/-- Characterization of `dualNormPenalty e M_g ≤ λ` as `‖(v_{(i)} - v_{(j)})ᵀ M_g‖_* ≤ λ`
for all `i, j : Fin K` (together with `0 ≤ λ`). -/
theorem dualNormPenalty_le_iff {K P : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (M_g : Matrix (Fin K) (Fin P) ℝ) {lam : ℝ} :
    dualNormPenalty e M_g ≤ lam ↔
      ∀ i j : Fin K,
        ‖Optimization.coordDotFunctional e (Matrix.vecMul (oneHotLabel i - oneHotLabel j) M_g)‖ ≤
          lam := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hle := Finset.le_sup (f := fun p : Fin K × Fin K ↦
      ‖Optimization.coordDotFunctional e (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)‖₊)
      (Finset.mem_univ (i, j))
    exact (NNReal.coe_le_coe.mpr hle).trans h
  · have hlam0 : 0 ≤ lam := (norm_nonneg
      (Optimization.coordDotFunctional e
        (Matrix.vecMul (oneHotLabel (0 : Fin K) - oneHotLabel (0 : Fin K)) M_g))).trans (h 0 0)
    rw [dualNormPenalty, ← NNReal.coe_mk lam hlam0, NNReal.coe_le_coe]
    refine Finset.sup_le fun p _ ↦ ?_
    exact h p.1 p.2

/-- Sample-wise robust Crammer–Singer loss `L_n(M_g, λ_g) := max_{y ∈ 𝒴} (ℓ_CS(M_g; x_n, y) -
κ λ_g 1_{y ≠ y_n})` (Section 6, equation after Theorem 2). -/
@[expose]
noncomputable def localRobustLoss {K P : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ) (M_g : Matrix (Fin K) (Fin P) ℝ)
    (x_n : E) (y_n : EuclideanSpace ℝ (Fin K)) (lam_g : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin K ↦
      crammerSingerLoss M_g (e x_n) (oneHotLabel k) -
        if oneHotLabel k = y_n then 0 else κ * lam_g)

end WassersteinSetup

end Papers.arxiv_2610_13631
