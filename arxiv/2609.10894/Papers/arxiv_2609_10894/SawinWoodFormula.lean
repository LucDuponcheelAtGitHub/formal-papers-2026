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

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_10894.FiniteGroupFourierTV
public import Papers.arxiv_2609_10894.LocalRingCokernel

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.LocalRing.Module

/-!
# Infinite Corner Processes and Finite-Size Sawin–Wood Cokernel Formula

Infinite i.i.d. random matrices over finite commutative local rings, their top-left corner
cokernel processes, Nakayama kernel splitting, and the exact finite-size Sawin–Wood cokernel
counting formula.

## Main declarations

* Infinite random matrices and corner processes:
  `Papers.arxiv_2609_10894.InfMatrix`, `Papers.arxiv_2609_10894.infMatrixMeasure`,
  `Papers.arxiv_2609_10894.infCornerMatrix`, `Papers.arxiv_2609_10894.cokerCornerProcess`,
  `Papers.arxiv_2609_10894.measurable_cokerCornerProcess`,
  `Papers.arxiv_2609_10894.infMatrixMeasure_map_infCornerMatrix`,
  `Papers.arxiv_2609_10894.infMatrixMeasure_uniform_map_infCornerMatrix`,
  `Papers.arxiv_2609_10894.infMatrixMeasure_uniform_map_cokerCornerProcess`.
* Nakayama surjection counting, kernel splitting, and finite-$n$ Sawin–Wood formula:
  `Papers.arxiv_2609_10894.card_surjective_fin_fun_vectorSpace`,
  `Papers.arxiv_2609_10894.residueCard_pow_minGenCount_dvd_card`,
  `Papers.arxiv_2609_10894.card_surjective_fin_fun`,
  `Papers.arxiv_2609_10894.card_submodule_quot_equiv_mul_card_aut`,
  `Papers.arxiv_2609_10894.submodule_equiv_ker_prod_of_quotEquiv`,
  `Papers.arxiv_2609_10894.minGenCount_submodule_of_quotEquiv`,
  `Papers.arxiv_2609_10894.uniformMatMeasure`,
  `Papers.arxiv_2609_10894.uniformFinMeasure_matrixCoker_eq`,
  `Papers.arxiv_2609_10894.uniformMatMeasure_matrixCoker_eq`.

## Source correspondence

In Nikita Lvov, *A dynamic point of view on universality for random matrices over finite local
rings* (`arXiv:2609.10894v1`, `ErgodicUniversalityFinal.tex`), Section 1:

* Infinite matrix corners $\mathcal{M}_{n,m}$ and $\mathrm{coker}(\mathcal{M}_{n,n+u})$:
  `InfMatrix`, `infMatrixMeasure`, `infCornerMatrix`, `cokerCornerProcess`.
* Equation (1.3) (lines 149–158, and Sawin–Wood Lemmas 6.6–6.7): exact finite-$n$ formula
  `uniformFinMeasure_matrixCoker_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal NNReal Matrix TensorProduct Topology

namespace Papers.arxiv_2609_10894

/-! ### 1. Infinite i.i.d. random matrices and corner processes -/

section InfMatrix

/-- Scoped product measurable space on `Matrix m n α`. -/
scoped instance instMeasurableSpaceMatrix {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) := inferInstanceAs <| MeasurableSpace (m → n → α)

/-- Scoped measurable-singleton instance on `Matrix m n α` for countable index sets. -/
scoped instance instMeasurableSingletonClassMatrix {m n α : Type*} [Countable m] [Countable n]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Matrix m n α) :=
  inferInstanceAs <| MeasurableSingletonClass (m → n → α)

/-- Infinite `ℕ × ℕ` matrices over `R`, endowed with the product `σ`-algebra. -/
abbrev InfMatrix (R : Type*) : Type _ := ℕ × ℕ → R

/-- Infinite i.i.d. product probability measure on `InfMatrix R` with entry law `ξ`. -/
@[expose]
noncomputable def infMatrixMeasure {R : Type*} [MeasurableSpace R] (ξ : Measure R) :
    Measure (InfMatrix R) := Measure.infinitePi (fun _ ↦ ξ)

/-- Definitional unfolding of `infMatrixMeasure`. -/
theorem infMatrixMeasure_def {R : Type*} [MeasurableSpace R] (ξ : Measure R) :
    infMatrixMeasure ξ = Measure.infinitePi (fun _ ↦ ξ) := rfl

instance instIsProbabilityMeasureInfMatrixMeasure {R : Type*} [MeasurableSpace R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] : IsProbabilityMeasure (infMatrixMeasure ξ) := by
  rw [infMatrixMeasure_def]; infer_instance

/-- The top-left `n × m` corner of an infinite matrix `M : InfMatrix R`. -/
@[expose]
def infCornerMatrix {R : Type*} (n m : ℕ) (M : InfMatrix R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦ M (i.1, j.1)

/-- Entrywise evaluation of `infCornerMatrix`. -/
@[simp, grind =]
theorem infCornerMatrix_apply {R : Type*} (n m : ℕ) (M : InfMatrix R) (i : Fin n) (j : Fin m) :
    infCornerMatrix n m M i j = M (i.1, j.1) := rfl

/-- Extracting the top-left `n × m` corner of an infinite matrix is measurable. -/
@[fun_prop]
theorem measurable_infCornerMatrix {R : Type*} [MeasurableSpace R] (n m : ℕ) :
    Measurable (infCornerMatrix n m : InfMatrix R → Matrix (Fin n) (Fin m) R) := by
  change Measurable fun (M : ℕ × ℕ → R) (i : Fin n) (j : Fin m) ↦ M (i.1, j.1)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
  exact measurable_pi_apply (i.1, j.1)

/-- The cokernel corner process `n ↦ modClass R (matrixCoker (infCornerMatrix n (n + u) M))`. -/
@[expose]
noncomputable def cokerCornerProcess (R : Type*) [CommRing R] (u : ℕ) [Finite R]
    (M : InfMatrix R) (n : ℕ) : FinModIsoClass R :=
  modClass R (matrixCoker (infCornerMatrix n (n + u) M))

/-- Definitional unfolding of `cokerCornerProcess`. -/
theorem cokerCornerProcess_def (R : Type*) [CommRing R] (u : ℕ) [Finite R]
    (M : InfMatrix R) (n : ℕ) :
    cokerCornerProcess R u M n = modClass R (matrixCoker (infCornerMatrix n (n + u) M)) := rfl

/-- At each step `n`, `M ↦ cokerCornerProcess R u M n` is measurable. -/
@[fun_prop]
theorem measurable_cokerCornerProcess (R : Type*) [CommRing R] [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (u n : ℕ) :
    Measurable (fun M : InfMatrix R ↦ cokerCornerProcess R u M n) :=
  have hf : Measurable (fun A : Matrix (Fin n) (Fin (n + u)) R ↦ modClass R (matrixCoker A)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  hf.comp (measurable_infCornerMatrix n (n + u))

/-- Pushing `infMatrixMeasure ξ` forward along `infCornerMatrix n m` agrees with the product
measure `Measure.pi (fun _ : Fin n × Fin m ↦ ξ)` pushed forward to `Matrix (Fin n) (Fin m) R`. -/
theorem infMatrixMeasure_map_infCornerMatrix {R : Type*} [MeasurableSpace R] (ξ : Measure R)
    [IsProbabilityMeasure ξ] (n m : ℕ) :
    (infMatrixMeasure ξ).map (infCornerMatrix n m) =
      (Measure.pi (fun _ : Fin n × Fin m ↦ ξ)).map
        (fun f : Fin n × Fin m → R ↦ Matrix.of fun i j ↦ f (i, j)) := by
  let e : (Fin n × Fin m → R) ≃ᵐ Matrix (Fin n) (Fin m) R :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ f (i, j), invFun := fun M p ↦ M p.1 p.2
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := by
        change Measurable fun (f : Fin n × Fin m → R) (i : Fin n) (j : Fin m) ↦ f (i, j)
        rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
        exact measurable_pi_apply (i, j)
      measurable_invFun := by
        rw [measurable_pi_iff]; rintro ⟨i, j⟩
        exact (measurable_pi_apply j).comp (measurable_pi_apply i) }
  have hpi : (infMatrixMeasure ξ).map (fun M ↦ e.symm (infCornerMatrix n m M)) =
      Measure.pi (fun _ : Fin n × Fin m ↦ ξ) := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    change ((infMatrixMeasure ξ).map (⇑e.symm ∘ infCornerMatrix n m)) (Set.univ.pi t) = _
    rw [Measure.map_apply (e.symm.measurable.comp (measurable_infCornerMatrix n m))
      (MeasurableSet.univ_pi ht)]
    let I := Finset.range n ×ˢ Finset.range m
    let s : ℕ × ℕ → Set R := fun q ↦
      if h : q.1 < n ∧ q.2 < m then t (⟨q.1, h.1⟩, ⟨q.2, h.2⟩) else Set.univ
    have hpre :
        (⇑e.symm ∘ infCornerMatrix n m) ⁻¹' (Set.univ.pi t) = Set.pi (I : Set (ℕ × ℕ)) s := by
      ext M; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
        I, Finset.mem_product, Finset.mem_range, s, Function.comp_apply]
      refine ⟨fun h q ⟨hq1, hq2⟩ ↦ ?_, fun h p ↦ ?_⟩
      · rw [dite_eq_left ⟨hq1, hq2⟩]; exact h (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
      · have hp := h (p.1.1, p.2.1) ⟨p.1.2, p.2.2⟩; rwa [dite_eq_left ⟨p.1.2, p.2.2⟩] at hp
    have hs_meas : ∀ q ∈ I, MeasurableSet (s q) := fun q hq ↦ by
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩; rw [Finset.mem_range] at hq1 hq2
      dsimp only [s]; rw [dite_eq_left ⟨hq1, hq2⟩]; exact ht _
    rw [hpre, infMatrixMeasure_def, Measure.infinitePi_pi _ hs_meas]
    refine (Finset.prod_bij (fun p _ ↦ (p.1.1, p.2.1))
      (fun p _ ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr p.1.2, Finset.mem_range.mpr p.2.2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
        obtain ⟨hi, hj⟩ := Prod.mk.inj h; exact Prod.ext (Fin.ext hi) (Fin.ext hj))
      (fun ⟨a, b⟩ hab ↦ by
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩; rw [Finset.mem_range] at ha hb
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_univ _, rfl⟩)
      (fun p _ ↦ by dsimp only [s]; rw [dite_eq_left ⟨p.1.2, p.2.2⟩])).symm
  calc (infMatrixMeasure ξ).map (infCornerMatrix n m)
      = ((infMatrixMeasure ξ).map (fun M ↦ e.symm (infCornerMatrix n m M))).map e :=
        (Measure.map_map e.measurable
          (e.symm.measurable.comp (measurable_infCornerMatrix n m))).symm
    _ = (Measure.pi (fun _ : Fin n × Fin m ↦ ξ)).map e := by rw [hpi]

/-- When `ξ = uniformFinMeasure R`, the top-left `n × m` corner of `infMatrixMeasure ξ` has the
uniform distribution `uniformFinMeasure (Matrix (Fin n) (Fin m) R)`. -/
theorem infMatrixMeasure_uniform_map_infCornerMatrix {R : Type*} [Fintype R] [Nonempty R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (n m : ℕ) :
    (infMatrixMeasure (uniformFinMeasure R)).map (infCornerMatrix n m) =
      uniformFinMeasure (Matrix (Fin n) (Fin m) R) := by
  rw [infMatrixMeasure_map_infCornerMatrix]
  let e : (Fin n × Fin m → R) ≃ Matrix (Fin n) (Fin m) R :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ f (i, j), invFun := fun M p ↦ M p.1 p.2
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hpi_unif : Measure.pi (fun _ : Fin n × Fin m ↦ uniformFinMeasure R) =
      uniformFinMeasure (Fin n × Fin m → R) := by
    refine Measure.ext_of_singleton fun f ↦ ?_
    rw [Measure.pi_singleton, uniformFinMeasure_singleton]
    simp only [uniformFinMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      ← ENNReal.inv_pow, Nat.cast_pow]
  rw [hpi_unif]; exact uniformFinMeasure_map_equiv e

/-- Pushing `infMatrixMeasure (uniformFinMeasure R)` forward along `cokerCornerProcess R u · n`
equals the cokernel law of `uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)`. -/
theorem infMatrixMeasure_uniform_map_cokerCornerProcess {R : Type*} [CommRing R] [Nontrivial R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (u n : ℕ) :
    (infMatrixMeasure (uniformFinMeasure R)).map (fun M ↦ cokerCornerProcess R u M n) =
      (uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).map
        (fun M ↦ modClass R (matrixCoker M)) := by
  have hf : Measurable (fun M : Matrix (Fin n) (Fin (n + u)) R ↦ modClass R (matrixCoker M)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [show (fun M : InfMatrix R ↦ cokerCornerProcess R u M n) =
      (fun M : Matrix (Fin n) (Fin (n + u)) R ↦ modClass R (matrixCoker M)) ∘
        infCornerMatrix n (n + u) from rfl,
    ← Measure.map_map hf (measurable_infCornerMatrix n (n + u)),
    infMatrixMeasure_uniform_map_infCornerMatrix]

end InfMatrix

/-! ### 2. Exact Nakayama surjection counting and finite-`n` Sawin–Wood formula -/

section FiniteCounting

/-- The uniform probability measure on `n × m` matrices over `R`. -/
@[expose]
noncomputable def uniformMatMeasure (R : Type*) [Fintype R] [MeasurableSpace R]
    (n m : ℕ) : Measure (Matrix (Fin n) (Fin m) R) :=
  uniformFinMeasure (Matrix (Fin n) (Fin m) R)

/-- Definitional unfolding of `uniformMatMeasure`. -/
theorem uniformMatMeasure_def (R : Type*) [Fintype R] [MeasurableSpace R] (n m : ℕ) :
    uniformMatMeasure R n m = uniformFinMeasure (Matrix (Fin n) (Fin m) R) := rfl

private noncomputable def surjFinFunEquivSpan (R₀ B₀ : Type*) [CommRing R₀]
    [AddCommGroup B₀] [Module R₀ B₀] (m : ℕ) :
    {f : (Fin m → R₀) →ₗ[R₀] B₀ // Function.Surjective f} ≃
      {w : Fin m → B₀ // Submodule.span R₀ (Set.range w) = ⊤} where
  toFun := fun ⟨f, hf⟩ ↦ ⟨fun i ↦ f (Pi.single i 1), by
    rw [← Fintype.range_linearCombination]
    have heq : Fintype.linearCombination R₀ (fun i ↦ f (Pi.single i 1)) = f :=
      (Pi.basisFun R₀ (Fin m)).ext fun i ↦ by simp [Pi.basisFun_apply]
    rwa [heq, LinearMap.range_eq_top]⟩
  invFun := fun ⟨w, hw⟩ ↦ ⟨Fintype.linearCombination R₀ w, by
    rwa [← LinearMap.range_eq_top, Fintype.range_linearCombination]⟩
  left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| (Pi.basisFun R₀ (Fin m)).ext fun i ↦ by
    simp [Pi.basisFun_apply]
  right_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun _ ↦ by simp

private def funLeftCastLE (R₀ : Type*) [CommRing R₀] {m k : ℕ} (h : k ≤ m) :
    (Fin m → R₀) →ₗ[R₀] (Fin k → R₀) := LinearMap.funLeft R₀ R₀ (Fin.castLE h)

private lemma funLeftCastLE_surjective (R₀ : Type*) [CommRing R₀] {m k : ℕ} (h : k ≤ m) :
    Function.Surjective (funLeftCastLE R₀ h) := fun y ↦
  ⟨fun i ↦ if hi : i.1 < k then y ⟨i.1, hi⟩ else 0, by ext j; simp [funLeftCastLE, j.2]⟩

private lemma uniformFinMeasure_real_setOf {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (E : Set α) :
    (uniformFinMeasure α).real E = (Nat.card {x : α // x ∈ E} : ℝ) / (Nat.card α : ℝ) := by
  have hE_fin : E.Finite := Set.toFinite E
  let _ : Fintype E := hE_fin.fintype
  rw [measureReal_def, uniformFinMeasure_apply hE_fin.measurableSet, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Nat.card_eq_fintype_card,
    Set.encard_eq_coe_toFinset_card E, ENat.toENNReal_coe, ENNReal.toReal_natCast, inv_mul_eq_div,
    Set.toFinset_card E, ← Nat.card_eq_fintype_card]

/-- Over a finite field `K`, the number of `m`-tuples spanning a finite-dimensional space `W`
is `∏ j ∈ Finset.range (Module.finrank K W), (Fintype.card K ^ m - Fintype.card K ^ j)`. -/
theorem card_surjective_fin_fun_vectorSpace (K W : Type*) [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Finite W] (m : ℕ) :
    Nat.card {w : Fin m → W // Submodule.span K (Set.range w) = ⊤} =
      ∏ j ∈ Finset.range (Module.finrank K W), (Fintype.card K ^ m - Fintype.card K ^ j) := by
  classical
  let g := Module.finrank K W
  by_cases hmg : m < g
  · have : IsEmpty {w : Fin m → W // Submodule.span K (Set.range w) = ⊤} := ⟨fun ⟨w, hw⟩ ↦ by
      have hle := finrank_le_of_span_eq_top hw; rw [Fintype.card_fin] at hle; omega⟩
    rw [Nat.card_of_isEmpty]
    exact (Finset.prod_eq_zero (f := fun j ↦ Fintype.card K ^ m - Fintype.card K ^ j)
      (Finset.mem_range.mpr hmg) (Nat.sub_self _)).symm
  · have hgm : g ≤ m := not_lt.mp hmg
    let eW := (Module.finBasisOfFinrankEq K W rfl).equivFun
    let e₁ : {w : Fin m → W // Submodule.span K (Set.range w) = ⊤} ≃
        {w : Fin m → (Fin g → K) // Submodule.span K (Set.range w) = ⊤} :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨eW ∘ w, by
          rw [Set.range_comp, show ⇑eW '' Set.range w = eW.toLinearMap '' Set.range w from rfl,
            ← Submodule.map_span, hw, Submodule.map_top, LinearMap.range_eq_top]
          exact eW.surjective⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨eW.symm ∘ w, by
          rw [Set.range_comp,
            show ⇑eW.symm '' Set.range w = eW.symm.toLinearMap '' Set.range w from rfl,
            ← Submodule.map_span, hw, Submodule.map_top, LinearMap.range_eq_top]
          exact eW.symm.surjective⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; simp) }
    let e₂ : {w : Fin m → (Fin g → K) // Submodule.span K (Set.range w) = ⊤} ≃
        {s : Fin g → (Fin m → K) // LinearIndependent K s} :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨fun j i ↦ w i j, by
          let M : Matrix (Fin g) (Fin m) K := Matrix.of fun j i ↦ w i j
          have hcol : M.col = w := rfl; have hcolT : Mᵀ.col = fun j i ↦ w i j := rfl
          have htr : Mᵀ.rank = g := by
            rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, hcol, hw, finrank_top,
              Module.finrank_fin_fun]
          rw [Matrix.rank_eq_finrank_span_cols, hcolT] at htr
          rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]; exact htr.symm⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨fun i j ↦ s j i, by
          let M : Matrix (Fin g) (Fin m) K := Matrix.of fun j i ↦ s j i
          have hcolT : Mᵀ.col = s := rfl; have hcol : M.col = fun i j ↦ s j i := rfl
          have hrank : M.rank = g := by
            rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, hcolT]
            rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin] at hs; exact hs.symm
          rw [Matrix.rank_eq_finrank_span_cols, hcol] at hrank
          exact Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr (e₁.trans e₂),
      card_linearIndependent (K := K) (V := Fin m → K) (k := g) (by
        simpa [Module.finrank_fin_fun] using hgm), Module.finrank_fin_fun]
    exact Fin.prod_univ_eq_prod_range (fun j ↦ Fintype.card K ^ m - Fintype.card K ^ j) g

/-- Over a finite local ring `R`, `(residueCard R) ^ (minGenCount R B)` divides `Nat.card B` for
every finite `R`-module `B`. -/
theorem residueCard_pow_minGenCount_dvd_card (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (B : Type*) [AddCommGroup B] [Module R B] [Finite B] :
    (residueCard R) ^ (minGenCount R B) ∣ Nat.card B := by
  let k := IsLocalRing.ResidueField R
  have : Finite k := Finite.of_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective
  let π : B →ₗ[R] (k ⊗[R] B) := TensorProduct.mk R k B 1
  have hπ := TensorProduct.mk_surjective R B k IsLocalRing.residue_surjective
  have : Finite (k ⊗[R] B) := Finite.of_surjective π hπ
  let _ : Fintype k := Fintype.ofFinite k; let _ : Fintype (k ⊗[R] B) := Fintype.ofFinite _
  have hcardW : Nat.card (k ⊗[R] B) = (residueCard R) ^ (minGenCount R B) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k) (V := k ⊗[R] B),
      residueCard_def, Nat.card_eq_fintype_card, minGenCount_def]
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker π),
    Nat.card_congr (π.quotKerEquivOfSurjective hπ).toEquiv, hcardW]
  exact dvd_mul_left _ _

/-- Exact count of surjective `R`-linear maps `(Fin m → R) →ₗ[R] B` for any finite module `B`
over a finite commutative local ring `R`. -/
theorem card_surjective_fin_fun (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] (m : ℕ)
    (B : Type*) [AddCommGroup B] [Module R B] [Finite B] :
    Nat.card {f : (Fin m → R) →ₗ[R] B // Function.Surjective f} =
      (Nat.card B / (residueCard R) ^ (minGenCount R B)) ^ m *
        ∏ j ∈ Finset.range (minGenCount R B), ((residueCard R) ^ m - (residueCard R) ^ j) := by
  classical
  let k := IsLocalRing.ResidueField R
  have : Finite k := Finite.of_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective
  let _ : Fintype k := Fintype.ofFinite k
  let W := k ⊗[R] B; let π : B →ₗ[R] W := TensorProduct.mk R k B 1
  have hπ : Function.Surjective π :=
    TensorProduct.mk_surjective R B k IsLocalRing.residue_surjective
  have : Finite W := Finite.of_surjective π hπ; let _ : Fintype W := Fintype.ofFinite W
  have hcard_ker :
      Nat.card (LinearMap.ker π) = Nat.card B / (residueCard R) ^ (minGenCount R B) := by
    have hcardW : Nat.card W = (residueCard R) ^ (minGenCount R B) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k) (V := W),
        residueCard_def, Nat.card_eq_fintype_card, minGenCount_def]
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker π),
      Nat.card_congr (π.quotKerEquivOfSurjective hπ).toEquiv, hcardW,
      Nat.mul_div_left _ (pow_pos (residueCard_pos R) _)]
  have hsurj_iff : ∀ v : Fin m → B,
      Submodule.span R (Set.range v) = ⊤ ↔ Submodule.span k (Set.range (π ∘ v)) = ⊤ := fun v ↦ by
    rw [← IsLocalRing.map_tensorProduct_mk_eq_top, Submodule.map_span, ← Set.range_comp]
    change (Submodule.span R (Set.range (π ∘ v)) = ⊤) ↔ _
    rw [← Submodule.restrictScalars_span R k IsLocalRing.residue_surjective,
      Submodule.restrictScalars_eq_top_iff]
  let e₁ : {v : Fin m → B // Submodule.span R (Set.range v) = ⊤} ≃
      {v : Fin m → B // Submodule.span k (Set.range (π ∘ v)) = ⊤} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, (hsurj_iff v).mp hv⟩,
      invFun := fun ⟨v, hv⟩ ↦ ⟨v, (hsurj_iff v).mpr hv⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  choose s hs using fun w : W ↦ hπ w
  have hs' : ∀ w : W, π (s w) = w := hs
  let e₂ : {v : Fin m → B // Submodule.span k (Set.range (π ∘ v)) = ⊤} ≃
      {w : Fin m → W // Submodule.span k (Set.range w) = ⊤} × (Fin m → LinearMap.ker π) :=
    { toFun := fun ⟨v, hv⟩ ↦ (⟨π ∘ v, hv⟩, fun i ↦ ⟨v i - s (π (v i)), by
        change π (v i - s (π (v i))) = 0; rw [map_sub, hs' _, sub_self]⟩)
      invFun := fun ⟨⟨w, _⟩, z⟩ ↦ ⟨fun i ↦ s (w i) + (z i).1, by
        have hpi : π ∘ (fun i ↦ s (w i) + (z i).1) = w := by
          ext i; have hz : π (z i).1 = 0 := (z i).2; simp [map_add, hs' _, hz]
        rwa [hpi]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun i ↦ by simp [add_sub_cancel]
      right_inv := fun ⟨⟨_, _⟩, z⟩ ↦ Prod.ext
        (Subtype.ext <| funext fun i ↦ by
          have hz : π (z i).1 = 0 := (z i).2; simp [map_add, hs' _, hz])
        (funext fun i ↦ Subtype.ext <| by
          have hz : π (z i).1 = 0 := (z i).2; simp [map_add, hs' _, hz]) }
  rw [Nat.card_congr ((surjFinFunEquivSpan R B m).trans (e₁.trans e₂)), Nat.card_prod,
    Nat.card_fun, hcard_ker, card_surjective_fin_fun_vectorSpace k W m, Nat.card_fin, mul_comm,
    residueCard_def, @Nat.card_eq_fintype_card k _, minGenCount_def]

/-- Counting submodules `K ≤ Fin n → R` with `(Fin n → R) ⧸ K ≃ₗ[R] A` via the free action of
`Aut_R(A)` on `Surj_R(Fin n → R, A)`. -/
theorem card_submodule_quot_equiv_mul_card_aut (R : Type*) [CommRing R] (n : ℕ)
    (A : Type*) [AddCommGroup A] [Module R A] :
    Nat.card {K : Submodule R (Fin n → R) // Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] A)} *
      Nat.card (A ≃ₗ[R] A) =
    Nat.card {f : (Fin n → R) →ₗ[R] A // Function.Surjective f} := by
  classical
  let φ : ∀ K : {K : Submodule R (Fin n → R) // Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] A)},
      ((Fin n → R) ⧸ K.1) ≃ₗ[R] A := fun K ↦ Classical.choice K.2
  let e : {K : Submodule R (Fin n → R) // Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] A)} × (A ≃ₗ[R] A) ≃
      {f : (Fin n → R) →ₗ[R] A // Function.Surjective f} :=
    { toFun := fun ⟨K, α⟩ ↦ ⟨α.toLinearMap ∘ₗ (φ K).toLinearMap ∘ₗ K.1.mkQ,
        α.surjective.comp ((φ K).surjective.comp (Submodule.mkQ_surjective K.1))⟩
      invFun := fun ⟨f, hf⟩ ↦
        let K : {K : Submodule R (Fin n → R) // Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] A)} :=
          ⟨LinearMap.ker f, ⟨f.quotKerEquivOfSurjective hf⟩⟩
        (K, (φ K).symm.trans (f.quotKerEquivOfSurjective hf))
      left_inv := fun ⟨K, α⟩ ↦ by
        set f := α.toLinearMap ∘ₗ (φ K).toLinearMap ∘ₗ K.1.mkQ
        have hf := α.surjective.comp ((φ K).surjective.comp (Submodule.mkQ_surjective K.1))
        let K' : {K : Submodule R (Fin n → R) // Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] A)} :=
          ⟨LinearMap.ker f, ⟨f.quotKerEquivOfSurjective hf⟩⟩
        have hK : K' = K := Subtype.ext <| SetLike.ext fun x ↦ by
          change α (φ K (K.1.mkQ x)) = 0 ↔ x ∈ K.1
          rw [map_eq_zero_iff α α.injective, map_eq_zero_iff (φ K) (φ K).injective,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine Prod.ext hK (LinearEquiv.ext fun a ↦ ?_)
        obtain ⟨x, rfl⟩ := ((φ K).surjective.comp (Submodule.mkQ_surjective K.1)) a
        have h1 : (f.quotKerEquivOfSurjective hf) (K'.1.mkQ x) = f x :=
          LinearMap.quotKerEquivOfSurjective_apply_mk f hf x
        have h2 : φ K' (K'.1.mkQ x) = φ K (K.1.mkQ x) := by rw [hK]
        change ((φ K').symm.trans (f.quotKerEquivOfSurjective hf)) (φ K (K.1.mkQ x)) =
          α (φ K (K.1.mkQ x))
        rw [← h2, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, h1, h2]; rfl
      right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        let K : {K : Submodule R (Fin n → R) // Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] A)} :=
          ⟨LinearMap.ker f, ⟨f.quotKerEquivOfSurjective hf⟩⟩
        change ((φ K).symm.trans (f.quotKerEquivOfSurjective hf)) (φ K (K.1.mkQ x)) = f x
        rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        exact LinearMap.quotKerEquivOfSurjective_apply_mk f hf x }
  rw [← Nat.card_prod]; exact Nat.card_congr e

private noncomputable def finFunTensorEquiv (R : Type*) [CommRing R] [IsLocalRing R] (k : ℕ) :
    (IsLocalRing.ResidueField R ⊗[R] (Fin k → R))
      ≃ₗ[IsLocalRing.ResidueField R] (Fin k → IsLocalRing.ResidueField R) :=
  TensorProduct.piScalarRight R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R) (Fin k)

private def splitFinProdEquiv (R₀ : Type*) [CommRing R₀] (g n : ℕ) (hgn : g ≤ n) :
    ((Fin g → R₀) × (Fin (n - g) → R₀)) ≃ₗ[R₀] (Fin n → R₀) where
  toFun := fun ⟨y, z⟩ i ↦ if hi : i.1 < g then y ⟨i.1, hi⟩ else z ⟨i.1 - g, by omega⟩
  invFun := fun x ↦ (fun j ↦ x ⟨j.1, by omega⟩, fun j ↦ x ⟨g + j.1, by omega⟩)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext j; simp [j.2])
    (by ext j; simp [show ¬ (g + j.1 < g) by omega])
  right_inv := fun x ↦ by
    ext i; dsimp; split_ifs with hi
    · rfl
    · congr 1; ext; dsimp; omega
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; dsimp; split_ifs <;> rfl
  map_smul' := fun _ ⟨_, _⟩ ↦ by ext i; dsimp; split_ifs <;> rfl

/-- Minimal generator count of a product of finitely generated `R`-modules is additive. -/
theorem minGenCount_prod (R : Type*) [CommRing R] [IsLocalRing R] (A B : Type*)
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] :
    minGenCount R (A × B) = minGenCount R A + minGenCount R B := by
  let k := IsLocalRing.ResidueField R
  rw [minGenCount_def, (TensorProduct.prodRight R k k A B).finrank_eq, Module.finrank_prod,
    minGenCount_def, minGenCount_def]

/-- If `(Fin n → R) →ₗ[R] A` is surjective, then `minGenCount R A ≤ n`. -/
theorem minGenCount_le_of_surjective (R : Type*) [CommRing R] [IsLocalRing R] {n : ℕ}
    {A : Type*} [AddCommGroup A] [Module R A] {f : (Fin n → R) →ₗ[R] A}
    (hf : Function.Surjective f) : minGenCount R A ≤ n := by
  let k := IsLocalRing.ResidueField R
  have hsurj : Function.Surjective (f.baseChange k) := f.lTensor_surjective k hf
  calc minGenCount R A
      = Module.finrank k (⊤ : Submodule k (k ⊗[R] A)) := by rw [minGenCount_def, finrank_top]
    _ = Module.finrank k (LinearMap.range (f.baseChange k)) := by
        rw [LinearMap.range_eq_top.mpr hsurj]
    _ ≤ Module.finrank k (k ⊗[R] (Fin n → R)) := (f.baseChange k).finrank_range_le
    _ = n := by rw [(finFunTensorEquiv R n).finrank_eq, Module.finrank_fin_fun]

/-- If `((Fin n → R) ⧸ K) ≃ₗ[R] A`, then `minGenCount R A ≤ n`. -/
theorem minGenCount_le_of_quotEquiv (R : Type*) [CommRing R] [IsLocalRing R] {n : ℕ}
    {A : Type*} [AddCommGroup A] [Module R A] (K : Submodule R (Fin n → R))
    (e : ((Fin n → R) ⧸ K) ≃ₗ[R] A) : minGenCount R A ≤ n :=
  minGenCount_le_of_surjective R (f := e.toLinearMap ∘ₗ K.mkQ)
    (e.surjective.comp (Submodule.mkQ_surjective K))

/-- **Nakayama kernel splitting theorem**: for any `K ≤ Fin n → R` with `(Fin n → R) ⧸ K ≃ₗ[R] A`
and any minimal surjection `ψ : (Fin (minGenCount R A) → R) →ₗ[R] A`, we have a splitting
`K ≃ₗ[R] (LinearMap.ker ψ × (Fin (n - minGenCount R A) → R))`. -/
theorem submodule_equiv_ker_prod_of_quotEquiv (R : Type*) [CommRing R] [IsLocalRing R]
    {n : ℕ} {A : Type*} [AddCommGroup A] [Module R A] [Module.Finite R A]
    (K : Submodule R (Fin n → R)) (e : ((Fin n → R) ⧸ K) ≃ₗ[R] A)
    {ψ : (Fin (minGenCount R A) → R) →ₗ[R] A} (hψ : Function.Surjective ψ) :
    Nonempty (K ≃ₗ[R] (LinearMap.ker ψ × (Fin (n - minGenCount R A) → R))) := by
  classical
  let k := IsLocalRing.ResidueField R; let g := minGenCount R A
  have hgn : g ≤ n := minGenCount_le_of_quotEquiv R K e
  let φ : (Fin n → R) →ₗ[R] A := e.toLinearMap ∘ₗ K.mkQ
  have hφ := e.surjective.comp (Submodule.mkQ_surjective K)
  have hkerφ : LinearMap.ker φ = K := by ext x; simp [φ]
  choose c hc using fun i : Fin n ↦ hψ (φ (Pi.single i 1))
  let L : (Fin n → R) →ₗ[R] (Fin g → R) := Fintype.linearCombination R c
  have hψL : ψ ∘ₗ L = φ := (Pi.basisFun R (Fin n)).ext fun i ↦ by simp [L, hc i]
  let M := LinearMap.toMatrix' L; let Mbar := M.map (IsLocalRing.residue R)
  have hMbar_surj : Function.Surjective Mbar.mulVecLin := by
    have hfin_eq : Module.finrank k (k ⊗[R] (Fin g → R)) = Module.finrank k (k ⊗[R] A) := by
      rw [(finFunTensorEquiv R g).finrank_eq, Module.finrank_fin_fun, ← minGenCount_def]
    have hψ_base_surj : Function.Surjective (ψ.baseChange k) := ψ.lTensor_surjective k hψ
    have hψ_inj :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hψ_base_surj
    have hcomp_base : (ψ.baseChange k) ∘ₗ (L.baseChange k) = φ.baseChange k := by
      rw [← LinearMap.baseChange_comp, hψL]
    have hφ_base_surj : Function.Surjective (φ.baseChange k) := φ.lTensor_surjective k hφ
    have hL_surj : Function.Surjective (L.baseChange k) := fun y ↦ by
      obtain ⟨x, hx⟩ := hφ_base_surj (ψ.baseChange k y)
      exact ⟨x, hψ_inj <| by rw [← LinearMap.comp_apply, hcomp_base]; exact hx⟩
    have hMbar_eq : Mbar.mulVecLin =
        (finFunTensorEquiv R g).toLinearMap ∘ₗ (L.baseChange k) ∘ₗ
          (finFunTensorEquiv R n).symm.toLinearMap := by
      apply (Pi.basisFun k (Fin n)).ext; intro i; ext j
      simp only [LinearMap.coe_comp, Function.comp_apply, Pi.basisFun_apply, Matrix.mulVecLin_apply]
      change (Mbar *ᵥ Pi.single i 1) j =
        (finFunTensorEquiv R g) ((L.baseChange k) ((finFunTensorEquiv R n).symm (Pi.single i 1))) j
      rw [show finFunTensorEquiv R n = TensorProduct.piScalarRight R k k (Fin n) from rfl,
        TensorProduct.piScalarRight_symm_single, LinearMap.baseChange_tmul,
        show finFunTensorEquiv R g = TensorProduct.piScalarRight R k k (Fin g) from rfl,
        TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
      simp [Mbar, M, Algebra.smul_def, k, IsLocalRing.ResidueField.algebraMap_eq]
    rw [hMbar_eq]; exact (finFunTensorEquiv R g).surjective.comp
      (hL_surj.comp (finFunTensorEquiv R n).symm.surjective)
  choose sk hsk using fun j : Fin g ↦ hMbar_surj (Pi.single j 1)
  choose s₀ hs₀ using fun (j : Fin g) (i : Fin n) ↦ IsLocalRing.residue_surjective (sk j i)
  let S₀ := Fintype.linearCombination R s₀; let G := LinearMap.toMatrix' (L ∘ₗ S₀)
  have hGbar : G.map (IsLocalRing.residue R) = 1 := by
    ext r j
    change IsLocalRing.residue R (L (S₀ (Pi.single j 1)) r) = (1 : Matrix (Fin g) (Fin g) k) r j
    have hskj : (Mbar *ᵥ sk j) r = (Pi.single j (1 : k) : Fin g → k) r := congrFun (hsk j) r
    rw [show S₀ (Pi.single j 1) = s₀ j by simp [S₀],
      (LinearMap.toMatrix'_mulVec L (s₀ j)).symm, Matrix.mulVec, dotProduct, map_sum,
      show (∑ x : Fin n, IsLocalRing.residue R (M r x * s₀ j x)) = (Mbar *ᵥ sk j) r from
        Finset.sum_congr rfl fun x _ ↦ by rw [map_mul, hs₀ j x]; rfl,
      hskj, Pi.single_apply, Matrix.one_apply, eq_comm]
  have hG_det : IsUnit G.det := by
    apply isUnit_of_map_unit (IsLocalRing.residue R)
    have hdet : (G.map (IsLocalRing.residue R)).det = IsLocalRing.residue R G.det :=
      (RingHom.map_det (IsLocalRing.residue R) G).symm
    rw [← hdet, hGbar, Matrix.det_one]; exact isUnit_one
  let P := Matrix.GeneralLinearGroup.mk'' G hG_det
  let S : (Fin g → R) →ₗ[R] (Fin n → R) := S₀ ∘ₗ P.inv.mulVecLin
  have hLS : L ∘ₗ S = LinearMap.id := (Pi.basisFun R (Fin g)).ext fun j ↦ by
    change ((L ∘ₗ S₀) (P.inv *ᵥ (Pi.basisFun R (Fin g) j))) = Pi.basisFun R (Fin g) j
    rw [(Matrix.toLin'_toMatrix' (L ∘ₗ S₀)).symm]
    change G *ᵥ (P.inv *ᵥ (Pi.basisFun R (Fin g) j)) = Pi.basisFun R (Fin g) j
    rw [Matrix.mulVec_mulVec, show G = P.val from rfl, P.val_inv, Matrix.one_mulVec]
  have hker_dim : Module.finrank k (LinearMap.ker Mbar.mulVecLin) = n - g := by
    have hrk := Mbar.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hMbar_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrk
    change g + Module.finrank k (LinearMap.ker Mbar.mulVecLin) = n at hrk; omega
  let bKer := Module.finBasisOfFinrankEq k (LinearMap.ker Mbar.mulVecLin) hker_dim
  choose w₀ hw₀ using fun (i : Fin (n - g)) (j : Fin n) ↦
    IsLocalRing.residue_surjective ((bKer i).1 j)
  let w : Fin (n - g) → (Fin n → R) := fun i ↦ w₀ i - S (L (w₀ i))
  have hw_ker : ∀ i, L (w i) = 0 := fun i ↦ by
    dsimp only [w]; rw [map_sub, ← LinearMap.comp_apply L S, hLS, LinearMap.id_apply, sub_self]
  have hw_res : ∀ i j, IsLocalRing.residue R (w i j) = (bKer i).1 j := fun i j ↦ by
    have hL0 : ∀ r, IsLocalRing.residue R (L (w₀ i) r) = 0 := fun r ↦ by
      rw [(LinearMap.toMatrix'_mulVec L (w₀ i)).symm, Matrix.mulVec, dotProduct, map_sum,
        show (∑ x : Fin n, IsLocalRing.residue R (M r x * w₀ i x)) = (Mbar *ᵥ (bKer i).1) r from
          Finset.sum_congr rfl fun x _ ↦ by rw [map_mul, hw₀ i x]; rfl]
      exact congrFun (bKer i).2 r
    have hS0 : IsLocalRing.residue R (S (L (w₀ i)) j) = 0 := by
      rw [(LinearMap.toMatrix'_mulVec S (L (w₀ i))).symm, Matrix.mulVec, dotProduct, map_sum]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [map_mul, hL0 r, mul_zero]
    dsimp only [w]; rw [Pi.sub_apply, map_sub, hw₀ i j, hS0, sub_zero]
  let T := LinearMap.coprod S (Fintype.linearCombination R w)
  let H := LinearMap.toMatrix' (T ∘ₗ (splitFinProdEquiv R g n hgn).symm.toLinearMap)
  let Sbar := ((LinearMap.toMatrix' S).map (IsLocalRing.residue R)).mulVecLin
  let Tbar := LinearMap.coprod Sbar (Fintype.linearCombination k fun i ↦ (bKer i).1)
  have hHbar_eq : (H.map (IsLocalRing.residue R)).mulVecLin =
      Tbar ∘ₗ (splitFinProdEquiv k g n hgn).symm.toLinearMap := by
    apply (Pi.basisFun k (Fin n)).ext; intro i; ext r
    simp only [LinearMap.coe_comp, Function.comp_apply, Pi.basisFun_apply, Matrix.mulVecLin_apply]
    change (H.map (IsLocalRing.residue R) *ᵥ Pi.single i 1) r =
      Tbar ((splitFinProdEquiv k g n hgn).symm (Pi.single i 1)) r
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.map_apply,
      show H r i = T ((splitFinProdEquiv R g n hgn).symm (Pi.single i 1)) r from rfl]
    change IsLocalRing.residue R ((S ((splitFinProdEquiv R g n hgn).symm (Pi.single i 1)).1 +
        Fintype.linearCombination R w ((splitFinProdEquiv R g n hgn).symm (Pi.single i 1)).2) r) =
      (Sbar ((splitFinProdEquiv k g n hgn).symm (Pi.single i 1)).1 +
        Fintype.linearCombination k (fun j ↦ (bKer j).1)
          ((splitFinProdEquiv k g n hgn).symm (Pi.single i 1)).2) r
    rw [Pi.add_apply, Pi.add_apply, map_add]; congr 1
    · rw [(LinearMap.toMatrix'_mulVec S _).symm, Matrix.mulVec, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul]; congr 1; dsimp only [splitFinProdEquiv]
        simp [Pi.single_apply, apply_ite (IsLocalRing.residue R)]
    · rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, Finset.sum_apply,
        Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hw_res j r]
        congr 1; dsimp only [splitFinProdEquiv]
        simp [Pi.single_apply, apply_ite (IsLocalRing.residue R)]
  have hMSbar : Mbar.mulVecLin ∘ₗ Sbar = LinearMap.id := by
    have hmat1 : M * LinearMap.toMatrix' S = (1 : Matrix (Fin g) (Fin g) R) := by
      rw [show M = LinearMap.toMatrix' L from rfl, ← LinearMap.toMatrix'_comp, hLS]
      ext a b; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
    change Mbar.mulVecLin ∘ₗ ((LinearMap.toMatrix' S).map (IsLocalRing.residue R)).mulVecLin =
      LinearMap.id
    rw [← Matrix.mulVecLin_mul, ← Matrix.map_mul, hmat1, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.mulVecLin_one]
  have hTbar_inj : Function.Injective Tbar := by
    rw [injective_iff_map_eq_zero]; rintro ⟨y, z⟩ h0
    have hy : y = 0 := by
      have hM0 := congrArg Mbar.mulVecLin h0
      have hcomb : Mbar.mulVecLin (Fintype.linearCombination k (fun i ↦ (bKer i).1) z) = 0 := by
        rw [Fintype.linearCombination_apply, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, (bKer i).2, smul_zero]
      have hSy : Mbar.mulVecLin (Sbar y) = y := LinearMap.congr_fun hMSbar y
      change Mbar.mulVecLin (Sbar y + Fintype.linearCombination k (fun i ↦ (bKer i).1) z) =
        Mbar.mulVecLin 0 at hM0
      rwa [map_add, map_zero, hSy, hcomb, add_zero] at hM0
    subst hy
    have hli := (LinearMap.linearIndependent_iff (LinearMap.ker Mbar.mulVecLin).subtype
      (Submodule.ker_subtype _)).mpr bKer.linearIndependent
    have hz0 : Fintype.linearCombination k (fun i ↦ (bKer i).1) z = 0 := by simpa [Tbar] using h0
    have hz := Fintype.linearIndependent_iff.mp hli z (by rwa [← Fintype.linearCombination_apply])
    ext i <;> simp [hz]
  have hH_det : IsUnit H.det := by
    apply isUnit_of_map_unit (IsLocalRing.residue R)
    have hdet : (H.map (IsLocalRing.residue R)).det = IsLocalRing.residue R H.det :=
      (RingHom.map_det (IsLocalRing.residue R) H).symm
    rw [← hdet]
    have hHbar_inj : Function.Injective (H.map (IsLocalRing.residue R)).mulVec := by
      change Function.Injective (H.map (IsLocalRing.residue R)).mulVecLin
      rw [hHbar_eq]
      exact hTbar_inj.comp (splitFinProdEquiv k g n hgn).symm.injective
    exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hHbar_inj)
  let H_gl := Matrix.GeneralLinearGroup.mk'' H hH_det
  have hH_bij : Function.Bijective H.mulVecLin := ⟨fun x y hxy ↦ by
    have := congrArg (fun v ↦ H_gl.inv *ᵥ v) hxy
    change H_gl.inv *ᵥ (H *ᵥ x) = H_gl.inv *ᵥ (H *ᵥ y) at this
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show H = H_gl.val from rfl, H_gl.inv_val,
      Matrix.one_mulVec, Matrix.one_mulVec] at this, fun y ↦ ⟨H_gl.inv *ᵥ y, by
    change H *ᵥ (H_gl.inv *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, show H = H_gl.val from rfl, H_gl.val_inv, Matrix.one_mulVec]⟩⟩
  have hT_bij : Function.Bijective T := by
    have h1 : H.mulVecLin = T ∘ₗ (splitFinProdEquiv R g n hgn).symm.toLinearMap :=
      Matrix.toLin'_toMatrix' _
    rw [show T = H.mulVecLin ∘ₗ (splitFinProdEquiv R g n hgn).toLinearMap from by
      rw [h1, LinearMap.comp_assoc]; apply LinearMap.ext; rintro ⟨_, _⟩; simp]
    exact hH_bij.comp (splitFinProdEquiv R g n hgn).bijective
  let eT := LinearEquiv.ofBijective T hT_bij
  have hL_T : ∀ y z, L (eT (y, z)) = y := fun y z ↦ by
    change L (S y + Fintype.linearCombination R w z) = y
    have hcomb := Fintype.linearCombination_apply R w z
    rw [map_add, ← LinearMap.comp_apply L S, hLS, LinearMap.id_apply, hcomb, map_sum,
      Finset.sum_eq_zero (fun i _ ↦ by rw [map_smul, hw_ker i, smul_zero]), add_zero]
  have hmem : ∀ y z, eT (y, z) ∈ K ↔ y ∈ LinearMap.ker ψ := fun y z ↦ by
    rw [← hkerφ, LinearMap.mem_ker, LinearMap.mem_ker, ← hψL, LinearMap.comp_apply, hL_T]
  let eKer : (LinearMap.ker ψ × (Fin (n - g) → R)) ≃ₗ[R] K :=
    { toFun := fun ⟨y, z⟩ ↦ ⟨eT (y.1, z), (hmem y.1 z).mpr y.2⟩
      invFun := fun x ↦
        (⟨(eT.symm x.1).1, (hmem (eT.symm x.1).1 (eT.symm x.1).2).mp (by simp)⟩, (eT.symm x.1).2)
      left_inv := fun ⟨⟨y, _⟩, z⟩ ↦ by
        have hsymm := eT.symm_apply_apply (y, z)
        exact Prod.ext (Subtype.ext (by simp [hsymm])) (by simp [hsymm])
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eT.apply_symm_apply x)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (eT.map_add (x₁.1.1, x₁.2) (x₂.1.1, x₂.2))
      map_smul' := fun r x ↦ Subtype.ext (eT.map_smul r (x.1.1, x.2)) }
  exact ⟨eKer.symm⟩

/-- Index formula for any `K ≤ Fin n → R` with `(Fin n → R) ⧸ K ≃ₗ[R] A`:
`(minGenCount R K : ℤ) = (n : ℤ) - cokerDimDiff R A` and
`Nat.card K * Nat.card A = Nat.card R ^ n`. -/
theorem minGenCount_submodule_of_quotEquiv (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    {n : ℕ} {A : Type*} [AddCommGroup A] [Module R A] [Finite A]
    (K : Submodule R (Fin n → R)) (e : ((Fin n → R) ⧸ K) ≃ₗ[R] A) :
    (minGenCount R K : ℤ) = (n : ℤ) - cokerDimDiff R A ∧
      Nat.card K * Nat.card A = Nat.card R ^ n := by
  let ψ := Classical.choose (exists_surjective_fin_fun_of_finite R A)
  have hψ := Classical.choose_spec (exists_surjective_fin_fun_of_finite R A)
  obtain ⟨eK⟩ := submodule_equiv_ker_prod_of_quotEquiv R K e hψ
  have hgen : minGenCount R K = minRelCount R A + (n - minGenCount R A) := by
    rw [minGenCount_congr R eK, minGenCount_prod, minGenCount_fin_fun,
      minRelCount_eq_minGenCount_ker R hψ]
  have hcard : Nat.card K * Nat.card A = Nat.card R ^ n := by
    rw [← Nat.card_congr e.toEquiv, ← Submodule.card_eq_card_quotient_mul_card K,
      Nat.card_fun, Nat.card_fin]
  have hgn := minGenCount_le_of_quotEquiv R K e
  refine ⟨?_, hcard⟩
  rw [cokerDimDiff_def, hgen]; omega

private lemma heq_surj_linearMap {R E F : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [AddCommGroup F] [Module R F] {K₁ K₂ : Submodule R F} (hK : K₁ = K₂)
    {f₁ : E →ₗ[R] K₁} (hf₁ : Function.Surjective f₁)
    {f₂ : E →ₗ[R] K₂} (hf₂ : Function.Surjective f₂)
    (hf : K₁.subtype ∘ₗ f₁ = K₂.subtype ∘ₗ f₂) :
    HEq (⟨f₁, hf₁⟩ : {f : E →ₗ[R] K₁ // Function.Surjective f})
        (⟨f₂, hf₂⟩ : {f : E →ₗ[R] K₂ // Function.Surjective f}) := by
  subst hK
  exact heq_of_eq (Subtype.ext (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun hf x)))

private lemma prod_sub_pow_eq (q : ℝ) (hq : 0 < q) (m k : ℕ) (hkm : k ≤ m) :
    (q ^ k)⁻¹ ^ m * ∏ j ∈ Finset.range k, (q ^ m - q ^ j) =
      ∏ j ∈ Finset.range k, (1 - q⁻¹ ^ (m - j)) := by
  have hq0 : q ≠ 0 := hq.ne'
  rw [show (q ^ k)⁻¹ ^ m = ∏ _j ∈ Finset.range k, (q ^ m)⁻¹ by
    rw [Finset.prod_const, Finset.card_range, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul,
      mul_comm k m], ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hsplit : m = (m - j) + j :=
    (Nat.sub_add_cancel ((Finset.mem_range.mp hj).trans_le hkm).le).symm
  rw [mul_sub, inv_mul_cancel₀ (pow_ne_zero m hq0)]
  congr 1; nth_rw 1 [hsplit]
  rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hq0), mul_one, inv_pow]

private lemma prod_nat_cast_sub_eq (q m k : ℕ) (hq : 0 < q) (hkm : k ≤ m) :
    ∏ j ∈ Finset.range k, ((q ^ m - q ^ j : ℕ) : ℝ) =
      (q : ℝ) ^ (k * m) * ∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (m - j)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcast : ∏ j ∈ Finset.range k, ((q ^ m - q ^ j : ℕ) : ℝ) =
      ∏ j ∈ Finset.range k, ((q : ℝ) ^ m - (q : ℝ) ^ j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Nat.cast_sub (Nat.pow_le_pow_right hq ((Finset.mem_range.mp hj).trans_le hkm).le)]
      push_cast; rfl
  rw [hcast, ← prod_sub_pow_eq (q : ℝ) hq_pos m k hkm, inv_pow, ← pow_mul]
  field_simp [hq_pos.ne']

private lemma prod_range_sub_eq_prod_Icc {α : Type*} [CommMonoid α] (f : ℕ → α)
    (a N : ℕ) (haN : a ≤ N) :
    ∏ j ∈ Finset.range (N - a), f (N - j) = ∏ i ∈ Finset.Icc (a + 1) N, f i :=
  Finset.prod_bij (fun j _ ↦ N - j)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le N j⟩)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
    (fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
      exact ⟨N - i, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

/-- Exact finite-`n` Sawin–Wood formula for the probability that a uniform `n × (n + u)` matrix
over a finite commutative local ring `R` has cokernel isomorphic to `A`. -/
theorem uniformFinMeasure_matrixCoker_eq (R : Type*) [CommRing R] [IsLocalRing R] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (n u : ℕ) (A : Type*) [AddCommGroup A]
    [Module R A] [Finite A] :
    (uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).real
        {M | modClass R (matrixCoker M) = modClass R A} =
      if minGenCount R A ≤ n ∧ 0 ≤ cokerDimDiff R A + (u : ℤ) then
        ((Nat.card A : ℝ) ^ u * (Nat.card (A ≃ₗ[R] A) : ℝ))⁻¹ *
          (∏ j ∈ Finset.range (minGenCount R A), (1 - (residueCard R : ℝ)⁻¹ ^ (n - j))) *
          (∏ i ∈ Finset.Icc (cokerDimDiff R A + (u : ℤ) + 1).toNat (n + u),
            (1 - (residueCard R : ℝ)⁻¹ ^ i))
      else 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let g := minGenCount R A; let d := cokerDimDiff R A; let q := residueCard R
  let S_mat := {M : Matrix (Fin n) (Fin (n + u)) R // Nonempty (matrixCoker M ≃ₗ[R] A)}
  let SubA := {K : Submodule R (Fin n → R) // Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] A)}
  have hrange_fn : ∀ (K : Submodule R (Fin n → R)) {f : (Fin (n + u) → R) →ₗ[R] K},
      Function.Surjective f →
        LinearMap.range (LinearMap.toMatrix' (K.subtype ∘ₗ f)).mulVecLin = K :=
    fun K f hf ↦ by
      change LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' (K.subtype ∘ₗ f))) = K
      rw [Matrix.toLin'_toMatrix', LinearMap.range_comp, LinearMap.range_eq_top.mpr hf,
        Submodule.map_top, Submodule.range_subtype]
  let eMat : S_mat ≃ Σ K : SubA, {f : (Fin (n + u) → R) →ₗ[R] K.1 // Function.Surjective f} :=
    { toFun := fun ⟨M, hM⟩ ↦ ⟨⟨LinearMap.range M.mulVecLin, hM⟩,
        ⟨M.mulVecLin.codRestrict _ (LinearMap.mem_range_self M.mulVecLin),
          fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩⟩
      invFun := fun ⟨⟨K, hK⟩, ⟨f, hf⟩⟩ ↦ ⟨LinearMap.toMatrix' (K.subtype ∘ₗ f),
        let ⟨e⟩ := hK; ⟨(Submodule.quotEquivOfEq _ _ (hrange_fn K hf)).trans e⟩⟩
      left_inv := fun ⟨M, _⟩ ↦ Subtype.ext (by
        change LinearMap.toMatrix' ((LinearMap.range M.mulVecLin).subtype ∘ₗ
          M.mulVecLin.codRestrict _ _) = M
        rw [show (LinearMap.range M.mulVecLin).subtype ∘ₗ
            M.mulVecLin.codRestrict _ (LinearMap.mem_range_self M.mulVecLin) = M.mulVecLin from
          LinearMap.ext fun _ ↦ rfl]; exact LinearMap.toMatrix'_toLin' M)
      right_inv := fun ⟨⟨K, _⟩, ⟨f, hf⟩⟩ ↦
        Sigma.ext (Subtype.ext (hrange_fn K hf)) (heq_surj_linearMap (hrange_fn K hf) _ hf
          (LinearMap.ext fun x ↦ LinearMap.toMatrix'_mulVec (K.subtype ∘ₗ f) x)) }
  have hprob_eq : (uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).real
        {M | modClass R (matrixCoker M) = modClass R A} =
      (Nat.card S_mat : ℝ) / (Nat.card R : ℝ) ^ (n * (n + u)) := by
    rw [uniformFinMeasure_real_setOf, Matrix.card_matrix, Nat.card_fin, Nat.card_fin,
      mul_comm (n + u) n, Nat.cast_pow]
    exact congrArg (fun k : ℕ ↦ (k : ℝ) / _) <| Nat.card_congr
      { toFun := fun ⟨M, hM⟩ ↦ ⟨M, (modClass_eq_iff R).mp hM⟩,
        invFun := fun ⟨M, hM⟩ ↦ ⟨M, (modClass_eq_iff R).mpr hM⟩,
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hprob_eq]
  split_ifs with hcond
  · rcases hcond with ⟨hgn, hdu⟩
    let a : ℕ := (d + (u : ℤ)).toNat
    have ha_int : (a : ℤ) = d + (u : ℤ) := Int.toNat_of_nonneg hdu
    have ha1 : (d + (u : ℤ) + 1).toNat = a + 1 := by omega
    let ψ₀ := Classical.choose (exists_surjective_fin_fun_of_finite R A)
    have hψ₀ := Classical.choose_spec (exists_surjective_fin_fun_of_finite R A)
    let φ₀ : (Fin n → R) →ₗ[R] A := ψ₀ ∘ₗ funLeftCastLE R hgn
    let K₀ : SubA := ⟨LinearMap.ker φ₀,
      ⟨φ₀.quotKerEquivOfSurjective (hψ₀.comp (funLeftCastLE_surjective R hgn))⟩⟩
    have hK₀_idx := minGenCount_submodule_of_quotEquiv R K₀.1 (Classical.choice K₀.2)
    have ha_le : a ≤ n + u := by omega
    have hk_gen_eq : ∀ K : SubA, minGenCount R K.1 = (n + u) - a := fun K ↦ by
      have hidx := minGenCount_submodule_of_quotEquiv R K.1 (Classical.choice K.2); omega
    have hK_card_eq : ∀ K : SubA, Nat.card K.1 = Nat.card R ^ n / Nat.card A := fun K ↦ by
      have hidx := minGenCount_submodule_of_quotEquiv R K.1 (Classical.choice K.2)
      rw [← hidx.2, Nat.mul_div_left _ Nat.card_pos]
    have hA_dvd : Nat.card A ∣ Nat.card R ^ n := by rw [← hK₀_idx.2]; exact dvd_mul_left _ _
    let cK := Nat.card R ^ n / Nat.card A
    let NSurjK := (cK / q ^ ((n + u) - a)) ^ (n + u) *
      ∏ j ∈ Finset.range ((n + u) - a), (q ^ (n + u) - q ^ j)
    have hK_surj : ∀ K : SubA,
        Nat.card {f : (Fin (n + u) → R) →ₗ[R] K.1 // Function.Surjective f} = NSurjK := fun K ↦ by
      have : Finite K.1 := Subtype.finite
      rw [card_surjective_fin_fun R (n + u) K.1, hK_card_eq K, hk_gen_eq K]
    have : Finite SubA :=
      @Subtype.finite _ (Finite.of_injective SetLike.coe SetLike.coe_injective) _
    let _ : Fintype SubA := Fintype.ofFinite SubA
    have hSmat_card : Nat.card S_mat = Nat.card SubA * NSurjK := by
      have hfin (K : SubA) :
          Finite {f : (Fin (n + u) → R) →ₗ[R] K.1 // Function.Surjective f} := by
        let _ : Finite K.1 := Subtype.finite
        exact Finite.of_injective (fun f ↦ (f.1 : (Fin (n + u) → R) → K.1))
          (fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h))
      let _ (K : SubA) : Fintype {f : (Fin (n + u) → R) →ₗ[R] K.1 // Function.Surjective f} :=
        @Fintype.ofFinite _ (hfin K)
      let _ : Fintype S_mat := Fintype.ofFinite S_mat
      rw [Nat.card_congr eMat, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card, hK_surj, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← Nat.card_eq_fintype_card]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast residueCard_pos R
    have hA_pos : (0 : ℝ) < (Nat.card A : ℝ) := by exact_mod_cast Nat.card_pos (α := A)
    have hAut_pos : (0 : ℝ) < (Nat.card (A ≃ₗ[R] A) : ℝ) := by
      have : Finite (A ≃ₗ[R] A) := Finite.of_injective (fun e ↦ (e : A → A)) DFunLike.coe_injective
      have : Nonempty (A ≃ₗ[R] A) := ⟨LinearEquiv.refl R A⟩
      exact_mod_cast Nat.card_pos (α := A ≃ₗ[R] A)
    have hR_pos : (0 : ℝ) < (Nat.card R : ℝ) := by exact_mod_cast Nat.card_pos (α := R)
    have hSubA_real : (Nat.card SubA : ℝ) = (Nat.card (A ≃ₗ[R] A) : ℝ)⁻¹ * (Nat.card A : ℝ) ^ n *
        ∏ j ∈ Finset.range g, (1 - (q : ℝ)⁻¹ ^ (n - j)) := by
      have hmul := card_submodule_quot_equiv_mul_card_aut R n A
      rw [card_surjective_fin_fun R n A] at hmul
      have hmul' := congrArg (Nat.cast (R := ℝ)) hmul; push_cast at hmul'
      rw [Nat.cast_div (residueCard_pow_minGenCount_dvd_card R A) (by
          exact_mod_cast (pow_pos (residueCard_pos R) g).ne'),
        Nat.cast_pow, prod_nat_cast_sub_eq q n g (residueCard_pos R) hgn] at hmul'
      change (Nat.card SubA : ℝ) * (Nat.card (A ≃ₗ[R] A) : ℝ) =
        ((Nat.card A : ℝ) / (q : ℝ) ^ g) ^ n *
          ((q : ℝ) ^ (g * n) * ∏ j ∈ Finset.range g, (1 - (q : ℝ)⁻¹ ^ (n - j))) at hmul'
      have hsimp : ((Nat.card A : ℝ) / (q : ℝ) ^ g) ^ n *
            ((q : ℝ) ^ (g * n) * ∏ j ∈ Finset.range g, (1 - (q : ℝ)⁻¹ ^ (n - j))) =
          (Nat.card A : ℝ) ^ n * ∏ j ∈ Finset.range g, (1 - (q : ℝ)⁻¹ ^ (n - j)) := by
        rw [div_pow, ← pow_mul, mul_comm g n]; field_simp [hq_pos.ne']
      rw [hsimp] at hmul'
      exact (eq_mul_inv_iff_mul_eq₀ hAut_pos.ne').mpr hmul' |>.trans (by ring)
    have hSurjK_real : (NSurjK : ℝ) =
        (Nat.card R : ℝ) ^ (n * (n + u)) * (Nat.card A : ℝ)⁻¹ ^ (n + u) *
          ∏ i ∈ Finset.Icc (d + (u : ℤ) + 1).toNat (n + u), (1 - (q : ℝ)⁻¹ ^ i) := by
      have : Finite K₀.1 := Subtype.finite
      have hdvd_K : q ^ ((n + u) - a) ∣ Nat.card R ^ n / Nat.card A := by
        have h1 := hk_gen_eq K₀; have h2 := hK_card_eq K₀
        rw [← h1, ← h2]; exact residueCard_pow_minGenCount_dvd_card R K₀.1
      have hcK_real : (cK : ℝ) = (Nat.card R : ℝ) ^ n / (Nat.card A : ℝ) := by
        dsimp only [cK]; rw [Nat.cast_div hA_dvd hA_pos.ne']; push_cast; rfl
      have hNS_real : (NSurjK : ℝ) = ((cK : ℝ) / (q : ℝ) ^ ((n + u) - a)) ^ (n + u) *
          ((q : ℝ) ^ (((n + u) - a) * (n + u)) *
            ∏ j ∈ Finset.range ((n + u) - a), (1 - (q : ℝ)⁻¹ ^ (n + u - j))) := by
        dsimp only [NSurjK]; push_cast
        rw [Nat.cast_div hdvd_K (by exact_mod_cast (pow_pos (residueCard_pos R) _).ne'),
          Nat.cast_pow, prod_nat_cast_sub_eq q (n + u) ((n + u) - a) (residueCard_pos R)
            (Nat.sub_le _ _)]
      rw [hNS_real, hcK_real, div_pow, div_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
        prod_range_sub_eq_prod_Icc (fun i ↦ 1 - (q : ℝ)⁻¹ ^ i) a (n + u) ha_le, ← ha1]
      have hq_ne : ((q : ℝ) ^ ((n + u) - a)) ^ (n + u) ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ hq_pos.ne')
      rw [← pow_mul, ← pow_mul, mul_comm ((n + u) - a) (n + u)]
      field_simp [hq_pos.ne', hA_pos.ne']
    rw [hSmat_card, Nat.cast_mul, hSubA_real, hSurjK_real]
    have hpowA : (Nat.card A : ℝ) ^ n * (Nat.card A : ℝ)⁻¹ ^ (n + u) =
        ((Nat.card A : ℝ) ^ u)⁻¹ := by rw [inv_pow, pow_add]; field_simp [hA_pos.ne']
    have hR_cancel : (Nat.card R : ℝ) ^ (n * (n + u)) / (Nat.card R : ℝ) ^ (n * (n + u)) = 1 :=
      div_self (pow_ne_zero _ hR_pos.ne')
    calc ((Nat.card (A ≃ₗ[R] A) : ℝ)⁻¹ * (Nat.card A : ℝ) ^ n *
            ∏ j ∈ Finset.range g, (1 - (q : ℝ)⁻¹ ^ (n - j))) *
          ((Nat.card R : ℝ) ^ (n * (n + u)) * (Nat.card A : ℝ)⁻¹ ^ (n + u) *
            ∏ i ∈ Finset.Icc (d + (u : ℤ) + 1).toNat (n + u), (1 - (q : ℝ)⁻¹ ^ i)) /
          (Nat.card R : ℝ) ^ (n * (n + u))
        = (Nat.card (A ≃ₗ[R] A) : ℝ)⁻¹ * ((Nat.card A : ℝ) ^ n * (Nat.card A : ℝ)⁻¹ ^ (n + u)) *
            (∏ j ∈ Finset.range g, (1 - (q : ℝ)⁻¹ ^ (n - j))) *
            (∏ i ∈ Finset.Icc (d + (u : ℤ) + 1).toNat (n + u), (1 - (q : ℝ)⁻¹ ^ i)) *
            ((Nat.card R : ℝ) ^ (n * (n + u)) / (Nat.card R : ℝ) ^ (n * (n + u))) := by ring
      _ = ((Nat.card A : ℝ) ^ u * (Nat.card (A ≃ₗ[R] A) : ℝ))⁻¹ *
            (∏ j ∈ Finset.range g, (1 - (q : ℝ)⁻¹ ^ (n - j))) *
            (∏ i ∈ Finset.Icc (d + (u : ℤ) + 1).toNat (n + u), (1 - (q : ℝ)⁻¹ ^ i)) := by
          rw [hpowA, hR_cancel, mul_one, mul_inv]; ring
  · have : IsEmpty S_mat := ⟨fun ⟨M, ⟨e⟩⟩ ↦ by
      let K : Submodule R (Fin n → R) := LinearMap.range M.mulVecLin
      have hidx := minGenCount_submodule_of_quotEquiv R K e
      have hK_le : minGenCount R K ≤ n + u := minGenCount_le_of_surjective R
        (f := M.mulVecLin.codRestrict K (LinearMap.mem_range_self M.mulVecLin))
        (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩)
      exact hcond ⟨minGenCount_le_of_quotEquiv R K e, by omega⟩⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

/-- Uniform-matrix restatement of `uniformFinMeasure_matrixCoker_eq`. -/
theorem uniformMatMeasure_matrixCoker_eq (R : Type*) [CommRing R] [IsLocalRing R] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (n u : ℕ) (A : Type*) [AddCommGroup A]
    [Module R A] [Finite A] :
    (uniformMatMeasure R n (n + u)).real
        {M | modClass R (matrixCoker M) = modClass R A} =
      if minGenCount R A ≤ n ∧ 0 ≤ cokerDimDiff R A + (u : ℤ) then
        ((Nat.card A : ℝ) ^ u * (Nat.card (A ≃ₗ[R] A) : ℝ))⁻¹ *
          (∏ j ∈ Finset.range (minGenCount R A), (1 - (residueCard R : ℝ)⁻¹ ^ (n - j))) *
          (∏ i ∈ Finset.Icc (cokerDimDiff R A + (u : ℤ) + 1).toNat (n + u),
            (1 - (residueCard R : ℝ)⁻¹ ^ i))
      else 0 := by rw [uniformMatMeasure_def, uniformFinMeasure_matrixCoker_eq]

end FiniteCounting

end Papers.arxiv_2609_10894
