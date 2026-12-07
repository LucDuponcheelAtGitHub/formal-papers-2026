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

public import Papers.arxiv_2609_10894.BorderSchurCompression
public import Papers.arxiv_2609_10894.FiniteGroupFourierTV
public import Papers.arxiv_2609_10894.LocalRingCokernel
public import Papers.arxiv_2609_10894.MarkovTVLimit
public import Papers.arxiv_2609_10894.SawinWoodFormula
public import Papers.arxiv_2609_10894.SawinWoodMeasure

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Uniform Cokernel Markov Chain, Stationarity, Irreducibility, and Ergodic Theorem

Formalizes the uniform cokernel Markov transition operator $\Delta_u$, its independence of the
chosen matrix representative, the exact Markov-chain path law of the uniform infinite corner
cokernel process, stationarity of the local Cohen–Lenstra measure $\mu_u$, irreducibility and
aperiodicity on `RealizableCoker R u`, and the almost-sure ergodic theorem in the uniform case
under standard Lean axioms.

## Main declarations

* Realizable corner cokernels: `Papers.arxiv_2609_10894.realizableCokerOfMatrix`,
  `Papers.arxiv_2609_10894.realizableCornerProcess`.
* Gaschütz–Nakayama $\mathrm{GL}$-equivalence and uniform border transition kernel $\Delta_u$:
  `Papers.arxiv_2609_10894.exists_gl_mul_eq_of_matrixCoker_equiv`,
  `Papers.arxiv_2609_10894.cokerTransitionKernel`,
  `Papers.arxiv_2609_10894.cokerTransitionKernel_eq_of_matrix`,
  `Papers.arxiv_2609_10894.cokerTransitionKernelClass`.
* Markov path law, stationarity of $\mu_u$, irreducibility, aperiodicity, and ergodic theorem:
  `Papers.arxiv_2609_10894.infMatrixMeasure_uniform_map_realizableCornerProcess`,
  `Papers.arxiv_2609_10894.infMatrixMeasure_uniform_map_cokerCornerProcess_path`,
  `Papers.arxiv_2609_10894.cokerTransitionKernel_invariant_cohenLenstraRealizableMeasure`,
  `Papers.arxiv_2609_10894.cokerTransitionKernelClass_invariant_cohenLenstraLocalMeasure`,
  `Papers.arxiv_2609_10894.isIrreducible_cokerTransitionKernel`,
  `Papers.arxiv_2609_10894.isAperiodic_cokerTransitionKernel`,
  `Papers.arxiv_2609_10894.ae_tendsto_cesaro_realizableCornerProcess_indicator`,
  `Papers.arxiv_2609_10894.ae_tendsto_cesaro_cokerCornerProcess_indicator`,
  `Papers.arxiv_2609_10894.ae_tendsto_cesaro_uniform_coker_ite`.

## Source correspondence

In Nikita Lvov, *A dynamic point of view on universality for random matrices over finite local
rings* (`arXiv:2609.10894v1`): Section 1, Section 1.1, and
Section 2.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix TensorProduct Topology

namespace Papers.arxiv_2609_10894

/-! ### 1. Realizable corner cokernel map and process -/

section RealizableProcess

private noncomputable def matrixCokerSubmatrixEquiv {R : Type*} [CommRing R] {a a' b b' : ℕ}
    (M : Matrix (Fin a) (Fin b) R) (σr : Fin a' ≃ Fin a) (σc : Fin b' ≃ Fin b) :
    matrixCoker (M.submatrix σr σc) ≃ₗ[R] matrixCoker M := by
  let er : (Fin a' → R) ≃ₗ[R] (Fin a → R) := LinearEquiv.funCongrLeft R R σr.symm
  have hmap : (LinearMap.range (M.submatrix σr σc).mulVecLin).map er.toLinearMap =
      LinearMap.range M.mulVecLin := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_range]
    refine ⟨fun ⟨_, ⟨v', h1⟩, h2⟩ ↦ ⟨v' ∘ σc.symm, ?_⟩,
      fun ⟨v, hv⟩ ↦ ⟨(M.submatrix σr σc) *ᵥ (v ∘ σc), ⟨v ∘ σc, rfl⟩, ?_⟩⟩
    · subst h1; subst h2; ext i
      change (M *ᵥ (v' ∘ σc.symm)) i = ((M.submatrix σr σc) *ᵥ v') (σr.symm i)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Function.comp_apply]
      exact (σc.sum_comp fun j ↦ M i j * v' (σc.symm j)).symm.trans
        (Finset.sum_congr rfl fun _ _ ↦ by simp)
    · subst hv; ext i
      change ((M.submatrix σr σc) *ᵥ (v ∘ σc)) (σr.symm i) = (M *ᵥ v) i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Function.comp_apply]
      exact σc.sum_comp fun j ↦ M i j * v j
  exact (matrixCokerEquiv _).trans
    ((Submodule.Quotient.equiv _ _ er hmap).trans (matrixCokerEquiv _).symm)

private lemma cokerDimDiff_add_nonneg_of_eq {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n m u : ℕ} (M : Matrix (Fin n) (Fin m) R) (hm : m = n + u) :
    0 ≤ cokerDimDiff R (matrixCoker M) + (u : ℤ) := by
  rw [← cokerDimDiff_congr R (matrixCokerSubmatrixEquiv M (Equiv.refl _) (finCongr hm.symm))]
  exact cokerDimDiff_add_nonneg_of_matrixCoker (M.submatrix id (finCongr hm.symm))

/-- Package the cokernel isomorphism class of an `n × m` matrix `M` with `m = n + u` as an element
of `RealizableCoker R u`. -/
noncomputable def realizableCokerOfMatrix {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n m u : ℕ} (M : Matrix (Fin n) (Fin m) R) (hm : m = n + u := by first | rfl | omega) :
    RealizableCoker R u :=
  ⟨modClass R (matrixCoker M), by
    rw [cokerDimDiffClass_modClass]; exact cokerDimDiff_add_nonneg_of_eq M hm⟩

/-- Definitional unfolding of `realizableCokerOfMatrix`. -/
theorem realizableCokerOfMatrix_def {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n m u : ℕ} (M : Matrix (Fin n) (Fin m) R) (hm : m = n + u := by first | rfl | omega) :
    realizableCokerOfMatrix M hm = ⟨modClass R (matrixCoker M), by
      rw [cokerDimDiffClass_modClass]; exact cokerDimDiff_add_nonneg_of_eq M hm⟩ := by rfl

/-- Underlying `FinModIsoClass R` value of `realizableCokerOfMatrix M`. -/
@[simp, grind =]
theorem realizableCokerOfMatrix_val {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n m u : ℕ} (M : Matrix (Fin n) (Fin m) R) (hm : m = n + u := by first | rfl | omega) :
    (realizableCokerOfMatrix M hm).1 = modClass R (matrixCoker M) := by rfl

/-- Two matrices with excess `u` have equal `realizableCokerOfMatrix` iff their cokernels are
`R`-linearly isomorphic. -/
theorem realizableCokerOfMatrix_eq_iff {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n₁ m₁ n₂ m₂ u : ℕ} (M₁ : Matrix (Fin n₁) (Fin m₁) R) (M₂ : Matrix (Fin n₂) (Fin m₂) R)
    (hm₁ : m₁ = n₁ + u := by first | rfl | omega)
    (hm₂ : m₂ = n₂ + u := by first | rfl | omega) :
    realizableCokerOfMatrix M₁ hm₁ = realizableCokerOfMatrix M₂ hm₂ ↔
      Nonempty (matrixCoker M₁ ≃ₗ[R] matrixCoker M₂) := by
  rw [Subtype.ext_iff, realizableCokerOfMatrix_val, realizableCokerOfMatrix_val, modClass_eq_iff]

/-- Every `0 × m` matrix (with `m = 0 + u`) has `realizableCokerOfMatrix` equal to
`cokerZero R u`. -/
@[simp] theorem realizableCokerOfMatrix_zero {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {m u : ℕ} (M : Matrix (Fin 0) (Fin m) R) (hm : m = 0 + u := by first | rfl | omega) :
    realizableCokerOfMatrix M hm = cokerZero R u := by
  apply Subtype.ext; rw [realizableCokerOfMatrix_val, cokerZero_val, modClass_eq_iff]
  have : Subsingleton (matrixCoker M) := (matrixCokerEquiv M).toEquiv.subsingleton
  exact ⟨LinearEquiv.ofBijective (0 : matrixCoker M →ₗ[R] (Fin 0 → R))
    ⟨fun x y _ ↦ Subsingleton.elim x y, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩⟩

/-- The corner cokernel process valued in `RealizableCoker R u`. -/
noncomputable def realizableCornerProcess (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u : ℕ) (M : InfMatrix R) (n : ℕ) : RealizableCoker R u :=
  realizableCokerOfMatrix (infCornerMatrix n (n + u) M)

/-- Definitional unfolding of `realizableCornerProcess`. -/
theorem realizableCornerProcess_def (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] (u : ℕ) :
    realizableCornerProcess R u =
      fun M n ↦ realizableCokerOfMatrix (infCornerMatrix n (n + u) M) := by rfl

/-- Pointwise evaluation of `realizableCornerProcess`. -/
@[simp, grind =] theorem realizableCornerProcess_apply (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) (M : InfMatrix R) (n : ℕ) :
    realizableCornerProcess R u M n = realizableCokerOfMatrix (infCornerMatrix n (n + u) M) := by
  rfl

/-- Underlying `FinModIsoClass R` value of `realizableCornerProcess`. -/
@[grind =] theorem realizableCornerProcess_val (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) (M : InfMatrix R) (n : ℕ) :
    (realizableCornerProcess R u M n).1 = cokerCornerProcess R u M n := by
  rw [realizableCornerProcess_apply, realizableCokerOfMatrix_val, cokerCornerProcess_def]

/-- At step `0`, `realizableCornerProcess` is identically `cokerZero R u`. -/
theorem realizableCornerProcess_zero (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u : ℕ) (M : InfMatrix R) : realizableCornerProcess R u M 0 = cokerZero R u := by
  rw [realizableCornerProcess_apply]; exact realizableCokerOfMatrix_zero _

/-- Coordinatewise measurability of `realizableCornerProcess`. -/
@[fun_prop] theorem measurable_realizableCornerProcess_eval (R : Type*) [CommRing R]
    [IsLocalRing R] [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (u n : ℕ) :
    Measurable (fun M : InfMatrix R ↦ realizableCornerProcess R u M n) := by
  have hf : Measurable (fun A : Matrix (Fin n) (Fin (n + u)) R ↦ realizableCokerOfMatrix A) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have heq : (fun M : InfMatrix R ↦ realizableCornerProcess R u M n) =
      (fun A : Matrix (Fin n) (Fin (n + u)) R ↦ realizableCokerOfMatrix A) ∘
        infCornerMatrix n (n + u) := by ext M; simp
  rw [heq]; exact hf.comp (measurable_infCornerMatrix n (n + u))

/-- Path-space measurability of `realizableCornerProcess R u`. -/
@[fun_prop] theorem measurable_realizableCornerProcess (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R] (u : ℕ) :
    Measurable (realizableCornerProcess R u : InfMatrix R → (ℕ → RealizableCoker R u)) :=
  measurable_pi_iff.mpr (measurable_realizableCornerProcess_eval R u)

end RealizableProcess

/-! ### 2. Gaschütz–Nakayama GL-equivalence and representative-independent transition kernel -/

section RepresentativeIndependence

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private noncomputable def finFunTensorEquivLocal (R : Type*) [CommRing R] [IsLocalRing R] (k : ℕ) :
    (IsLocalRing.ResidueField R ⊗[R] (Fin k → R))
      ≃ₗ[IsLocalRing.ResidueField R] (Fin k → IsLocalRing.ResidueField R) :=
  TensorProduct.piScalarRight R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R) (Fin k)

private def splitFinProdEquivLocal (R₀ : Type*) [CommRing R₀] (g n : ℕ) (hgn : g ≤ n) :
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

private theorem exists_linearEquiv_comp_eq_fst_of_surjective (R : Type*) [CommRing R]
    [IsLocalRing R] {m : ℕ} {B : Type*} [AddCommGroup B] [Module R B] [Module.Finite R B]
    {φ : (Fin m → R) →ₗ[R] B} (hφ : Function.Surjective φ)
    {ψ : (Fin (minGenCount R B) → R) →ₗ[R] B} (hψ : Function.Surjective ψ) :
    ∃ eT : ((Fin (minGenCount R B) → R) × (Fin (m - minGenCount R B) → R)) ≃ₗ[R] (Fin m → R),
      ∀ (y : Fin (minGenCount R B) → R) (z : Fin (m - minGenCount R B) → R),
        φ (eT (y, z)) = ψ y := by
  classical
  let k := IsLocalRing.ResidueField R; let g := minGenCount R B
  have hgm : g ≤ m := minGenCount_le_of_surjective R hφ
  choose c hc using fun i : Fin m ↦ hψ (φ (Pi.single i 1))
  let L : (Fin m → R) →ₗ[R] (Fin g → R) := Fintype.linearCombination R c
  have hψL : ψ ∘ₗ L = φ := (Pi.basisFun R (Fin m)).ext fun i ↦ by simp [L, hc i]
  let M := LinearMap.toMatrix' L; let Mbar := M.map (IsLocalRing.residue R)
  have hMbar_surj : Function.Surjective Mbar.mulVecLin := by
    have hfin_eq : Module.finrank k (k ⊗[R] (Fin g → R)) = Module.finrank k (k ⊗[R] B) := by
      rw [(finFunTensorEquivLocal R g).finrank_eq, Module.finrank_fin_fun, ← minGenCount_def]
    have hψ_base_surj : Function.Surjective (ψ.baseChange k) := ψ.lTensor_surjective k hψ
    have hφ_base_surj : Function.Surjective (φ.baseChange k) := φ.lTensor_surjective k hφ
    have hψ_inj :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hψ_base_surj
    have hcomp_base : (ψ.baseChange k) ∘ₗ (L.baseChange k) = φ.baseChange k := by
      rw [← LinearMap.baseChange_comp, hψL]
    have hL_surj : Function.Surjective (L.baseChange k) := fun y ↦ by
      obtain ⟨x, hx⟩ := hφ_base_surj (ψ.baseChange k y)
      exact ⟨x, hψ_inj <| by rw [← LinearMap.comp_apply, hcomp_base]; exact hx⟩
    have hMbar_eq : Mbar.mulVecLin = (finFunTensorEquivLocal R g).toLinearMap ∘ₗ
        (L.baseChange k) ∘ₗ (finFunTensorEquivLocal R m).symm.toLinearMap := by
      apply (Pi.basisFun k (Fin m)).ext; intro i; ext j
      simp only [LinearMap.coe_comp, Function.comp_apply, Pi.basisFun_apply, Matrix.mulVecLin_apply]
      change (Mbar *ᵥ Pi.single i 1) j = (finFunTensorEquivLocal R g)
        ((L.baseChange k) ((finFunTensorEquivLocal R m).symm (Pi.single i 1))) j
      rw [show finFunTensorEquivLocal R m = TensorProduct.piScalarRight R k k (Fin m) from rfl,
        TensorProduct.piScalarRight_symm_single, LinearMap.baseChange_tmul,
        show finFunTensorEquivLocal R g = TensorProduct.piScalarRight R k k (Fin g) from rfl,
        TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
      simp [Mbar, M, Algebra.smul_def, k, IsLocalRing.ResidueField.algebraMap_eq]
    rw [hMbar_eq]
    exact (finFunTensorEquivLocal R g).surjective.comp
      (hL_surj.comp (finFunTensorEquivLocal R m).symm.surjective)
  choose sk hsk using fun j : Fin g ↦ hMbar_surj (Pi.single j 1)
  choose s₀ hs₀ using fun (j : Fin g) (i : Fin m) ↦ IsLocalRing.residue_surjective (sk j i)
  let S₀ := Fintype.linearCombination R s₀; let G := LinearMap.toMatrix' (L ∘ₗ S₀)
  have hGbar : G.map (IsLocalRing.residue R) = 1 := by
    ext r j
    change IsLocalRing.residue R (L (S₀ (Pi.single j 1)) r) = (1 : Matrix (Fin g) (Fin g) k) r j
    have hskj : (Mbar *ᵥ sk j) r = (Pi.single j (1 : k) : Fin g → k) r := congrFun (hsk j) r
    rw [show S₀ (Pi.single j 1) = s₀ j by simp [S₀],
      (LinearMap.toMatrix'_mulVec L (s₀ j)).symm, Matrix.mulVec, dotProduct, map_sum,
      show (∑ x : Fin m, IsLocalRing.residue R (M r x * s₀ j x)) = (Mbar *ᵥ sk j) r from
        Finset.sum_congr rfl fun x _ ↦ by rw [map_mul, hs₀ j x]; rfl,
      hskj, Pi.single_apply, Matrix.one_apply, eq_comm]
  have hG_det : IsUnit G.det := by
    apply isUnit_of_map_unit (IsLocalRing.residue R)
    have hdet : (G.map (IsLocalRing.residue R)).det = IsLocalRing.residue R G.det :=
      (RingHom.map_det (IsLocalRing.residue R) G).symm
    rw [← hdet, hGbar, Matrix.det_one]; exact isUnit_one
  let P := Matrix.GeneralLinearGroup.mk'' G hG_det
  let S : (Fin g → R) →ₗ[R] (Fin m → R) := S₀ ∘ₗ P.inv.mulVecLin
  have hLS : L ∘ₗ S = LinearMap.id := (Pi.basisFun R (Fin g)).ext fun j ↦ by
    change ((L ∘ₗ S₀) (P.inv *ᵥ (Pi.basisFun R (Fin g) j))) = Pi.basisFun R (Fin g) j
    rw [(Matrix.toLin'_toMatrix' (L ∘ₗ S₀)).symm]
    change G *ᵥ (P.inv *ᵥ (Pi.basisFun R (Fin g) j)) = Pi.basisFun R (Fin g) j
    rw [Matrix.mulVec_mulVec, show G = P.val from rfl, P.val_inv, Matrix.one_mulVec]
  have hker_dim : Module.finrank k (LinearMap.ker Mbar.mulVecLin) = m - g := by
    have hrk := Mbar.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hMbar_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrk
    change g + Module.finrank k (LinearMap.ker Mbar.mulVecLin) = m at hrk; omega
  let bKer := Module.finBasisOfFinrankEq k (LinearMap.ker Mbar.mulVecLin) hker_dim
  choose w₀ hw₀ using fun (i : Fin (m - g)) (j : Fin m) ↦
    IsLocalRing.residue_surjective ((bKer i).1 j)
  let w : Fin (m - g) → (Fin m → R) := fun i ↦ w₀ i - S (L (w₀ i))
  have hw_ker : ∀ i, L (w i) = 0 := fun i ↦ by
    dsimp only [w]; rw [map_sub, ← LinearMap.comp_apply L S, hLS, LinearMap.id_apply, sub_self]
  have hw_res : ∀ i j, IsLocalRing.residue R (w i j) = (bKer i).1 j := fun i j ↦ by
    have hL0 : ∀ r, IsLocalRing.residue R (L (w₀ i) r) = 0 := fun r ↦ by
      rw [(LinearMap.toMatrix'_mulVec L (w₀ i)).symm, Matrix.mulVec, dotProduct, map_sum,
        show (∑ x : Fin m, IsLocalRing.residue R (M r x * w₀ i x)) = (Mbar *ᵥ (bKer i).1) r from
          Finset.sum_congr rfl fun x _ ↦ by rw [map_mul, hw₀ i x]; rfl]
      exact congrFun (bKer i).2 r
    have hS0 : IsLocalRing.residue R (S (L (w₀ i)) j) = 0 := by
      rw [(LinearMap.toMatrix'_mulVec S (L (w₀ i))).symm, Matrix.mulVec, dotProduct, map_sum]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [map_mul, hL0 r, mul_zero]
    dsimp only [w]; rw [Pi.sub_apply, map_sub, hw₀ i j, hS0, sub_zero]
  let T := LinearMap.coprod S (Fintype.linearCombination R w)
  let H := LinearMap.toMatrix' (T ∘ₗ (splitFinProdEquivLocal R g m hgm).symm.toLinearMap)
  let Sbar := ((LinearMap.toMatrix' S).map (IsLocalRing.residue R)).mulVecLin
  let Tbar := LinearMap.coprod Sbar (Fintype.linearCombination k fun i ↦ (bKer i).1)
  have hHbar_eq : (H.map (IsLocalRing.residue R)).mulVecLin =
      Tbar ∘ₗ (splitFinProdEquivLocal k g m hgm).symm.toLinearMap := by
    apply (Pi.basisFun k (Fin m)).ext; intro i; ext r
    simp only [LinearMap.coe_comp, Function.comp_apply, Pi.basisFun_apply, Matrix.mulVecLin_apply]
    change (H.map (IsLocalRing.residue R) *ᵥ Pi.single i 1) r =
      Tbar ((splitFinProdEquivLocal k g m hgm).symm (Pi.single i 1)) r
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.map_apply,
      show H r i = T ((splitFinProdEquivLocal R g m hgm).symm (Pi.single i 1)) r from rfl]
    change IsLocalRing.residue R ((S ((splitFinProdEquivLocal R g m hgm).symm (Pi.single i 1)).1 +
        Fintype.linearCombination R w
          ((splitFinProdEquivLocal R g m hgm).symm (Pi.single i 1)).2) r) =
      (Sbar ((splitFinProdEquivLocal k g m hgm).symm (Pi.single i 1)).1 +
        Fintype.linearCombination k (fun j ↦ (bKer j).1)
          ((splitFinProdEquivLocal k g m hgm).symm (Pi.single i 1)).2) r
    rw [Pi.add_apply, Pi.add_apply, map_add]; congr 1
    · rw [(LinearMap.toMatrix'_mulVec S _).symm, Matrix.mulVec, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul]; congr 1; dsimp only [splitFinProdEquivLocal]
        simp [Pi.single_apply, apply_ite (IsLocalRing.residue R)]
    · rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, Finset.sum_apply,
        Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hw_res j r]
        congr 1; dsimp only [splitFinProdEquivLocal]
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
      rw [hHbar_eq]; exact hTbar_inj.comp (splitFinProdEquivLocal k g m hgm).symm.injective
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
    have h1 : H.mulVecLin = T ∘ₗ (splitFinProdEquivLocal R g m hgm).symm.toLinearMap :=
      Matrix.toLin'_toMatrix' _
    rw [show T = H.mulVecLin ∘ₗ (splitFinProdEquivLocal R g m hgm).toLinearMap from by
      rw [h1, LinearMap.comp_assoc]; apply LinearMap.ext; rintro ⟨_, _⟩; simp]
    exact hH_bij.comp (splitFinProdEquivLocal R g m hgm).bijective
  let eT := LinearEquiv.ofBijective T hT_bij
  refine ⟨eT, fun y z ↦ ?_⟩
  have hLw : L (Fintype.linearCombination R w z) = 0 := by
    rw [Fintype.linearCombination_apply R w z, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hw_ker i, smul_zero]
  have hL_T : L (eT (y, z)) = y := by
    change L (S y + Fintype.linearCombination R w z) = y
    rw [map_add, show L (S y) = y from LinearMap.congr_fun hLS y, hLw, add_zero]
  rw [← hψL, LinearMap.comp_apply, hL_T]

private theorem exists_linearEquiv_comp_eq_of_surjective (R : Type*) [CommRing R] [IsLocalRing R]
    {m : ℕ} {B₁ B₂ : Type*} [AddCommGroup B₁] [Module R B₁] [Module.Finite R B₁]
    [AddCommGroup B₂] [Module R B₂] (e : B₁ ≃ₗ[R] B₂)
    {φ₁ : (Fin m → R) →ₗ[R] B₁} (hφ₁ : Function.Surjective φ₁)
    {φ₂ : (Fin m → R) →ₗ[R] B₂} (hφ₂ : Function.Surjective φ₂) :
    ∃ γ : (Fin m → R) ≃ₗ[R] (Fin m → R), φ₂ = e.toLinearMap ∘ₗ φ₁ ∘ₗ γ.toLinearMap := by
  obtain ⟨ψ, hψ⟩ := exists_surjective_fin_fun_of_finite R B₁
  obtain ⟨eT₁, heT₁⟩ := exists_linearEquiv_comp_eq_fst_of_surjective R hφ₁ hψ
  obtain ⟨eT₂, heT₂⟩ := exists_linearEquiv_comp_eq_fst_of_surjective R
    (φ := e.symm.toLinearMap ∘ₗ φ₂) (e.symm.surjective.comp hφ₂) hψ
  refine ⟨eT₂.symm.trans eT₁, LinearMap.ext fun x ↦ ?_⟩
  let p := eT₂.symm x
  have h1 : φ₁ (eT₁ (p.1, p.2)) = ψ p.1 := heT₁ p.1 p.2
  have h2 : e.symm (φ₂ x) = ψ p.1 := by simpa [p] using heT₂ p.1 p.2
  change φ₂ x = e (φ₁ (eT₁ (p.1, p.2))); rw [h1, ← h2, e.apply_symm_apply]

private noncomputable def glOfLinearEquiv {R : Type*} [CommRing R] {k : ℕ}
    (θ : (Fin k → R) ≃ₗ[R] (Fin k → R)) : Matrix.GeneralLinearGroup (Fin k) R where
  val := LinearMap.toMatrix' θ.toLinearMap
  inv := LinearMap.toMatrix' θ.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_mul,
      show θ.toLinearMap * θ.symm.toLinearMap = 1 from LinearMap.ext θ.apply_symm_apply,
      LinearMap.toMatrix'_one]
  inv_val := by
    rw [← LinearMap.toMatrix'_mul,
      show θ.symm.toLinearMap * θ.toLinearMap = 1 from LinearMap.ext θ.symm_apply_apply,
      LinearMap.toMatrix'_one]

/-- **Gaschütz–Nakayama matrix equivalence**: over a finite commutative local ring `R`, if two
`n × m` matrices have isomorphic cokernels, then they lie in the same `GL_n(R) × GL_m(R)`
two-sided multiplication orbit. -/
theorem exists_gl_mul_eq_of_matrixCoker_equiv {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n m : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin m) R}
    (h : Nonempty (matrixCoker M₁ ≃ₗ[R] matrixCoker M₂)) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin n) R) (Q : Matrix.GeneralLinearGroup (Fin m) R),
      M₂ = P.val * M₁ * Q.val := by
  obtain ⟨e⟩ := h
  let K₁ := LinearMap.range M₁.mulVecLin; let K₂ := LinearMap.range M₂.mulVecLin
  let π₁ : (Fin n → R) →ₗ[R] matrixCoker M₁ := (matrixCokerEquiv M₁).symm.toLinearMap ∘ₗ K₁.mkQ
  let π₂ : (Fin n → R) →ₗ[R] matrixCoker M₂ := (matrixCokerEquiv M₂).symm.toLinearMap ∘ₗ K₂.mkQ
  obtain ⟨γ, hγ⟩ := exists_linearEquiv_comp_eq_of_surjective R e (φ₁ := π₁) (φ₂ := π₂)
    ((matrixCokerEquiv M₁).symm.surjective.comp (Submodule.mkQ_surjective K₁))
    ((matrixCokerEquiv M₂).symm.surjective.comp (Submodule.mkQ_surjective K₂))
  let α : (Fin n → R) ≃ₗ[R] (Fin n → R) := γ.symm
  have hπα : ∀ y : Fin n → R, π₂ (α y) = e (π₁ y) := fun y ↦ by
    simpa [α] using LinearMap.congr_fun hγ (α y)
  have hker : ∀ y : Fin n → R, y ∈ K₁ ↔ α y ∈ K₂ := fun y ↦ by
    have hk₁ : y ∈ K₁ ↔ π₁ y = 0 := by simp [π₁, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hk₂ : α y ∈ K₂ ↔ π₂ (α y) = 0 := by
      simp [π₂, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [hk₁, hk₂, hπα, map_eq_zero_iff e e.injective]
  let eK : K₁ ≃ₗ[R] K₂ :=
    { toFun := fun x ↦ ⟨α x.1, (hker x.1).mp x.2⟩
      invFun := fun z ↦ ⟨α.symm z.1, (hker (α.symm z.1)).mpr (by simp [z.2])⟩
      left_inv := fun x ↦ Subtype.ext (α.left_inv x.1)
      right_inv := fun z ↦ Subtype.ext (α.right_inv z.1)
      map_add' := fun x y ↦ Subtype.ext (α.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (α.map_smul r x.1) }
  have : Finite K₁ := Subtype.finite
  obtain ⟨β, hβ⟩ := exists_linearEquiv_comp_eq_of_surjective R eK
    (φ₁ := M₁.mulVecLin.codRestrict K₁ (LinearMap.mem_range_self _))
    (φ₂ := M₂.mulVecLin.codRestrict K₂ (LinearMap.mem_range_self _))
    (fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩) (fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩)
  let P := glOfLinearEquiv α; let Q := glOfLinearEquiv β
  refine ⟨P, Q, ?_⟩; ext i j
  have hmul : (P.val * M₁ * Q.val) *ᵥ Pi.single j 1 = M₂ *ᵥ Pi.single j 1 := by
    have hv := congrArg Subtype.val (LinearMap.congr_fun hβ (Pi.single j 1))
    change M₂ *ᵥ Pi.single j 1 = α (M₁ *ᵥ β (Pi.single j 1)) at hv
    dsimp only [P, Q, glOfLinearEquiv]
    rw [hv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec β.toLinearMap, LinearMap.toMatrix'_mulVec α.toLinearMap]
    rfl
  simpa [Matrix.mulVec_single] using (congrFun hmul i).symm

private lemma borderMat_zero_zero_one_mul {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (M : Matrix (Fin n) (Fin m) R)
    (v : Fin n → R) (w : Fin m → R) (d : R) :
    borderMat A 0 0 1 * borderMat M v w d = borderMat (A * M) (A *ᵥ v) w d := by
  ext r c
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c <;>
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma mul_borderMat_zero_zero_one {R : Type*} [CommRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (v : Fin n → R) (w : Fin m → R) (d : R)
    (B : Matrix (Fin m) (Fin m) R) :
    borderMat M v w d * borderMat B 0 0 1 = borderMat (M * B) v (B.transpose *ᵥ w) d := by
  ext r c
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c <;>
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] <;>
    simp [Matrix.mulVec, dotProduct, mul_comm, Matrix.mul_apply]

private lemma borderMat_one_zero_zero_one {R : Type*} [CommRing R] {k : ℕ} :
    borderMat (1 : Matrix (Fin k) (Fin k) R) 0 0 1 = 1 := by
  ext r c; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
  · simp
  · simp [(Fin.castSucc_ne_last j).symm]
  · simp [Fin.castSucc_ne_last i]
  · simp [Matrix.one_apply]

private def liftGL {R : Type*} [CommRing R] {k : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin k) R) : Matrix.GeneralLinearGroup (Fin (k + 1)) R where
  val := borderMat P.val 0 0 1
  inv := borderMat P.inv 0 0 1
  val_inv := by
    rw [borderMat_zero_zero_one_mul, P.val_inv, Matrix.mulVec_zero, borderMat_one_zero_zero_one]
  inv_val := by
    rw [borderMat_zero_zero_one_mul, P.inv_val, Matrix.mulVec_zero, borderMat_one_zero_zero_one]

private noncomputable def matrixCokerBorderOneEquiv {R : Type*} [CommRing R] {a b : ℕ}
    (N : Matrix (Fin a) (Fin b) R) : matrixCoker (borderMat N 0 0 1) ≃ₗ[R] matrixCoker N := by
  let initLin : (Fin (a + 1) → R) →ₗ[R] (Fin a → R) :=
    { toFun := Fin.init, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π : (Fin (a + 1) → R) →ₗ[R] matrixCoker N :=
    (matrixCokerEquiv N).symm.toLinearMap ∘ₗ (LinearMap.range N.mulVecLin).mkQ ∘ₗ initLin
  have hπ_surj : Function.Surjective π := fun q ↦ by
    obtain ⟨y, hy⟩ := ((matrixCokerEquiv N).symm.surjective.comp (Submodule.mkQ_surjective _)) q
    let v0 : Fin (a + 1) → R := Fin.snoc y 0; refine ⟨v0, ?_⟩
    change (matrixCokerEquiv N).symm ((LinearMap.range N.mulVecLin).mkQ (Fin.init v0)) = q
    rwa [show Fin.init v0 = y by ext i; simp [v0, Fin.init]]
  have hker : LinearMap.ker π = LinearMap.range (borderMat N 0 0 1).mulVecLin := by
    ext x
    have hx_iff : x ∈ LinearMap.ker π ↔ Fin.init x ∈ LinearMap.range N.mulVecLin := by
      change (matrixCokerEquiv N).symm ((LinearMap.range N.mulVecLin).mkQ (Fin.init x)) = 0 ↔ _
      rw [map_eq_zero_iff _ (matrixCokerEquiv N).symm.injective, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
    rw [hx_iff, LinearMap.mem_range, LinearMap.mem_range]
    refine ⟨fun ⟨z₀, hz₀⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨Fin.init z, ?_⟩⟩
    · let z1 : Fin (b + 1) → R := Fin.snoc z₀ (x (Fin.last a))
      refine ⟨z1, funext fun r ↦ Fin.lastCases ?_ (fun i ↦ ?_) r⟩
      · change (borderMat N 0 0 1 *ᵥ z1) (Fin.last a) = x (Fin.last a)
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]; simp [z1]
      · change (borderMat N 0 0 1 *ᵥ z1) i.castSucc = x i.castSucc
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        simpa [z1, Matrix.mulVec, dotProduct, Fin.init] using congrFun hz₀ i
    · subst hz; ext i; change (N *ᵥ Fin.init z) i = (borderMat N 0 0 1 *ᵥ z) i.castSucc
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_castSucc]
      simp [Fin.init]
  exact (matrixCokerEquiv _).trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hπ_surj))

private lemma uniformFinMeasure_map_fst_equiv {α G H : Type*} [Fintype α] [Fintype G] [Finite H]
    [Nonempty H] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace G] [MeasurableSingletonClass G] (e : α ≃ G × H) :
    (uniformFinMeasure α).map (Prod.fst ∘ e) = uniformFinMeasure G := by
  let _ : Fintype H := Fintype.ofFinite H
  let _ : MeasurableSpace H := ⊤; let _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have he : Measurable e := fun s _ ↦ (Set.toFinite (e ⁻¹' s)).measurableSet
  rw [← Measure.map_map measurable_fst he, uniformFinMeasure_map_equiv e]
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton y), uniformFinMeasure_singleton,
    show (Prod.fst ⁻¹' {y} : Set (G × H)) = {y} ×ˢ Set.univ by ext ⟨a, b⟩; simp,
    uniformFinMeasure_apply (MeasurableSet.singleton y |>.prod MeasurableSet.univ),
    Set.encard_prod, Set.encard_singleton, one_mul, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card G : ℝ≥0∞)]
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ENNReal.mul_inv (Or.inl hH) (Or.inl (ENNReal.natCast_ne_top _)), mul_right_comm,
    ENNReal.inv_mul_cancel hH (ENNReal.natCast_ne_top _), one_mul]

private noncomputable def matrixBorderLaw {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n m : ℕ} (u : ℕ) (M : Matrix (Fin n) (Fin m) R) (hm : m = n + u) :
    Measure (RealizableCoker R u) :=
  let _ : Fintype R := Fintype.ofFinite R
  let _ : MeasurableSpace ((Fin n → R) × (Fin m → R) × R) := ⊤
  (uniformFinMeasure ((Fin n → R) × (Fin m → R) × R)).map fun b ↦
    realizableCokerOfMatrix (u := u) (borderMat M b.1 b.2.1 b.2.2) (by omega)

private lemma isProbabilityMeasure_matrixBorderLaw {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] {n m : ℕ} (u : ℕ) (M : Matrix (Fin n) (Fin m) R) (hm : m = n + u) :
    IsProbabilityMeasure (matrixBorderLaw u M hm) := by
  dsimp only [matrixBorderLaw]; let _ : Fintype R := Fintype.ofFinite R
  let _ : MeasurableSpace ((Fin n → R) × (Fin m → R) × R) := ⊤
  let _ : MeasurableSingletonClass ((Fin n → R) × (Fin m → R) × R) := ⟨fun _ ↦ trivial⟩
  exact isProb_map fun _ _ ↦ trivial

private lemma matrixBorderLaw_eq_uniformFinMeasure_map {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] {n m u : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (hm : m = n + u) :
    matrixBorderLaw u M hm = (uniformFinMeasure ((Fin n → R) × (Fin m → R) × R)).map
      (fun b ↦ realizableCokerOfMatrix (u := u) (borderMat M b.1 b.2.1 b.2.2) (by omega)) := by
  have : IsProbabilityMeasure (matrixBorderLaw u M hm) :=
    isProbabilityMeasure_matrixBorderLaw u M hm
  let B := (Fin n → R) × (Fin m → R) × R
  let f : B → RealizableCoker R u :=
    fun b ↦ realizableCokerOfMatrix (u := u) (borderMat M b.1 b.2.1 b.2.2) (by omega)
  have hf : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply hf (measurableSet_singleton y),
    uniformFinMeasure_apply ((Set.toFinite (f ⁻¹' {y})).measurableSet), ← Nat.card_eq_fintype_card]
  dsimp only [matrixBorderLaw]; let _ : Fintype R := Fintype.ofFinite R
  rw [@Measure.map_apply B _ (⊤ : MeasurableSpace B) _ _ f (fun _ _ ↦ trivial) {y}
      (measurableSet_singleton y),
    @uniformFinMeasure_apply B _ (⊤ : MeasurableSpace B) (f ⁻¹' {y}) trivial,
    ← @Nat.card_eq_fintype_card B _]

private lemma matrixBorderLaw_gl_mul {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n m u : ℕ} (M : Matrix (Fin n) (Fin m) R) (hm : m = n + u)
    (P : Matrix.GeneralLinearGroup (Fin n) R) (Q : Matrix.GeneralLinearGroup (Fin m) R) :
    matrixBorderLaw u (P.val * M * Q.val) hm = matrixBorderLaw u M hm := by
  dsimp only [matrixBorderLaw]
  let _ : Fintype R := Fintype.ofFinite R
  let _ : MeasurableSpace ((Fin n → R) × (Fin m → R) × R) := ⊤
  let _ : MeasurableSingletonClass ((Fin n → R) × (Fin m → R) × R) := ⟨fun _ ↦ trivial⟩
  let ePQ : ((Fin n → R) × (Fin m → R) × R) ≃ ((Fin n → R) × (Fin m → R) × R) :=
    { toFun := fun b ↦ (P.val *ᵥ b.1, Q.val.transpose *ᵥ b.2.1, b.2.2)
      invFun := fun b ↦ (P.inv *ᵥ b.1, Q.inv.transpose *ᵥ b.2.1, b.2.2)
      left_inv := fun ⟨v, w, d⟩ ↦ Prod.ext
        (by dsimp only; rw [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec])
        (Prod.ext (by dsimp only; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Q.val_inv,
          Matrix.transpose_one, Matrix.one_mulVec]) rfl)
      right_inv := fun ⟨v, w, d⟩ ↦ Prod.ext
        (by dsimp only; rw [Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec])
        (Prod.ext (by dsimp only; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Q.inv_val,
          Matrix.transpose_one, Matrix.one_mulVec]) rfl) }
  have hePQ : Measurable ePQ := fun _ _ ↦ trivial
  have hg : Measurable (fun b : (Fin n → R) × (Fin m → R) × R ↦
      realizableCokerOfMatrix (u := u) (borderMat (P.val * M * Q.val) b.1 b.2.1 b.2.2)
        (by omega)) := fun _ _ ↦ trivial
  conv_lhs => rw [← uniformFinMeasure_map_equiv ePQ, Measure.map_map hg hePQ]
  congr 1; funext ⟨v, w, d⟩; dsimp [ePQ]; rw [realizableCokerOfMatrix_eq_iff]
  have hmul : (liftGL P).val * borderMat M v w d * (liftGL Q).val =
      borderMat (P.val * M * Q.val) (P.val *ᵥ v) (Q.val.transpose *ᵥ w) d := by
    change borderMat P.val 0 0 1 * borderMat M v w d * borderMat Q.val 0 0 1 = _
    rw [borderMat_zero_zero_one_mul, mul_borderMat_zero_zero_one]
  rw [← hmul]; exact matrixCoker_mul_equiv (liftGL P) (liftGL Q) (borderMat M v w d)

private lemma borderMat_borderOne_snoc_coker_equiv {R : Type*} [CommRing R] [Finite R]
    {n m : ℕ} (N : Matrix (Fin n) (Fin m) R) (v : Fin n → R) (v_last : R)
    (w : Fin m → R) (w_last : R) (d : R) :
    modClass R (matrixCoker (borderMat (borderMat N 0 0 1) (Fin.snoc v v_last)
        (Fin.snoc w w_last) d)) =
      modClass R (matrixCoker (borderMat N v w (d - w_last * v_last))) := by
  classical
  let N' := borderMat N 0 0 1
  let V : Fin (n + 1) → R := Fin.snoc v v_last; let W : Fin (m + 1) → R := Fin.snoc w w_last
  let α : Fin (n + 1) → R := Pi.single (Fin.last n) (-w_last)
  let β : Fin (m + 1) → R := Pi.single (Fin.last m) (-v_last)
  have hNβ : N' *ᵥ β = Fin.snoc (0 : Fin n → R) (-v_last) := by
    ext r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> simp [N', β, Matrix.mulVec_single]
  have hV : V + N' *ᵥ β = Fin.snoc v (0 : R) := by
    rw [hNβ]; ext r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> simp [V]
  have hNα : N'.transpose *ᵥ α = Fin.snoc (0 : Fin m → R) (-w_last) := by
    ext c; refine Fin.lastCases ?_ (fun j ↦ ?_) c <;> simp [N', α, Matrix.mulVec_single]
  have hW : W + N'.transpose *ᵥ α = Fin.snoc w (0 : R) := by
    rw [hNα]; ext c; refine Fin.lastCases ?_ (fun j ↦ ?_) c <;> simp [W]
  have hd : d + dotProduct α V + dotProduct W β + dotProduct α (N' *ᵥ β) =
      d - w_last * v_last := by
    have hd1 : dotProduct α V = (-w_last) * v_last := by simp [α, V, dotProduct, Pi.single_apply]
    have hd2 : dotProduct W β = w_last * (-v_last) := by simp [W, β, dotProduct, Pi.single_apply]
    have hd3 : dotProduct α (N' *ᵥ β) = (-w_last) * (-v_last) := by
      rw [hNβ]; simp [α, dotProduct, Pi.single_apply]
    rw [hd1, hd2, hd3]; ring
  have hact := unitriangularAction_borderElim_borderMat N' V α W β d; rw [hV, hW, hd] at hact
  have horb := unitriangularOrbitMap_action
    (isUpperUnitriangular_borderElimMat α) (isUpperUnitriangular_borderElimMat β)
    (borderMat N' V W d)
  rw [hact] at horb
  have hmod1 := cornerMatrix_modClass_invariant_of_unitriangularOrbit horb.symm
    (n + 2) le_rfl (m + 2) le_rfl
  have hcorner : ∀ X : Matrix (Fin (n + 2)) (Fin (m + 2)) R,
      cornerMatrix X (n + 2) (m + 2) le_rfl le_rfl = X := fun X ↦ by ext r c; simp
  rw [hcorner, hcorner] at hmod1; rw [hmod1]
  set d' := d - w_last * v_last
  let σr : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))
  let σc : Equiv.Perm (Fin (m + 2)) := Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))
  have hswap : borderMat N' (Fin.snoc v (0 : R)) (Fin.snoc w (0 : R)) d' =
      (borderMat (borderMat N v w d') 0 0 1).submatrix σr σc := by
    have hsr_last : σr (Fin.last (n + 1)) = (Fin.last n).castSucc := Equiv.swap_apply_right _ _
    have hsr_mid : σr (Fin.last n).castSucc = Fin.last (n + 1) := Equiv.swap_apply_left _ _
    have hsr_in : ∀ i : Fin n, σr i.castSucc.castSucc = i.castSucc.castSucc := fun i ↦
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.not.mpr (Fin.castSucc_lt_last i).ne)
        (Fin.castSucc_ne_last _)
    have hsc_last : σc (Fin.last (m + 1)) = (Fin.last m).castSucc := Equiv.swap_apply_right _ _
    have hsc_mid : σc (Fin.last m).castSucc = Fin.last (m + 1) := Equiv.swap_apply_left _ _
    have hsc_in : ∀ j : Fin m, σc j.castSucc.castSucc = j.castSucc.castSucc := fun j ↦
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.not.mpr (Fin.castSucc_lt_last j).ne)
        (Fin.castSucc_ne_last _)
    ext r c
    refine Fin.lastCases ?_ (fun r' ↦ Fin.lastCases ?_ (fun i ↦ ?_) r') r <;>
      refine Fin.lastCases ?_ (fun c' ↦ Fin.lastCases ?_ (fun j ↦ ?_) c') c <;>
      simp [N', hsr_last, hsr_mid, hsr_in, hsc_last, hsc_mid, hsc_in]
  rw [hswap, modClass_eq_iff]
  exact ⟨(matrixCokerSubmatrixEquiv _ σr σc).trans (matrixCokerBorderOneEquiv _)⟩

private lemma matrixBorderLaw_borderOne {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n m u : ℕ} (M : Matrix (Fin n) (Fin m) R) (hm : m = n + u) :
    matrixBorderLaw u (borderMat M 0 0 1) (by omega) = matrixBorderLaw u M hm := by
  dsimp only [matrixBorderLaw]
  let _ : Fintype R := Fintype.ofFinite R
  let _ : MeasurableSpace ((Fin (n + 1) → R) × (Fin (m + 1) → R) × R) := ⊤
  let _ : MeasurableSpace ((Fin n → R) × (Fin m → R) × R) := ⊤
  let _ : MeasurableSingletonClass ((Fin (n + 1) → R) × (Fin (m + 1) → R) × R) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass ((Fin n → R) × (Fin m → R) × R) := ⟨fun _ ↦ trivial⟩
  let ePad : ((Fin (n + 1) → R) × (Fin (m + 1) → R) × R) ≃
      ((Fin n → R) × (Fin m → R) × R) × (R × R) :=
    { toFun := fun ⟨V, W, d⟩ ↦
        ((Fin.init V, Fin.init W, d - W (Fin.last m) * V (Fin.last n)),
          (V (Fin.last n), W (Fin.last m)))
      invFun := fun ⟨⟨v, w, d'⟩, ⟨vl, wl⟩⟩ ↦ (Fin.snoc v vl, Fin.snoc w wl, d' + wl * vl)
      left_inv := fun ⟨V, W, d⟩ ↦ Prod.ext (Fin.snoc_init_self V)
        (Prod.ext (Fin.snoc_init_self W) (sub_add_cancel d _))
      right_inv := fun ⟨⟨v, w, d'⟩, ⟨vl, wl⟩⟩ ↦ Prod.ext
        (Prod.ext (by simp) (Prod.ext (by simp) (by simp))) (Prod.ext (by simp) (by simp)) }
  have hg₀ : Measurable (fun b : (Fin n → R) × (Fin m → R) × R ↦
      realizableCokerOfMatrix (u := u) (borderMat M b.1 b.2.1 b.2.2) (by omega)) :=
    fun _ _ ↦ trivial
  have hproj : Measurable (Prod.fst ∘ ePad) := fun _ _ ↦ trivial
  rw [← uniformFinMeasure_map_fst_equiv ePad, Measure.map_map hg₀ hproj]
  congr 1; funext ⟨V, W, d⟩; apply Subtype.ext
  rw [Function.comp_apply, realizableCokerOfMatrix_val, realizableCokerOfMatrix_val]
  have hVW : borderMat (borderMat M 0 0 1) V W d =
      borderMat (borderMat M 0 0 1) (Fin.snoc (Fin.init V) (V (Fin.last n)))
        (Fin.snoc (Fin.init W) (W (Fin.last m))) d := by
    rw [Fin.snoc_init_self, Fin.snoc_init_self]
  rw [hVW]
  exact borderMat_borderOne_snoc_coker_equiv M (Fin.init V) (V (Fin.last n))
    (Fin.init W) (W (Fin.last m)) d

private lemma matrixBorderLaw_submatrix {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n n' m m' u : ℕ} (M : Matrix (Fin n) (Fin m) R) (σr : Fin n' ≃ Fin n)
    (σc : Fin m' ≃ Fin m) (hm : m = n + u) (hm' : m' = n' + u) :
    matrixBorderLaw u (M.submatrix σr σc) hm' = matrixBorderLaw u M hm := by
  dsimp only [matrixBorderLaw]
  let _ : Fintype R := Fintype.ofFinite R
  let _ : MeasurableSpace ((Fin n' → R) × (Fin m' → R) × R) := ⊤
  let _ : MeasurableSpace ((Fin n → R) × (Fin m → R) × R) := ⊤
  let _ : MeasurableSingletonClass ((Fin n' → R) × (Fin m' → R) × R) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass ((Fin n → R) × (Fin m → R) × R) := ⟨fun _ ↦ trivial⟩
  let eB : ((Fin n → R) × (Fin m → R) × R) ≃ ((Fin n' → R) × (Fin m' → R) × R) :=
    { toFun := fun ⟨v, w, d⟩ ↦ (v ∘ σr, w ∘ σc, d)
      invFun := fun ⟨v', w', d⟩ ↦ (v' ∘ σr.symm, w' ∘ σc.symm, d)
      left_inv := fun ⟨v, w, d⟩ ↦ Prod.ext (by ext i; simp) (Prod.ext (by ext j; simp) rfl)
      right_inv := fun ⟨v', w', d⟩ ↦ Prod.ext (by ext i; simp) (Prod.ext (by ext j; simp) rfl) }
  have heB : Measurable eB := fun _ _ ↦ trivial
  have hg' : Measurable (fun b : (Fin n' → R) × (Fin m' → R) × R ↦
      realizableCokerOfMatrix (u := u) (borderMat (M.submatrix σr σc) b.1 b.2.1 b.2.2)
        (by omega)) := fun _ _ ↦ trivial
  conv_lhs => rw [← uniformFinMeasure_map_equiv eB, Measure.map_map hg' heB]
  congr 1; funext ⟨v, w, d⟩; dsimp [eB]; rw [realizableCokerOfMatrix_eq_iff]
  let σr1 : Fin (n' + 1) ≃ Fin (n + 1) :=
    { toFun := Fin.lastCases (Fin.last n) (fun i ↦ (σr i).castSucc)
      invFun := Fin.lastCases (Fin.last n') (fun i ↦ (σr.symm i).castSucc)
      left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
      right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
  let σc1 : Fin (m' + 1) ≃ Fin (m + 1) :=
    { toFun := Fin.lastCases (Fin.last m) (fun j ↦ (σc j).castSucc)
      invFun := Fin.lastCases (Fin.last m') (fun j ↦ (σc.symm j).castSucc)
      left_inv := Fin.lastCases (by simp) (fun j ↦ by simp)
      right_inv := Fin.lastCases (by simp) (fun j ↦ by simp) }
  have hsub : borderMat (M.submatrix σr σc) (v ∘ σr) (w ∘ σc) d =
      (borderMat M v w d).submatrix σr1 σc1 := by
    ext r c
    refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c <;>
      simp [σr1, σc1]
  rw [hsub]; exact ⟨matrixCokerSubmatrixEquiv (borderMat M v w d) σr1 σc1⟩

private def padDiagIter {R : Type*} [Zero R] [One R] :
    ∀ (k : ℕ) {n m : ℕ}, Matrix (Fin n) (Fin m) R → Matrix (Fin (n + k)) (Fin (m + k)) R
  | 0, _, _, M => M
  | k + 1, _, _, M => borderMat (padDiagIter k M) 0 0 1

private lemma matrixCoker_padDiagIter_equiv {R : Type*} [CommRing R] (k : ℕ) {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) :
    Nonempty (matrixCoker (padDiagIter k M) ≃ₗ[R] matrixCoker M) := by
  induction k with
  | zero => exact ⟨LinearEquiv.refl R _⟩
  | succ k ih => obtain ⟨e⟩ := ih; exact ⟨(matrixCokerBorderOneEquiv (padDiagIter k M)).trans e⟩

private lemma matrixBorderLaw_padDiagIter {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    (k : ℕ) {n m u : ℕ} (M : Matrix (Fin n) (Fin m) R) (hm : m = n + u) :
    matrixBorderLaw u (padDiagIter k M) (by omega) = matrixBorderLaw u M hm := by
  induction k with
  | zero => rfl
  | succ k ih => rw [padDiagIter, matrixBorderLaw_borderOne (padDiagIter k M) (by omega), ih]

private lemma matrixBorderLaw_congr {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n₁ m₁ n₂ m₂ u : ℕ} (M₁ : Matrix (Fin n₁) (Fin m₁) R) (hm₁ : m₁ = n₁ + u)
    (M₂ : Matrix (Fin n₂) (Fin m₂) R) (hm₂ : m₂ = n₂ + u)
    (h : Nonempty (matrixCoker M₁ ≃ₗ[R] matrixCoker M₂)) :
    matrixBorderLaw u M₁ hm₁ = matrixBorderLaw u M₂ hm₂ := by
  let N := max n₁ n₂
  let M₁' := (padDiagIter (N - n₁) M₁).submatrix
    (finCongr (by omega : N = n₁ + (N - n₁))) (finCongr (by omega : N + u = m₁ + (N - n₁)))
  let M₂' := (padDiagIter (N - n₂) M₂).submatrix
    (finCongr (by omega : N = n₂ + (N - n₂))) (finCongr (by omega : N + u = m₂ + (N - n₂)))
  have hlaw₁ : matrixBorderLaw u M₁' rfl = matrixBorderLaw u M₁ hm₁ := by
    rw [matrixBorderLaw_submatrix _ _ _ (by omega) rfl, matrixBorderLaw_padDiagIter]
  have hlaw₂ : matrixBorderLaw u M₂' rfl = matrixBorderLaw u M₂ hm₂ := by
    rw [matrixBorderLaw_submatrix _ _ _ (by omega) rfl, matrixBorderLaw_padDiagIter]
  obtain ⟨e₁⟩ := matrixCoker_padDiagIter_equiv (N - n₁) M₁
  obtain ⟨e₂⟩ := matrixCoker_padDiagIter_equiv (N - n₂) M₂; obtain ⟨e₁₂⟩ := h
  obtain ⟨P, Q, hPQ⟩ := exists_gl_mul_eq_of_matrixCoker_equiv (M₁ := M₁') (M₂ := M₂')
    ⟨(matrixCokerSubmatrixEquiv _ _ _).trans
      (e₁.trans (e₁₂.trans (e₂.symm.trans (matrixCokerSubmatrixEquiv _ _ _).symm)))⟩
  rw [← hlaw₁, ← hlaw₂, hPQ, matrixBorderLaw_gl_mul]

/-- The uniform cokernel transition kernel $\Delta_u$ on `RealizableCoker R u`. -/
noncomputable def cokerTransitionKernel (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u : ℕ) : Kernel (RealizableCoker R u) (RealizableCoker R u) where
  toFun c := matrixBorderLaw u
    (Classical.choose (exists_matrixCoker_eq_of_realizableCoker R c)) rfl
  measurable' := fun s _ ↦ (Set.to_countable ((fun c : RealizableCoker R u ↦
    matrixBorderLaw u (Classical.choose (exists_matrixCoker_eq_of_realizableCoker R c)) rfl) ⁻¹'
      s)).measurableSet

/-- `cokerTransitionKernel R u` is a Markov kernel. -/
instance instIsMarkovKernelCokerTransitionKernel (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) : IsMarkovKernel (cokerTransitionKernel R u) where
  isProbabilityMeasure _ := isProbabilityMeasure_matrixBorderLaw u _ rfl

/-- **Matrix-representative independence of $\Delta_u$**: for **every** `n : ℕ` and **every**
`M : Matrix (Fin n) (Fin (n + u)) R`, evaluating `cokerTransitionKernel R u` at
`realizableCokerOfMatrix M` coincides with the uniform border cokernel pushforward of `M`. -/
theorem cokerTransitionKernel_eq_of_matrix {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] {n u : ℕ}
    (M : Matrix (Fin n) (Fin (n + u)) R) :
    cokerTransitionKernel R u (realizableCokerOfMatrix M) =
      (uniformFinMeasure ((Fin n → R) × (Fin (n + u) → R) × R)).map
        (fun b ↦ realizableCokerOfMatrix (borderMat M b.1 b.2.1 b.2.2)) := by
  let c := realizableCokerOfMatrix M
  let M₀ := Classical.choose (exists_matrixCoker_eq_of_realizableCoker R c)
  have hM₀ : modClass R (matrixCoker M₀) = modClass R (matrixCoker M) :=
    Classical.choose_spec (exists_matrixCoker_eq_of_realizableCoker R c)
  change matrixBorderLaw u M₀ rfl = _
  rw [matrixBorderLaw_congr M₀ rfl M rfl ((modClass_eq_iff R).mp hM₀),
    matrixBorderLaw_eq_uniformFinMeasure_map M rfl]

/-- Extension of the transition kernel $\Delta_u$ to all of `FinModIsoClass R`, acting via
`cokerTransitionKernel R u` on `RealizableCoker R u` and as `Measure.dirac` outside. -/
noncomputable def cokerTransitionKernelClass (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u : ℕ) : Kernel (FinModIsoClass R) (FinModIsoClass R) where
  toFun c := @dite _ (0 ≤ cokerDimDiffClass R c + (u : ℤ)) (Classical.propDecidable _)
    (fun hc ↦ (cokerTransitionKernel R u ⟨c, hc⟩).map Subtype.val) (fun _ ↦ Measure.dirac c)
  measurable' := fun _ _ ↦ trivial

/-- `cokerTransitionKernelClass R u` is a Markov kernel. -/
instance instIsMarkovKernelCokerTransitionKernelClass (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) : IsMarkovKernel (cokerTransitionKernelClass R u) where
  isProbabilityMeasure c := by
    change IsProbabilityMeasure (@dite _ (0 ≤ cokerDimDiffClass R c + (u : ℤ))
      (Classical.propDecidable _) (fun hc ↦ (cokerTransitionKernel R u ⟨c, hc⟩).map Subtype.val)
      (fun _ ↦ Measure.dirac c))
    split_ifs with hc; exacts [isProb_map measurable_subtype_coe, inferInstance]

/-- Intertwining of `cokerTransitionKernel R u` and `cokerTransitionKernelClass R u` along
`Subtype.val : RealizableCoker R u → FinModIsoClass R`. -/
@[simp]
theorem cokerTransitionKernel_map_val (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u : ℕ) (c : RealizableCoker R u) :
    (cokerTransitionKernel R u c).map Subtype.val = cokerTransitionKernelClass R u c.1 := by
  change _ = @dite _ (0 ≤ cokerDimDiffClass R c.1 + (u : ℤ)) (Classical.propDecidable _)
    (fun hc ↦ (cokerTransitionKernel R u ⟨c.1, hc⟩).map Subtype.val) (fun _ ↦ Measure.dirac c.1)
  split_ifs with hc; exacts [rfl, absurd c.2 hc]

/-- Evaluation of `cokerTransitionKernelClass R u` on a non-realizable module class. -/
theorem cokerTransitionKernelClass_apply_of_lt (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u : ℕ) {c : FinModIsoClass R} (hc : cokerDimDiffClass R c + (u : ℤ) < 0) :
    cokerTransitionKernelClass R u c = Measure.dirac c := by
  change @dite _ (0 ≤ cokerDimDiffClass R c + (u : ℤ)) (Classical.propDecidable _)
    (fun h ↦ (cokerTransitionKernel R u ⟨c, h⟩).map Subtype.val) (fun _ ↦ Measure.dirac c) = _
  split_ifs with h; exacts [absurd h hc.not_ge, rfl]

end RepresentativeIndependence

/-! ### 3. Exact Markov property of the uniform corner process -/

section UniformMarkovPathLaw

private noncomputable def prefRealizableOfMatrix {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] (n u : ℕ) (A : Matrix (Fin n) (Fin (n + u)) R) :
    Fin (n + 1) → RealizableCoker R u := fun i ↦
  realizableCokerOfMatrix (u := u) (cornerMatrix A i.1 (i.1 + u) (Nat.le_of_lt_succ i.2)
    (Nat.add_le_add_right (Nat.le_of_lt_succ i.2) u)) rfl

private lemma prefRealizableOfMatrix_last {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    (n u : ℕ) (A : Matrix (Fin n) (Fin (n + u)) R) :
    prefRealizableOfMatrix n u A (Fin.last n) = realizableCokerOfMatrix A := by
  dsimp only [prefRealizableOfMatrix]; congr 1

private def splitBorderEquiv {R : Type*} (n m : ℕ) :
    Matrix (Fin (n + 1)) (Fin (m + 1)) R ≃
      Matrix (Fin n) (Fin m) R × ((Fin n → R) × (Fin m → R) × R) where
  toFun B := (Matrix.of (fun i j ↦ B i.castSucc j.castSucc),
    (fun i ↦ B i.castSucc (Fin.last m), fun j ↦ B (Fin.last n) j.castSucc,
      B (Fin.last n) (Fin.last m)))
  invFun p := borderMat p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv B := by
    ext r c
    refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c <;> simp
  right_inv := fun ⟨_, _, _, _⟩ ↦
    Prod.ext (by ext i j; simp) (Prod.ext (by ext i; simp) (Prod.ext (by ext j; simp) (by simp)))

private lemma uniformFinMeasure_prod_eq {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] :
    (uniformFinMeasure α).prod (uniformFinMeasure β) = uniformFinMeasure (α × β) := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton,
    uniformFinMeasure_singleton, uniformFinMeasure_singleton, uniformFinMeasure_singleton,
    Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

private lemma map_prod_uniform_border_eq_compProd {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (n u : ℕ)
    (μA : Measure (Matrix (Fin n) (Fin (n + u)) R)) [IsProbabilityMeasure μA] :
    (μA.prod (uniformFinMeasure ((Fin n → R) × (Fin (n + u) → R) × R))).map
        (fun p ↦ (prefRealizableOfMatrix n u p.1,
          realizableCokerOfMatrix (u := u) (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2) (by omega))) =
      (μA.map (prefRealizableOfMatrix n u)) ⊗ₘ (cokerTransitionKernel R u).comap
        (fun w : Fin (n + 1) → RealizableCoker R u ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n)) := by
  let Mat := Matrix (Fin n) (Fin (n + u)) R; let Bor := (Fin n → R) × (Fin (n + u) → R) × R
  let μB := uniformFinMeasure Bor; let κ := cokerTransitionKernel R u
  let pref := prefRealizableOfMatrix (R := R) n u
  let Φ : Mat × Bor → (Fin (n + 1) → RealizableCoker R u) × RealizableCoker R u := fun p ↦
    (pref p.1, realizableCokerOfMatrix (u := u) (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2) (by omega))
  have hpref : Measurable pref := fun s _ ↦ (Set.toFinite (pref ⁻¹' s)).measurableSet
  have hΦ : Measurable Φ := fun s _ ↦ (Set.toFinite (Φ ⁻¹' s)).measurableSet
  have : IsProbabilityMeasure ((μA.prod μB).map Φ) := isProb_map hΦ
  refine Measure.ext_of_singleton fun ⟨w, y⟩ ↦ ?_
  rw [Measure.map_apply hΦ (measurableSet_singleton (w, y)),
    Measure.prod_apply ((Set.toFinite (Φ ⁻¹' {(w, y)})).measurableSet),
    ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton w) (measurableSet_singleton y),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton y)),
    Kernel.comap_apply, Measure.map_apply hpref (measurableSet_singleton w), smul_eq_mul, mul_comm]
  have hslice : ∀ A : Mat, μB (Prod.mk A ⁻¹' (Φ ⁻¹' {(w, y)})) =
      (pref ⁻¹' {w}).indicator (fun _ ↦ κ (w (Fin.last n)) {y}) A := fun A ↦ by
    by_cases hAw : pref A = w
    · have hpre_A : Prod.mk A ⁻¹' (Φ ⁻¹' {(w, y)}) = (fun b : Bor ↦
          realizableCokerOfMatrix (u := u) (borderMat A b.1 b.2.1 b.2.2) (by omega)) ⁻¹' {y} := by
        ext b; dsimp [Φ]; simp [hAw]
      have hmeas_b : Measurable (fun b : Bor ↦
          realizableCokerOfMatrix (u := u) (borderMat A b.1 b.2.1 b.2.2) (by omega)) :=
        fun _ _ ↦ (Set.toFinite _).measurableSet
      rw [hpre_A, Set.indicator_of_mem hAw, ← hAw,
        show pref A (Fin.last n) = realizableCokerOfMatrix A from prefRealizableOfMatrix_last n u A,
        cokerTransitionKernel_eq_of_matrix A, Measure.map_apply hmeas_b (measurableSet_singleton y)]
    · have hpre_empty : Prod.mk A ⁻¹' (Φ ⁻¹' {(w, y)}) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hb ↦
          hAw (congrArg Prod.fst (Set.mem_singleton_iff.mp hb))
      rw [hpre_empty, measure_empty, Set.indicator_of_notMem hAw]
  rw [Set.singleton_prod_singleton, lintegral_congr hslice,
    lintegral_indicator_const ((Set.toFinite (pref ⁻¹' {w})).measurableSet)]

/-- **Exact Markov-chain path law of the uniform infinite corner cokernel process**: under
`infMatrixMeasure (uniformFinMeasure R)`, the sequence `realizableCornerProcess R u` has law
`markovChainLaw (Measure.dirac (cokerZero R u)) (cokerTransitionKernel R u)`. -/
theorem infMatrixMeasure_uniform_map_realizableCornerProcess (R : Type*) [CommRing R]
    [IsLocalRing R] [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (u : ℕ) :
    (infMatrixMeasure (uniformFinMeasure R)).map (realizableCornerProcess R u) =
      markovChainLaw (Measure.dirac (cokerZero R u)) (cokerTransitionKernel R u) := by
  let P := infMatrixMeasure (uniformFinMeasure R); let X := realizableCornerProcess R u
  have hX : Measurable X := measurable_realizableCornerProcess R u
  refine Measure.eq_markovChainLaw (Measure.dirac (cokerZero R u)) (cokerTransitionKernel R u) ?_ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hX]
    have hconst : (fun x : ℕ → RealizableCoker R u ↦ x 0) ∘ X = fun _ ↦ cokerZero R u :=
      funext fun M ↦ realizableCornerProcess_zero R u M
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  · intro n
    let Mat_n := Matrix (Fin n) (Fin (n + u)) R; let Bor_n := (Fin n → R) × (Fin (n + u) → R) × R
    let eS := splitBorderEquiv (R := R) n (n + u)
    have heS : Measurable eS := fun s _ ↦ (Set.toFinite (eS ⁻¹' s)).measurableSet
    have hpref_meas : Measurable (prefRealizableOfMatrix (R := R) n u) :=
      fun _ _ ↦ (Set.toFinite _).measurableSet
    have hmap_pref : (P.map X).map (fun x (i : Fin (n + 1)) ↦ x i.1) =
        (uniformFinMeasure Mat_n).map (prefRealizableOfMatrix n u) := by
      have hm1 : Measurable (fun (x : ℕ → RealizableCoker R u) (i : Fin (n + 1)) ↦ x i.1) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      rw [Measure.map_map hm1 hX, ← infMatrixMeasure_uniform_map_infCornerMatrix n (n + u),
        Measure.map_map hpref_meas (measurable_infCornerMatrix n (n + u))]
      congr 1
    let Φ : Mat_n × Bor_n → (Fin (n + 1) → RealizableCoker R u) × RealizableCoker R u := fun p ↦
      (prefRealizableOfMatrix n u p.1,
        realizableCokerOfMatrix (u := u) (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2) (by omega))
    have hΦ : Measurable Φ := fun s _ ↦ (Set.toFinite (Φ ⁻¹' s)).measurableSet
    have hmap_pair : (P.map X).map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
        ((uniformFinMeasure Mat_n).prod (uniformFinMeasure Bor_n)).map Φ := by
      have hm2 : Measurable
          (fun x : ℕ → RealizableCoker R u ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply (n + 1))
      rw [Measure.map_map hm2 hX, uniformFinMeasure_prod_eq, ← uniformFinMeasure_map_equiv eS,
        ← infMatrixMeasure_uniform_map_infCornerMatrix (n + 1) ((n + u) + 1),
        Measure.map_map heS (measurable_infCornerMatrix (n + 1) ((n + u) + 1)),
        Measure.map_map hΦ (heS.comp (measurable_infCornerMatrix (n + 1) ((n + u) + 1)))]
      congr 1; funext M; refine Prod.ext (funext fun i ↦ ?_) ?_
      · simp only [Function.comp_apply, X, realizableCornerProcess_apply, Φ, prefRealizableOfMatrix]
        congr 1
      · simp only [Function.comp_apply, X, realizableCornerProcess_apply, Φ]
        have hb := eS.left_inv (infCornerMatrix (n + 1) ((n + u) + 1) M)
        change borderMat (eS _).1 (eS _).2.1 (eS _).2.2.1 (eS _).2.2.2 = _ at hb
        rw [hb, realizableCokerOfMatrix_eq_iff]
        let σc : Fin (n + 1 + u) ≃ Fin ((n + u) + 1) := finCongr (by omega)
        have hsub : (infCornerMatrix (n + 1) ((n + u) + 1) M).submatrix (Equiv.refl _) σc =
            infCornerMatrix (n + 1) (n + 1 + u) M := by ext r c; rfl
        rw [← hsub]
        exact ⟨matrixCokerSubmatrixEquiv (infCornerMatrix (n + 1) ((n + u) + 1) M)
          (Equiv.refl _) σc⟩
    rw [hmap_pair, hmap_pref, map_prod_uniform_border_eq_compProd n u (uniformFinMeasure Mat_n)]

/-- Path-law Markov identity for the `FinModIsoClass R`-valued corner process
`cokerCornerProcess R u`. -/
theorem infMatrixMeasure_uniform_map_cokerCornerProcess_path (R : Type*) [CommRing R]
    [IsLocalRing R] [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (u : ℕ) :
    (infMatrixMeasure (uniformFinMeasure R)).map (cokerCornerProcess R u) =
      markovChainLaw (Measure.dirac (modClass R (Fin 0 → R))) (cokerTransitionKernelClass R u) := by
  have hcomp : cokerCornerProcess R u =
      (fun (ω : ℕ → RealizableCoker R u) (n : ℕ) ↦ (ω n).1) ∘ realizableCornerProcess R u :=
    funext fun M ↦ funext fun n ↦ (realizableCornerProcess_val R u M n).symm
  have hmap_val : Measurable (fun (ω : ℕ → RealizableCoker R u) (n : ℕ) ↦ (ω n).1) :=
    measurable_pi_iff.mpr fun n ↦ measurable_subtype_coe.comp (measurable_pi_apply n)
  have hdir : (Measure.dirac (cokerZero R u)).map Subtype.val =
      Measure.dirac (modClass R (Fin 0 → R)) := by
    ext s hs; rw [Measure.map_apply measurable_subtype_coe hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hs.preimage measurable_subtype_coe)]; rfl
  rw [hcomp, ← Measure.map_map hmap_val (measurable_realizableCornerProcess R u),
    infMatrixMeasure_uniform_map_realizableCornerProcess R u,
    Measure.markovChainLaw_map_comp (Measure.dirac (cokerZero R u)) (cokerTransitionKernel R u)
      (cokerTransitionKernelClass R u) measurable_subtype_coe (cokerTransitionKernel_map_val R u),
    hdir]

end UniformMarkovPathLaw

/-! ### 4. Stationarity of $\mu_u$, irreducibility, and aperiodicity -/

section StationarityIrreducibilityAperiodicity

private lemma probTvDist_le_map_realizableVal {R : Type*} [CommRing R] [IsLocalRing R]
    {u : ℕ} (μ ν : Measure (RealizableCoker R u))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν ≤ probTvDist (μ.map Subtype.val) (ν.map Subtype.val) := by
  have : IsProbabilityMeasure (μ.map Subtype.val) := isProb_map measurable_subtype_coe
  have : IsProbabilityMeasure (ν.map Subtype.val) := isProb_map measurable_subtype_coe
  rw [probTvDist_eq_iSup_abs_measureReal_sub]; refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    let B' : Set (FinModIsoClass R) := Subtype.val '' B
    have hB' : MeasurableSet B' := trivial
    have hpre : (Subtype.val : RealizableCoker R u → FinModIsoClass R) ⁻¹' B' = B :=
      Set.preimage_image_eq B Subtype.coe_injective
    have hμ : (μ.map Subtype.val).real B' = μ.real B := by
      rw [measureReal_def, measureReal_def, Measure.map_apply measurable_subtype_coe hB', hpre]
    have hν : (ν.map Subtype.val).real B' = ν.real B := by
      rw [measureReal_def, measureReal_def, Measure.map_apply measurable_subtype_coe hB', hpre]
    rw [← hμ, ← hν]
    exact abs_measureReal_sub_le_probTvDist (μ.map Subtype.val) (ν.map Subtype.val) hB'
  · simp [hB, probTvDist_nonneg]

/-- **Stationarity of the local Cohen–Lenstra measure $\mu_u$ on `RealizableCoker R u`**:
`cohenLenstraRealizableMeasure R u` is invariant under `cokerTransitionKernel R u`. -/
theorem cokerTransitionKernel_invariant_cohenLenstraRealizableMeasure (R : Type*) [CommRing R]
    [IsLocalRing R] [Finite R] (u : ℕ) :
    (cokerTransitionKernel R u).Invariant (cohenLenstraRealizableMeasure R u) := by
  let _ : Fintype R := Fintype.ofFinite R
  let _ : MeasurableSpace R := ⊤; let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  let κ := cokerTransitionKernel R u; let π := cohenLenstraRealizableMeasure R u
  let ν : ℕ → Measure (RealizableCoker R u) :=
    fun n ↦ (markovChainLaw (Measure.dirac (cokerZero R u)) κ).map (fun x ↦ x n)
  have hν_prob : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ isProb_map (measurable_pi_apply n)
  have hν_succ : ∀ n, ν (n + 1) = κ ∘ₘ (ν n) := fun n ↦
    markovChainLaw_map_eval_succ (Measure.dirac (cokerZero R u)) κ n
  have hν_map_val : ∀ n, (ν n).map Subtype.val =
      (infMatrixMeasure (uniformFinMeasure R)).map (fun M ↦ cokerCornerProcess R u M n) :=
    fun n ↦ by
      dsimp only [ν]
      rw [← infMatrixMeasure_uniform_map_realizableCornerProcess R u,
        Measure.map_map (measurable_pi_apply n) (measurable_realizableCornerProcess R u),
        Measure.map_map measurable_subtype_coe
          ((measurable_pi_apply n).comp (measurable_realizableCornerProcess R u))]
      congr 1
  have htend_ν : Tendsto (fun n ↦ probTvDist (ν n) π) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ probTvDist_nonneg _ _)
      (fun n ↦ probTvDist_le_map_realizableVal (ν n) π) ?_
    dsimp only [π]
    simpa only [hν_map_val, cohenLenstraRealizableMeasure_map_val] using
      tendsto_probTvDist_cokerCornerProcess R u
  have htv0 : probTvDist (κ ∘ₘ π) π = 0 := by
    refine le_antisymm ?_ (probTvDist_nonneg _ _)
    have hbd : ∀ n : ℕ, probTvDist (κ ∘ₘ π) π ≤ probTvDist (ν n) π + probTvDist (ν (n + 1)) π :=
      fun n ↦ by
        calc probTvDist (κ ∘ₘ π) π
            ≤ probTvDist (κ ∘ₘ π) (ν (n + 1)) + probTvDist (ν (n + 1)) π :=
              probTvDist_triangle _ _ _
          _ = probTvDist (κ ∘ₘ (ν n)) (κ ∘ₘ π) + probTvDist (ν (n + 1)) π := by
              rw [hν_succ n, probTvDist_comm (κ ∘ₘ π)]
          _ ≤ probTvDist (ν n) π + probTvDist (ν (n + 1)) π :=
              add_le_add (probTvDist_comp_le κ (ν n) π) le_rfl
    have hlim : Tendsto (fun n ↦ probTvDist (ν n) π + probTvDist (ν (n + 1)) π) atTop (𝓝 0) := by
      simpa using htend_ν.add (htend_ν.comp (tendsto_add_atTop_nat 1))
    exact ge_of_tendsto hlim (Eventually.of_forall hbd)
  rw [Kernel.Invariant]; refine Measure.ext_of_singleton fun c ↦ ?_
  have hreal_eq : (κ ∘ₘ π).real {c} = π.real {c} := by
    have hle := (abs_measureReal_sub_le_probTvDist (κ ∘ₘ π) π (measurableSet_singleton c)).trans_eq
      htv0
    linarith [(abs_le.mp hle).1, (abs_le.mp hle).2]
  rw [measureReal_def, measureReal_def] at hreal_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq

/-- Stationarity of `cohenLenstraLocalMeasure R u` under `cokerTransitionKernelClass R u`. -/
theorem cokerTransitionKernelClass_invariant_cohenLenstraLocalMeasure (R : Type*) [CommRing R]
    [IsLocalRing R] [Finite R] (u : ℕ) :
    (cokerTransitionKernelClass R u).Invariant (cohenLenstraLocalMeasure R u) := by
  rw [Kernel.Invariant, ← cohenLenstraRealizableMeasure_map_val R u]; ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) measurable_subtype_coe]
  simp_rw [← cokerTransitionKernel_map_val R u, Measure.map_apply measurable_subtype_coe hs]
  rw [← Measure.bind_apply (hs.preimage measurable_subtype_coe) (Kernel.aemeasurable _),
    show cokerTransitionKernel R u ∘ₘ cohenLenstraRealizableMeasure R u =
      cohenLenstraRealizableMeasure R u from
        cokerTransitionKernel_invariant_cohenLenstraRealizableMeasure R u]

/-- Exact `n`-step transition distribution of `cokerTransitionKernel R u` started at
`cokerZero R u`. -/
theorem cokerTransitionKernel_pow_cokerZero {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (u n : ℕ) :
    ((cokerTransitionKernel R u ^ n : Kernel _ _) (cokerZero R u)) =
      (uniformFinMeasure (Matrix (Fin n) (Fin (n + u)) R)).map
        (fun M ↦ realizableCokerOfMatrix M) := by
  have hev := Measure.markovChainLaw_map_eval (Measure.dirac (cokerZero R u))
    (cokerTransitionKernel R u) n
  rw [Measure.dirac_bind (Kernel.measurable _),
    ← infMatrixMeasure_uniform_map_realizableCornerProcess R u,
    Measure.map_map (measurable_pi_apply n) (measurable_realizableCornerProcess R u)] at hev
  rw [← hev, ← infMatrixMeasure_uniform_map_infCornerMatrix n (n + u),
    Measure.map_map (fun _ _ ↦ (Set.toFinite _).measurableSet)
      (measurable_infCornerMatrix n (n + u))]
  congr 1

private lemma residue_eq_zero_of_minGenCount_matrixCoker_eq (R : Type*) [CommRing R]
    [IsLocalRing R] [Finite R] {g m : ℕ} (M : Matrix (Fin g) (Fin m) R)
    (hg : minGenCount R (matrixCoker M) = g) :
    M.map (IsLocalRing.residue R) = 0 := by
  let k := IsLocalRing.ResidueField R; let B := matrixCoker M
  let Q : (Fin g → R) →ₗ[R] B :=
    (matrixCokerEquiv M).symm.toLinearMap ∘ₗ (LinearMap.range M.mulVecLin).mkQ
  have hQ : Function.Surjective Q :=
    (matrixCokerEquiv M).symm.surjective.comp (Submodule.mkQ_surjective _)
  have hQ_base : Function.Surjective (Q.baseChange k) := Q.lTensor_surjective k hQ
  let φk : (Fin g → k) →ₗ[k] (k ⊗[R] B) :=
    (Q.baseChange k) ∘ₗ (finFunTensorEquivLocal R g).symm.toLinearMap
  have hfin_eq : Module.finrank k (Fin g → k) = Module.finrank k (k ⊗[R] B) := by
    rw [Module.finrank_fin_fun, ← minGenCount_def, hg]
  have hφk_inj : Function.Injective φk :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr
      (hQ_base.comp (finFunTensorEquivLocal R g).symm.surjective)
  ext i j
  have hcol : (M.map (IsLocalRing.residue R)).mulVecLin (Pi.single j 1) =
      (finFunTensorEquivLocal R g) (1 ⊗ₜ[R] (M.mulVecLin (Pi.single j 1))) := by
    ext r; rw [finFunTensorEquivLocal, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]
    simp [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq]
  have hQ0 : Q (M.mulVecLin (Pi.single j 1)) = 0 := by
    change (matrixCokerEquiv M).symm
      ((LinearMap.range M.mulVecLin).mkQ (M.mulVecLin (Pi.single j 1))) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _),
      map_zero]
  have hφ0 : φk ((M.map (IsLocalRing.residue R)).mulVecLin (Pi.single j 1)) = 0 := by
    dsimp only [φk]; rw [LinearMap.comp_apply, hcol, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, hQ0, TensorProduct.tmul_zero]
  have hv0 : (M.map (IsLocalRing.residue R)).mulVecLin (Pi.single j 1) = 0 :=
    hφk_inj (by rwa [map_zero])
  simpa [Matrix.mulVec_single] using congrFun hv0 i

private lemma minGenCount_borderMat_single_lt (R : Type*) [CommRing R] [IsLocalRing R]
    {m u : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1 + u)) R)
    (hM0 : M.map (IsLocalRing.residue R) = 0) :
    minGenCount R (matrixCoker
      (borderMat M (Pi.single 0 1) (Pi.single ⟨0, by omega⟩ 1) 0)) ≤ m := by
  classical
  let k := IsLocalRing.ResidueField R; let j₀ : Fin (m + 1 + u) := ⟨0, by omega⟩
  let Bmat := borderMat M (Pi.single (0 : Fin (m + 1)) 1) (Pi.single j₀ 1) 0
  let C := matrixCoker Bmat
  let Q : (Fin (m + 2) → R) →ₗ[R] C :=
    (matrixCokerEquiv Bmat).symm.toLinearMap ∘ₗ (LinearMap.range Bmat.mulVecLin).mkQ
  have hQ_surj : Function.Surjective Q :=
    (matrixCokerEquiv Bmat).symm.surjective.comp (Submodule.mkQ_surjective _)
  let π : C →ₗ[R] (k ⊗[R] C) := TensorProduct.mk R k C 1
  have hQ_range : ∀ z : Fin (m + 1 + u + 1), Q (Bmat *ᵥ Pi.single z 1) = 0 := fun z ↦ by
    change (matrixCokerEquiv Bmat).symm
      ((LinearMap.range Bmat.mulVecLin).mkQ (Bmat.mulVecLin (Pi.single z 1))) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _),
      map_zero]
  have h_zero0 : π (Q (Pi.single (0 : Fin (m + 1)).castSucc 1)) = 0 := by
    have hcol_last : Bmat *ᵥ Pi.single (Fin.last (m + 1 + u)) 1 =
        Pi.single (0 : Fin (m + 1)).castSucc 1 := by
      ext r; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;>
        simp [Bmat, Matrix.mulVec_single, Pi.single_apply]
    rw [← hcol_last, hQ_range, map_zero]
  have h_zero_last : π (Q (Pi.single (Fin.last (m + 1)) 1)) = 0 := by
    have hvec : Bmat *ᵥ Pi.single j₀.castSucc 1 =
        ∑ r : Fin (m + 2), Bmat r j₀.castSucc • Pi.single r 1 := by
      ext s; simp [Matrix.mulVec_single, Pi.single_apply]
    have h0 : (0 : k ⊗[R] C) = π (Q (Bmat *ᵥ Pi.single j₀.castSucc 1)) := by
      rw [hQ_range, map_zero]
    rw [hvec, map_sum, map_sum] at h0
    have hterm : ∀ r : Fin (m + 2), π (Q (Bmat r j₀.castSucc • Pi.single r 1)) =
        IsLocalRing.residue R (Bmat r j₀.castSucc) • π (Q (Pi.single r 1)) := fun r ↦ by
      rw [map_smul]; change (1 : k) ⊗ₜ[R] (Bmat r j₀.castSucc • Q (Pi.single r 1)) = _
      rw [TensorProduct.tmul_smul, ← algebraMap_smul k, IsLocalRing.ResidueField.algebraMap_eq]
      rfl
    simp_rw [hterm] at h0; rw [Fin.sum_univ_castSucc] at h0
    have hsum0 : ∑ i : Fin (m + 1),
        IsLocalRing.residue R (Bmat i.castSucc j₀.castSucc) • π (Q (Pi.single i.castSucc 1)) =
        0 := Finset.sum_eq_zero fun i _ ↦ by
      have hres0 : IsLocalRing.residue R (M i j₀) = 0 := by
        simpa using congrFun (congrFun hM0 i) j₀
      simp [Bmat, hres0]
    have hlast1 : IsLocalRing.residue R (Bmat (Fin.last (m + 1)) j₀.castSucc) = 1 := by simp [Bmat]
    rw [hsum0, zero_add, hlast1, one_smul] at h0; exact h0.symm
  let w : Fin m → (k ⊗[R] C) := fun s ↦ π (Q (Pi.single s.succ.castSucc 1))
  have hspan : Submodule.span k (Set.range w) = ⊤ := by
    rw [eq_top_iff]; intro z _; refine z.inductionOn (fun a c ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
    obtain ⟨v, rfl⟩ := hQ_surj c
    have hv : v = ∑ r : Fin (m + 2), v r • Pi.single r 1 := by ext s; simp [Pi.single_apply]
    have ha : a ⊗ₜ[R] Q v = a • π (Q v) := by
      change a ⊗ₜ[R] Q v = a • ((1 : k) ⊗ₜ[R] Q v)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha, hv, map_sum, map_sum]
    refine Submodule.smul_mem _ a (Submodule.sum_mem _ fun r _ ↦ ?_)
    have hr_smul : π (Q (v r • Pi.single r 1)) =
        IsLocalRing.residue R (v r) • π (Q (Pi.single r 1)) := by
      rw [map_smul]; change (1 : k) ⊗ₜ[R] (v r • Q (Pi.single r 1)) = _
      rw [TensorProduct.tmul_smul, ← algebraMap_smul k, IsLocalRing.ResidueField.algebraMap_eq]
      rfl
    rw [hr_smul]; refine Submodule.smul_mem _ _ ?_
    refine Fin.lastCases ?_ (fun i ↦ Fin.cases ?_ (fun s ↦ ?_) i) r
    · rw [h_zero_last]; exact zero_mem _
    · rw [h_zero0]; exact zero_mem _
    · exact Submodule.subset_span ⟨s, rfl⟩
  rw [minGenCount_def]; have hfin := finrank_le_of_span_eq_top hspan; rwa [Fintype.card_fin] at hfin

private lemma reaches_cokerZero_of_realizableCoker (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) (x : RealizableCoker R u) :
    (cokerTransitionKernel R u).Reaches x (cokerZero R u) := by
  let _ : Fintype R := Fintype.ofFinite R
  let _ : MeasurableSpace R := ⊤; let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  suffices h : ∀ (g : ℕ) (x : RealizableCoker R u), minGenCountClass R x.1 = g →
      (cokerTransitionKernel R u).Reaches x (cokerZero R u) from h _ x rfl
  intro g; induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro x hxg; rcases g with _ | m
    · obtain ⟨M₀, hM₀⟩ := exists_matrixCoker_eq_of_realizableCoker R x
      have hx0 : x = cokerZero R u := by
        let M₀' : Matrix (Fin 0) (Fin (0 + u)) R :=
          M₀.submatrix (finCongr hxg.symm) (finCongr (by omega))
        have heq : realizableCokerOfMatrix M₀' = x := by
          apply Subtype.ext; rw [realizableCokerOfMatrix_val, ← hM₀, modClass_eq_iff]
          exact ⟨matrixCokerSubmatrixEquiv M₀ _ _⟩
        rw [← heq, realizableCokerOfMatrix_zero]
      rw [hx0]; exact Kernel.Reaches.refl _
    · obtain ⟨M₀, hM₀⟩ := exists_matrixCoker_eq_of_realizableCoker R x
      let M : Matrix (Fin (m + 1)) (Fin (m + 1 + u)) R :=
        M₀.submatrix (finCongr hxg.symm) (finCongr (by omega))
      have hMx : realizableCokerOfMatrix M = x := by
        apply Subtype.ext; rw [realizableCokerOfMatrix_val, ← hM₀, modClass_eq_iff]
        exact ⟨matrixCokerSubmatrixEquiv M₀ _ _⟩
      have hMgen : minGenCount R (matrixCoker M) = m + 1 := by
        rw [← minGenCountClass_modClass, ← realizableCokerOfMatrix_val M rfl, hMx, hxg]
      have hMbar0 := residue_eq_zero_of_minGenCount_matrixCoker_eq R M hMgen
      let b₀ : (Fin (m + 1) → R) × (Fin (m + 1 + u) → R) × R :=
        (Pi.single 0 1, Pi.single ⟨0, by omega⟩ 1, 0)
      let x' : RealizableCoker R u := realizableCokerOfMatrix (borderMat M b₀.1 b₀.2.1 b₀.2.2)
      have hpos : 0 < cokerTransitionKernel R u x {x'} := by
        rw [← hMx, cokerTransitionKernel_eq_of_matrix M,
          Measure.map_apply (fun _ _ ↦ (Set.toFinite _).measurableSet) (measurableSet_singleton x')]
        have hsub : ({b₀} : Set _) ⊆
            (fun b ↦ realizableCokerOfMatrix (borderMat M b.1 b.2.1 b.2.2)) ⁻¹' {x'} := by
          rintro _ rfl; rfl
        refine lt_of_lt_of_le ?_ (measure_mono hsub)
        rw [uniformFinMeasure_singleton]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      have hlt : minGenCountClass R x'.1 < m + 1 := by
        have hle := minGenCount_borderMat_single_lt R M hMbar0
        have heq_gen : minGenCountClass R x'.1 =
            minGenCount R (matrixCoker (borderMat M b₀.1 b₀.2.1 b₀.2.2)) := by
          dsimp only [x']; rw [realizableCokerOfMatrix_val, minGenCountClass_modClass]
        exact Nat.lt_succ_of_le (heq_gen.trans_le hle)
      exact (Kernel.reaches_of_pos hpos).trans (ih _ hlt x' rfl)

/-- **Irreducibility of $\Delta_u$**: `cokerTransitionKernel R u` is `Measure.count`-irreducible
on `RealizableCoker R u`. -/
instance isIrreducible_cokerTransitionKernel (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u : ℕ) : Kernel.IsIrreducible Measure.count (cokerTransitionKernel R u) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro x y
  refine (reaches_cokerZero_of_realizableCoker R u x).trans ?_
  let _ : Fintype R := Fintype.ofFinite R
  let _ : MeasurableSpace R := ⊤; let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  let g := minGenCountClass R y.1
  obtain ⟨My, hMy⟩ := exists_matrixCoker_eq_of_realizableCoker R y
  have hy_eq : realizableCokerOfMatrix My = y := Subtype.ext hMy
  rw [Kernel.reaches_def]; refine ⟨g, ?_⟩
  rw [cokerTransitionKernel_pow_cokerZero u g,
    Measure.map_apply (fun _ _ ↦ (Set.toFinite _).measurableSet) (measurableSet_singleton y)]
  have hsub : ({My} : Set _) ⊆ (fun M ↦ realizableCokerOfMatrix M) ⁻¹' {y} := by
    rintro _ rfl; exact hy_eq
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [uniformFinMeasure_singleton]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- **Aperiodicity of $\Delta_u$**: `cokerTransitionKernel R u` is aperiodic on
`RealizableCoker R u`. -/
theorem isAperiodic_cokerTransitionKernel (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u : ℕ) : (cokerTransitionKernel R u).IsAperiodic := by
  refine isAperiodic_of_exists_pos_apply_singleton ⟨cokerZero R u, ?_⟩
  let _ : Fintype R := Fintype.ofFinite R
  let _ : MeasurableSpace R := ⊤; let _ : MeasurableSingletonClass R := ⟨fun _ ↦ trivial⟩
  let M₀ : Matrix (Fin 0) (Fin (0 + u)) R := 0
  let b₀ : (Fin 0 → R) × (Fin (0 + u) → R) × R := (0, 0, 1)
  have h0 : realizableCokerOfMatrix M₀ = cokerZero R u := realizableCokerOfMatrix_zero M₀
  have hb0 : realizableCokerOfMatrix (u := u) (borderMat M₀ b₀.1 b₀.2.1 b₀.2.2) =
      cokerZero R u := by
    rw [← h0, realizableCokerOfMatrix_eq_iff]; exact ⟨matrixCokerBorderOneEquiv M₀⟩
  rw [← h0, cokerTransitionKernel_eq_of_matrix M₀, h0,
    Measure.map_apply (fun _ _ ↦ (Set.toFinite _).measurableSet)
      (measurableSet_singleton (cokerZero R u))]
  have hsub : ({b₀} : Set _) ⊆
      (fun b ↦ realizableCokerOfMatrix (borderMat M₀ b.1 b.2.1 b.2.2)) ⁻¹' {cokerZero R u} := by
    rintro _ rfl; exact hb0
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [uniformFinMeasure_singleton]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

end StationarityIrreducibilityAperiodicity

/-! ### 5. Uniform ergodic theorem -/

section UniformErgodicTheorem

/-- **Almost-sure Cesàro ergodic theorem on `RealizableCoker R u`** for the uniform infinite
corner cokernel process. -/
theorem ae_tendsto_cesaro_realizableCornerProcess_indicator (R : Type*) [CommRing R]
    [IsLocalRing R] [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (u : ℕ)
    (E : Set (RealizableCoker R u)) :
    ∀ᵐ M ∂infMatrixMeasure (uniformFinMeasure R),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
        E.indicator (1 : RealizableCoker R u → ℝ) (realizableCornerProcess R u M i))
        atTop (𝓝 ((cohenLenstraRealizableMeasure R u).real E)) := by
  have hae := ae_tendsto_cesaro_Icc_markovChainLaw_indicator
    (cokerTransitionKernel_invariant_cohenLenstraRealizableMeasure R u) E
    (Measure.dirac (cokerZero R u))
  rw [← infMatrixMeasure_uniform_map_realizableCornerProcess R u] at hae
  exact ae_of_ae_map (measurable_realizableCornerProcess R u).aemeasurable hae

/-- **Uniform ergodic theorem (indicator form)**: for any finite commutative local ring `R`, any
`u : ℕ`, and any finite `R`-module `A`, the empirical frequency of
`cokerCornerProcess R u M i = modClass R A` converges almost surely under
`infMatrixMeasure (uniformFinMeasure R)` to `cohenLenstraLocalWeight R u A`. -/
theorem ae_tendsto_cesaro_cokerCornerProcess_indicator (R : Type*) [CommRing R] [IsLocalRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (u : ℕ)
    (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    ∀ᵐ M ∂infMatrixMeasure (uniformFinMeasure R),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
        {c : FinModIsoClass R | c = modClass R A}.indicator (1 : FinModIsoClass R → ℝ)
          (cokerCornerProcess R u M i)) atTop (𝓝 (cohenLenstraLocalWeight R u A)) := by
  by_cases hA : 0 ≤ cokerDimDiff R A + (u : ℤ)
  · let cA : RealizableCoker R u := ⟨modClass R A, by rw [cokerDimDiffClass_modClass]; exact hA⟩
    have hmass : (cohenLenstraRealizableMeasure R u).real {cA} = cohenLenstraLocalWeight R u A := by
      rw [cohenLenstraRealizableMeasure_real_singleton, cohenLenstraLocalMeasure_real_singleton,
        cohenLenstraLocalWeightClass_modClass]
    filter_upwards [ae_tendsto_cesaro_realizableCornerProcess_indicator R u {cA}] with M hM
    rw [← hmass]; refine hM.congr fun N ↦ ?_; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : realizableCornerProcess R u M i = cA
    · have hi' : cokerCornerProcess R u M i = modClass R A := by
        rw [← realizableCornerProcess_val, hi]
      rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hi),
        Set.indicator_of_mem hi', Pi.one_apply, Pi.one_apply]
    · have hi' : cokerCornerProcess R u M i ≠ modClass R A := fun heq ↦
        hi (Subtype.ext (by rw [realizableCornerProcess_val]; exact heq))
      rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hi), Set.indicator_of_notMem hi']
  · have hw0 : cohenLenstraLocalWeight R u A = 0 := by
      rw [cohenLenstraLocalWeight_def, ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hA)]
    rw [hw0]; refine Filter.Eventually.of_forall fun M ↦ ?_
    have hind0 : ∀ i : ℕ,
        {c : FinModIsoClass R | c = modClass R A}.indicator (1 : FinModIsoClass R → ℝ)
          (cokerCornerProcess R u M i) = 0 := fun i ↦ by
      refine Set.indicator_of_notMem (fun heq ↦ ?_) _
      change cokerCornerProcess R u M i = modClass R A at heq
      rw [cokerCornerProcess_def, modClass_eq_iff] at heq; obtain ⟨e⟩ := heq
      exact hA (cokerDimDiff_congr R e ▸
        cokerDimDiff_add_nonneg_of_matrixCoker (infCornerMatrix i (i + u) M))
    refine tendsto_const_nhds.congr fun N ↦ ?_; simp_rw [hind0]; simp

/-- **Uniform ergodic theorem (`ite` isomorphism form)**: almost surely under
`infMatrixMeasure (uniformFinMeasure R)`, the empirical fraction of `1 ≤ i ≤ N` for which
`matrixCoker (infCornerMatrix i (i + u) M) ≃ₗ[R] A` converges to
`cohenLenstraLocalWeight R u A`. -/
theorem ae_tendsto_cesaro_uniform_coker_ite (R : Type*) [CommRing R] [IsLocalRing R]
    [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (u : ℕ)
    (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    ∀ᵐ M ∂infMatrixMeasure (uniformFinMeasure R),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
        @ite ℝ (Nonempty (matrixCoker (infCornerMatrix i (i + u) M) ≃ₗ[R] A))
          (Classical.propDecidable _) 1 0) atTop (𝓝 (cohenLenstraLocalWeight R u A)) := by
  filter_upwards [ae_tendsto_cesaro_cokerCornerProcess_indicator R u A] with M hM
  refine hM.congr fun N ↦ ?_; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · have hc : cokerCornerProcess R u M i = modClass R A := by
      rwa [cokerCornerProcess_def, modClass_eq_iff]
    rw [Set.indicator_of_mem hc, Pi.one_apply]
  · have hc : cokerCornerProcess R u M i ≠ modClass R A := by
      rwa [cokerCornerProcess_def, ne_eq, modClass_eq_iff]
    rw [Set.indicator_of_notMem hc]

end UniformErgodicTheorem

end Papers.arxiv_2609_10894
