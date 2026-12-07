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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.ZMod.LocalRing
public import Papers.arxiv_2609_10894.OrbitMixingBound
public import Papers.arxiv_2609_10894.UniformMarkovChain

/-!
# Dynamic Cokernel Universality and Ergodic Universality over Finite Local Rings

Complete dynamic proof of asymptotic cokernel universality and almost-sure Cesàro ergodic
universality for infinite i.i.d. random matrices over finite commutative local rings, following
Section 1.1 and Section 2 of `arXiv:2609.10894v1` under standard Lean axioms.

## Main declarations

* Deterministic orbit-to-corner-prefix projection and Lemma 1:
  `orbitCornerPrefix`, `iidBorderOrbitLaw_map_orbitCornerPrefix`,
  `unifBorderOrbitLaw_map_orbitCornerPrefix`,
  `exists_theta_probTvDist_realizableCornerPrefix_le`,
  `exists_theta_probTvDist_cokerCornerPrefix_le`.
* Corner process path laws $X_\infty$ and Markov tail approximations $X_n$:
  `iidRealizableCornerLaw`, `approxRealizableCornerLaw`, `iidCokerProcessLaw`,
  `approxCokerProcessLaw`, `approxRealizableCornerLaw_map_val`,
  `approxCokerProcessLaw_map_prefixProj_of_le`, `approxCokerProcessLaw_map_eval_of_le`.
* Consecutive-horizon bound and Theorem 2:
  `exists_theta_probTvDist_approxRealizableCornerLaw_succ_le`,
  `exists_theta_probTvDist_approxCokerProcessLaw_succ_le`,
  `exists_theta_probTvDist_approxRealizableCornerLaw_le`,
  `exists_theta_probTvDist_approxCokerProcessLaw_le`,
  `tendsto_probTvDist_approxRealizableCornerLaw`, `tendsto_probTvDist_approxCokerProcessLaw`.
* Asymptotic distribution universality (Section 1.1 unnumbered Theorem and Section 2.1 Corollary 1):
  `tendsto_probTvDist_iid_realizableCornerProcess`, `tendsto_probTvDist_iid_cokerCornerProcess`,
  `tendsto_iid_matrixCoker_equiv_cohenLenstraLocalWeight`,
  `tendsto_iidMatMeasure_matrixCoker_equiv_cohenLenstraLocalWeight`.
* Almost-sure ergodic universality (Theorem 1 / Equation (1.5)
  and Section 2.1 Corollary 2 / Equation (2.6)):
  `ae_tendsto_cesaro_iid_realizableCornerProcess_indicator`,
  `ae_tendsto_cesaro_iid_cokerCornerProcess_singleton`,
  `ae_tendsto_cesaro_iid_cokerCornerProcess_modClass`,
  `ae_tendsto_cesaro_iid_matrixCoker_equiv`, `ae_tendsto_cesaro_iid_matrixCoker_ite`.
* Non-field local-ring joint non-vacuity witness on `ZMod 4`: `zmod4HalfLaw`,
  `isLocalRing_zmod4`, `not_isField_zmod4`, `zmod4HalfLaw_ne_uniformFinMeasure`,
  `notSupportedOnAddSubgroupCoset_zmod4HalfLaw`, `zmod4_nonfield_dynamic_universality_witness`.
* Sharpness and universality witness on `GaloisField 2 3` ($\mathbb{F}_8$): `f8Subspace`,
  `f8SubspaceLaw`, `notSupportedOnIdealOrUnitSubringCoset_f8SubspaceLaw`,
  `not_notSupportedOnAddSubgroupCoset_f8SubspaceLaw`, `f8_sharpness_universality_witness`.

## Source correspondence

In Nikita Lvov, *A dynamic point of view on universality for random matrices over finite local
rings* (`arXiv:2609.10894v1`, `ErgodicUniversalityFinal.tex`):

* Section 1.1: unnumbered Theorem (lines 184–187, `tendsto_probTvDist_iid_cokerCornerProcess`,
  `tendsto_iid_matrixCoker_equiv_cohenLenstraLocalWeight`) and Theorem 1 / Equation (1.5)
  (lines 192–200, `ae_tendsto_cesaro_iid_matrixCoker_equiv`).
* Section 2: Lemma 1 (lines 256–283, `exists_theta_probTvDist_cokerCornerPrefix_le`),
  process definitions $X_n$ and $X_\infty$ (lines 291–307, `approxCokerProcessLaw`,
  `iidCokerProcessLaw`), Corollary / Equation (2.3) (lines 308–313,
  `exists_theta_probTvDist_approxCokerProcessLaw_succ_le`), and Theorem 2 / Equation (2.4)
  (lines 316–323, `exists_theta_probTvDist_approxCokerProcessLaw_le`,
  `tendsto_probTvDist_approxCokerProcessLaw`).
* Section 2.1: Corollary 1 (lines 346–348, `tendsto_probTvDist_iid_cokerCornerProcess`) and
  Corollary 2 / Equation (2.6) (lines 381–388,
  `ae_tendsto_cesaro_iid_cokerCornerProcess_modClass`, `ae_tendsto_cesaro_iid_matrixCoker_equiv`).

## Formalization Notes

* We make explicit the paper's standing `[CommRing R]` convention.
* Corner-cokernel invariance under the unitriangular orbit quotient map $t$ uses the transposed
  left action $(L, U) \mapsto L^{\mathsf{T}} M U$ (`UnitriangularOrbit`), under which
  `orbitCornerPrefix` is well-defined and Equation (2.2) (lines 233–253) holds.
* Universality holds under the sharp condition `NotSupportedOnIdealOrUnitSubringCoset ξ` (avoiding
  cosets of proper ideals and unit-multiples of proper unital subrings), excluding the
  $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ coset counterexample while strictly generalizing
  `NotSupportedOnAddSubgroupCoset` as witnessed on $\mathbb{F}_8$ (`GaloisField 2 3`,
  `f8_sharpness_universality_witness`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2609_10894

/-! ### 1. Orbit-to-corner-prefix map and one-step Markov total-variation bound -/

section OrbitCornerPrefix

private lemma isProb_map_of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma realizableCokerOfMatrix_submatrix_finCongr {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] {n m₁ m₂ u : ℕ} (B : Matrix (Fin n) (Fin m₂) R) (h₁₂ : m₁ = m₂)
    (hm₂ : m₂ = n + u) :
    realizableCokerOfMatrix (u := u) (B.submatrix id (finCongr h₁₂)) (h₁₂.trans hm₂) =
      realizableCokerOfMatrix (u := u) B hm₂ := by
  subst h₁₂; rfl

private noncomputable def matrixCornerPrefix (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (n u : ℕ) (A : Matrix (Fin n) (Fin (n + u)) R) : Fin (n + 1) → RealizableCoker R u :=
  fun j ↦ realizableCokerOfMatrix (u := u)
    (cornerMatrix A j.1 (j.1 + u) (Nat.le_of_lt_succ j.2)
      (Nat.add_le_add_right (Nat.le_of_lt_succ j.2) u)) rfl

private lemma matrixCornerPrefix_last {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    (n u : ℕ) (A : Matrix (Fin n) (Fin (n + u)) R) :
    matrixCornerPrefix R n u A (Fin.last n) = realizableCokerOfMatrix A := by
  dsimp only [matrixCornerPrefix]; congr 1

private lemma matrixCornerPrefix_infCornerMatrix {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] (n u : ℕ) (M : InfMatrix R) :
    matrixCornerPrefix R n u (infCornerMatrix n (n + u) M) =
      prefixProj (RealizableCoker R u) (n + 1) (realizableCornerProcess R u M) := by
  funext j; simp only [matrixCornerPrefix, prefixProj_apply, realizableCornerProcess_apply]; congr 1

/-- Deterministic map sending a `Tᵀ \ Mat / T` orbit of an `(n + 1) × (n + u + 1)` matrix to the
tuple `(coker(B_{0, u}), …, coker(B_{n + 1, n + 1 + u}))` of top-left corner cokernel classes in
`RealizableCoker R u`. -/
noncomputable def orbitCornerPrefix (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (n u : ℕ) : UnitriangularOrbit R (n + 1) (n + u + 1) → (Fin (n + 2) → RealizableCoker R u) :=
  fun o ↦ Quotient.liftOn o
    (fun B (k : Fin (n + 2)) ↦ realizableCokerOfMatrix (u := u)
      (cornerMatrix B k.1 (k.1 + u) (Nat.le_of_lt_succ k.2) (by omega)) rfl)
    fun B₁ B₂ hrel ↦ funext fun k ↦ Subtype.ext <| by
      rw [realizableCokerOfMatrix_val, realizableCokerOfMatrix_val]
      exact cornerMatrix_modClass_invariant_of_unitriangularOrbit
        (unitriangularOrbitMap_eq_iff.mpr hrel)
        k.1 (Nat.le_of_lt_succ k.2) (k.1 + u) (by omega)

/-- Definitional unfolding of `orbitCornerPrefix`. -/
theorem orbitCornerPrefix_def (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] (n u : ℕ)
    (o : UnitriangularOrbit R (n + 1) (n + u + 1)) :
    orbitCornerPrefix R n u o = Quotient.liftOn o
      (fun B (k : Fin (n + 2)) ↦ realizableCokerOfMatrix (u := u)
        (cornerMatrix B k.1 (k.1 + u) (Nat.le_of_lt_succ k.2) (by omega)) rfl)
      (fun B₁ B₂ hrel ↦ funext fun k ↦ Subtype.ext <| by
        rw [realizableCokerOfMatrix_val, realizableCokerOfMatrix_val]
        exact cornerMatrix_modClass_invariant_of_unitriangularOrbit
          (unitriangularOrbitMap_eq_iff.mpr hrel)
          k.1 (Nat.le_of_lt_succ k.2) (k.1 + u) (by omega)) := by
  rfl

/-- Evaluation of `orbitCornerPrefix` on the orbit of a matrix `B` at coordinate `k`. -/
@[simp, grind =]
theorem orbitCornerPrefix_mk (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] (n u : ℕ)
    (B : Matrix (Fin (n + 1)) (Fin (n + u + 1)) R) (k : Fin (n + 2)) :
    orbitCornerPrefix R n u (unitriangularOrbitMap B) k =
      realizableCokerOfMatrix (u := u)
        (cornerMatrix B k.1 (k.1 + u) (Nat.le_of_lt_succ k.2) (by omega)) rfl := by
  rfl

private lemma orbitCornerPrefix_borderMat {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    (n u : ℕ) (A : Matrix (Fin n) (Fin (n + u)) R) (v : Fin n → R) (w : Fin (n + u) → R)
    (c : R) :
    orbitCornerPrefix R n u (unitriangularOrbitMap (borderMat A v w c)) =
      Fin.snoc (α := fun _ ↦ RealizableCoker R u) (matrixCornerPrefix R n u A)
        (realizableCokerOfMatrix (u := u) (borderMat A v w c) (by omega)) := by
  funext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp only [Fin.snoc_last, orbitCornerPrefix_mk, Fin.val_last]
    have hsub : cornerMatrix (borderMat A v w c) (n + 1) ((n + 1) + u) le_rfl (by omega) =
        (borderMat A v w c).submatrix id (finCongr (by omega : (n + 1) + u = n + u + 1)) := by
      ext r col; rfl
    rw [hsub]
    exact realizableCokerOfMatrix_submatrix_finCongr (u := u) (borderMat A v w c)
      (by omega : (n + 1) + u = n + u + 1) (by omega)
  · simp only [Fin.snoc_castSucc, orbitCornerPrefix_mk, Fin.val_castSucc, matrixCornerPrefix]
    suffices hmat : cornerMatrix (borderMat A v w c) j.1 (j.1 + u) (by omega) (by omega) =
        cornerMatrix A j.1 (j.1 + u) (Nat.le_of_lt_succ j.2)
          (Nat.add_le_add_right (Nat.le_of_lt_succ j.2) u) by
      rw [hmat]
    ext r col
    exact borderMat_castSucc_castSucc A v w c (Fin.castLE (Nat.le_of_lt_succ j.2) r)
      (Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ j.2) u) col)

/-- Pushing `iidBorderOrbitLaw ξ n u` forward along `orbitCornerPrefix R n u` yields the
`(n + 2)`-step prefix law of `realizableCornerProcess R u` under `infMatrixMeasure ξ`. -/
theorem iidBorderOrbitLaw_map_orbitCornerPrefix (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (n u : ℕ) :
    (iidBorderOrbitLaw ξ n u).map (orbitCornerPrefix R n u) =
      ((infMatrixMeasure ξ).map (realizableCornerProcess R u)).map
        (prefixProj (RealizableCoker R u) (n + 2)) := by
  have horb : Measurable (orbitCornerPrefix R n u) := fun _ _ ↦ trivial
  have hmap1 : Measurable (fun M : InfMatrix R ↦
      unitriangularOrbitMap (infCornerMatrix (n + 1) (n + u + 1) M)) :=
    (show Measurable (unitriangularOrbitMap :
        Matrix (Fin (n + 1)) (Fin (n + u + 1)) R → UnitriangularOrbit R (n + 1) (n + u + 1)) from
      fun _ _ ↦ (Set.toFinite _).measurableSet).comp
      (measurable_infCornerMatrix (n + 1) (n + u + 1))
  rw [← infMatrixMeasure_map_unitriangularOrbitMap_infCornerMatrix ξ n u,
    Measure.map_map horb hmap1,
    Measure.map_map (measurable_prefixProj (n + 2)) (measurable_realizableCornerProcess R u)]
  congr 1; funext M k
  simp only [Function.comp_apply, orbitCornerPrefix_mk, prefixProj_apply,
    realizableCornerProcess_apply]
  congr 1

private lemma prod_uniform_border_map_snoc_eq_oneStepMarkovPrefix {R : Type*} [CommRing R]
    [IsLocalRing R] [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R] (n u : ℕ)
    (μA : Measure (Matrix (Fin n) (Fin (n + u)) R)) [IsProbabilityMeasure μA] :
    (μA.prod (uniformFinMeasure ((Fin n → R) × (Fin (n + u) → R) × R))).map
        (fun p ↦ Fin.snoc (α := fun _ ↦ RealizableCoker R u) (matrixCornerPrefix R n u p.1)
          (realizableCokerOfMatrix (u := u) (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2) (by omega))) =
      oneStepMarkovPrefix (cokerTransitionKernel R u) (μA.map (matrixCornerPrefix R n u)) := by
  let Mat := Matrix (Fin n) (Fin (n + u)) R; let Bor := (Fin n → R) × (Fin (n + u) → R) × R
  let μB := uniformFinMeasure Bor; let κ := cokerTransitionKernel R u
  let pref := matrixCornerPrefix R n u
  let Φ : Mat × Bor → (Fin (n + 1) → RealizableCoker R u) × RealizableCoker R u := fun p ↦
    (pref p.1, realizableCokerOfMatrix (u := u) (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2) (by omega))
  have hpref : Measurable pref := fun s _ ↦ (Set.toFinite (pref ⁻¹' s)).measurableSet
  have hΦ : Measurable Φ := fun s _ ↦ (Set.toFinite (Φ ⁻¹' s)).measurableSet
  have hsnoc : Measurable (fun p : (Fin (n + 1) → RealizableCoker R u) × RealizableCoker R u ↦
      Fin.snoc (α := fun _ ↦ RealizableCoker R u) p.1 p.2) :=
    measurable_pi_iff.mpr (Fin.lastCases
      (by simp only [Fin.snoc_last]; exact measurable_snd)
      fun j ↦ by simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst)
  have : IsProbabilityMeasure (μA.map pref) := isProb_map_of_measurable hpref
  have : IsProbabilityMeasure ((μA.prod μB).map Φ) := isProb_map_of_measurable hΦ
  have hcomp : (μA.prod μB).map Φ =
      (μA.map pref) ⊗ₘ κ.comap (fun w : Fin (n + 1) → RealizableCoker R u ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n)) := by
    refine Measure.ext_of_singleton fun ⟨w, y⟩ ↦ ?_
    rw [Measure.map_apply hΦ (measurableSet_singleton (w, y)),
      Measure.prod_apply ((Set.toFinite (Φ ⁻¹' {(w, y)})).measurableSet),
      ← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton w) (measurableSet_singleton y),
      Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton y)),
      Kernel.comap_apply, Measure.map_apply hpref (measurableSet_singleton w), smul_eq_mul,
      mul_comm]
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
          show pref A (Fin.last n) = realizableCokerOfMatrix A from matrixCornerPrefix_last n u A,
          cokerTransitionKernel_eq_of_matrix A,
          Measure.map_apply hmeas_b (measurableSet_singleton y)]
      · have hpre_empty : Prod.mk A ⁻¹' (Φ ⁻¹' {(w, y)}) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ hb ↦
            hAw (congrArg Prod.fst (Set.mem_singleton_iff.mp hb))
        rw [hpre_empty, measure_empty, Set.indicator_of_notMem hAw]
    rw [Set.singleton_prod_singleton, lintegral_congr hslice,
      lintegral_indicator_const ((Set.toFinite (pref ⁻¹' {w})).measurableSet)]
  rw [oneStepMarkovPrefix_eq_compProd, ← hcomp, Measure.map_map hsnoc hΦ]
  rfl

/-- Pushing `unifBorderOrbitLaw ξ n u` forward along `orbitCornerPrefix R n u` yields the one-step
Markov extension `oneStepMarkovPrefix (cokerTransitionKernel R u)` of the `(n + 1)`-step prefix law
of `realizableCornerProcess R u`. -/
theorem unifBorderOrbitLaw_map_orbitCornerPrefix (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (n u : ℕ) :
    (unifBorderOrbitLaw ξ n u).map (orbitCornerPrefix R n u) =
      oneStepMarkovPrefix (cokerTransitionKernel R u)
        (((infMatrixMeasure ξ).map (realizableCornerProcess R u)).map
          (prefixProj (RealizableCoker R u) (n + 1))) := by
  let : Fintype R := Fintype.ofFinite R
  have : Nonempty R := ⟨0⟩
  let Bor := (Fin n → R) × (Fin (n + u) → R) × R
  let μA := (infMatrixMeasure ξ).map (infCornerMatrix n (n + u))
  have : IsProbabilityMeasure μA :=
    isProb_map_of_measurable (measurable_infCornerMatrix n (n + u))
  have hmat_eq : (iidMatMeasure ξ n (n + u)).map matOfPair = μA := by
    dsimp only [μA]; rw [iidMatMeasure_def, infMatrixMeasure_map_infCornerMatrix]; rfl
  have horb : Measurable (orbitCornerPrefix R n u) := fun _ _ ↦ trivial
  have hbor_pair : Measurable (fun p : (Fin n × Fin (n + u) → R) × Bor ↦
      unitriangularOrbitMap (borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hm_matOfPair : Measurable (matOfPair :
      (Fin n × Fin (n + u) → R) → Matrix (Fin n) (Fin (n + u)) R) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hsnoc_mat : Measurable (fun p : Matrix (Fin n) (Fin (n + u)) R × Bor ↦
      Fin.snoc (α := fun _ ↦ RealizableCoker R u) (matrixCornerPrefix R n u p.1)
        (realizableCokerOfMatrix (u := u) (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2) (by omega))) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hpref_meas : Measurable (matrixCornerPrefix R n u) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hpref_eq : μA.map (matrixCornerPrefix R n u) =
      ((infMatrixMeasure ξ).map (realizableCornerProcess R u)).map
        (prefixProj (RealizableCoker R u) (n + 1)) := by
    dsimp only [μA]
    rw [Measure.map_map hpref_meas (measurable_infCornerMatrix n (n + u)),
      Measure.map_map (measurable_prefixProj (n + 1)) (measurable_realizableCornerProcess R u)]
    congr 1; funext M; exact matrixCornerPrefix_infCornerMatrix n u M
  rw [unifBorderOrbitLaw_def, Measure.map_map horb hbor_pair]
  have hcomp_eq : (orbitCornerPrefix R n u ∘ fun p : (Fin n × Fin (n + u) → R) × Bor ↦
      unitriangularOrbitMap (borderMat (matOfPair p.1) p.2.1 p.2.2.1 p.2.2.2)) =
      (fun p : Matrix (Fin n) (Fin (n + u)) R × Bor ↦
        Fin.snoc (α := fun _ ↦ RealizableCoker R u) (matrixCornerPrefix R n u p.1)
          (realizableCokerOfMatrix (u := u) (borderMat p.1 p.2.1 p.2.2.1 p.2.2.2) (by omega))) ∘
        Prod.map matOfPair id := by
    funext ⟨x, v, w, c⟩; exact orbitCornerPrefix_borderMat n u (matOfPair x) v w c
  rw [hcomp_eq, ← Measure.map_map hsnoc_mat (hm_matOfPair.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hm_matOfPair measurable_id, Measure.map_id, hmat_eq,
    prod_uniform_border_map_snoc_eq_oneStepMarkovPrefix n u μA, hpref_eq]

/-- Exponential one-step Markov prefix total-variation bound on `RealizableCoker R u`: for any
finite commutative local ring `R` and probability measure `ξ` not supported on any coset of a
proper ideal or a unit-multiple of a proper unital subring, there exists `θ ∈ [0, 1)` depending
only on `(R, ξ)` such that for every `u : ℕ`, there is `C ≥ 0` bounding the total-variation
distance between the `(n + 2)`-step prefix law of `realizableCornerProcess R u` and the one-step
`cokerTransitionKernel R u` extension of its `(n + 1)`-step prefix law by `C * θ ^ n`. -/
theorem exists_theta_probTvDist_realizableCornerPrefix_le
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ u : ℕ, ∃ C ≥ 0, ∀ n : ℕ,
      probTvDist
        (((infMatrixMeasure ξ).map (realizableCornerProcess R u)).map
          (prefixProj (RealizableCoker R u) (n + 2)))
        (oneStepMarkovPrefix (cokerTransitionKernel R u)
          (((infMatrixMeasure ξ).map (realizableCornerProcess R u)).map
            (prefixProj (RealizableCoker R u) (n + 1)))) ≤ C * θ ^ n := by
  obtain ⟨θ, hθ0, hθ1, hmix⟩ := exists_theta_probTvDist_unitriangularOrbit_border_le R ξ hξ
  refine ⟨θ, ⟨hθ0, hθ1⟩, fun u ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hmix u
  refine ⟨C, hC0, fun n ↦ ?_⟩
  rw [← iidBorderOrbitLaw_map_orbitCornerPrefix R ξ n u,
    ← unifBorderOrbitLaw_map_orbitCornerPrefix R ξ n u]
  exact (probTvDist_map_le (iidBorderOrbitLaw ξ n u) (unifBorderOrbitLaw ξ n u)
    (fun _ _ ↦ trivial)).trans (hC n)

private def valPrefix {R : Type*} [CommRing R] [IsLocalRing R] {u : ℕ} (m : ℕ)
    (w : Fin m → RealizableCoker R u) : Fin m → FinModIsoClass R :=
  fun i ↦ (w i).1

private lemma measurable_valPrefix {R : Type*} [CommRing R] [IsLocalRing R] {u : ℕ} (m : ℕ) :
    Measurable (valPrefix (R := R) (u := u) m) :=
  measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)

private lemma oneStepMarkovPrefix_map_valPrefix (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] (u n : ℕ) (μ : Measure (Fin (n + 1) → RealizableCoker R u)) :
    (oneStepMarkovPrefix (cokerTransitionKernel R u) μ).map (valPrefix (n + 2)) =
      oneStepMarkovPrefix (cokerTransitionKernelClass R u) (μ.map (valPrefix (n + 1))) := by
  ext s hs
  rw [Measure.map_apply (measurable_valPrefix (n + 2)) hs, oneStepMarkovPrefix_def,
    oneStepMarkovPrefix_def,
    Measure.bind_apply (hs.preimage (measurable_valPrefix (n + 2))) (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_valPrefix (n + 1))]
  refine lintegral_congr fun w ↦ ?_
  have hsnoc_r : Measurable (fun y : RealizableCoker R u ↦
      Fin.snoc (α := fun _ ↦ RealizableCoker R u) w y) :=
    measurable_pi_iff.mpr (Fin.lastCases
      (by simp only [Fin.snoc_last]; exact measurable_id')
      fun j ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const)
  have hsnoc_c : Measurable (fun z : FinModIsoClass R ↦
      Fin.snoc (α := fun _ ↦ FinModIsoClass R) (valPrefix (n + 1) w) z) :=
    measurable_pi_iff.mpr (Fin.lastCases
      (by simp only [Fin.snoc_last]; exact measurable_id')
      fun j ↦ by simp only [Fin.snoc_castSucc]; exact measurable_const)
  rw [oneStepMarkovKernel_apply, oneStepMarkovKernel_apply,
    show valPrefix (n + 1) w (Fin.last n) = (w (Fin.last n)).1 from rfl,
    ← cokerTransitionKernel_map_val R u (w (Fin.last n)),
    Measure.map_map hsnoc_c measurable_subtype_coe,
    ← Measure.map_apply (measurable_valPrefix (n + 2)) hs,
    Measure.map_map (measurable_valPrefix (n + 2)) hsnoc_r]
  refine congrArg (fun f ↦ ((cokerTransitionKernel R u (w (Fin.last n))).map f) s) ?_
  funext y; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [valPrefix]

/-- Path-space measurability of `cokerCornerProcess R u`. -/
@[fun_prop]
theorem measurable_cokerCornerProcess_path (R : Type*) [CommRing R] [Finite R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (u : ℕ) :
    Measurable (cokerCornerProcess R u : InfMatrix R → (ℕ → FinModIsoClass R)) :=
  measurable_pi_iff.mpr (measurable_cokerCornerProcess R u)

/-- Exponential one-step Markov prefix total-variation bound on `FinModIsoClass R` between
`(coker(M_{0, u}), …, coker(M_{n, n + u}), coker(M_{n + 1, n + u + 1}))` and
`(coker(M_{0, u}), …, coker(M_{n, n + u}), Δ_u coker(M_{n, n + u}))`, with rate `θ ∈ [0, 1)`
depending only on `(R, ξ)`. -/
theorem exists_theta_probTvDist_cokerCornerPrefix_le
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ u : ℕ, ∃ C ≥ 0, ∀ n : ℕ,
      probTvDist
        (((infMatrixMeasure ξ).map (cokerCornerProcess R u)).map
          (prefixProj (FinModIsoClass R) (n + 2)))
        (oneStepMarkovPrefix (cokerTransitionKernelClass R u)
          (((infMatrixMeasure ξ).map (cokerCornerProcess R u)).map
            (prefixProj (FinModIsoClass R) (n + 1)))) ≤ C * θ ^ n := by
  obtain ⟨θ, hθ, hstep⟩ := exists_theta_probTvDist_realizableCornerPrefix_le R ξ hξ
  refine ⟨θ, hθ, fun u ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hstep u
  refine ⟨C, hC0, fun n ↦ ?_⟩
  have hpre_eq : ∀ m : ℕ,
      (((infMatrixMeasure ξ).map (realizableCornerProcess R u)).map
        (prefixProj (RealizableCoker R u) m)).map (valPrefix m) =
      ((infMatrixMeasure ξ).map (cokerCornerProcess R u)).map
        (prefixProj (FinModIsoClass R) m) := fun m ↦ by
    rw [Measure.map_map (measurable_valPrefix m) (measurable_prefixProj m),
      Measure.map_map ((measurable_valPrefix m).comp (measurable_prefixProj m))
        (measurable_realizableCornerProcess R u),
      Measure.map_map (measurable_prefixProj m) (measurable_cokerCornerProcess_path R u)]
    congr 1; ext M i; exact realizableCornerProcess_val R u M i.1
  have : IsProbabilityMeasure ((infMatrixMeasure ξ).map (realizableCornerProcess R u)) :=
    isProb_map_of_measurable (measurable_realizableCornerProcess R u)
  have : IsProbabilityMeasure (((infMatrixMeasure ξ).map (realizableCornerProcess R u)).map
      (prefixProj (RealizableCoker R u) (n + 2))) :=
    isProb_map_of_measurable (measurable_prefixProj (n + 2))
  have : IsProbabilityMeasure (((infMatrixMeasure ξ).map (realizableCornerProcess R u)).map
      (prefixProj (RealizableCoker R u) (n + 1))) :=
    isProb_map_of_measurable (measurable_prefixProj (n + 1))
  rw [← hpre_eq (n + 2), ← hpre_eq (n + 1), ← oneStepMarkovPrefix_map_valPrefix R u n]
  exact (probTvDist_map_le _ _ (measurable_valPrefix (n + 2))).trans (hC n)

end OrbitCornerPrefix

/-! ### 2. Process laws $X_\infty$ and $X_n$ -/

section ProcessLaws

/-- Law of the realizable corner cokernel process $X_\infty$ on `ℕ → RealizableCoker R u` under
`infMatrixMeasure ξ`. -/
noncomputable def iidRealizableCornerLaw (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] (ξ : Measure R) (u : ℕ) : Measure (ℕ → RealizableCoker R u) :=
  (infMatrixMeasure ξ).map (realizableCornerProcess R u)

/-- Definitional unfolding of `iidRealizableCornerLaw`. -/
theorem iidRealizableCornerLaw_def (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] (ξ : Measure R) (u : ℕ) :
    iidRealizableCornerLaw R ξ u = (infMatrixMeasure ξ).map (realizableCornerProcess R u) := by rfl

/-- `iidRealizableCornerLaw R ξ u` is a probability measure whenever `ξ` is. -/
instance instIsProbabilityMeasureIidRealizableCornerLaw (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (u : ℕ) :
    IsProbabilityMeasure (iidRealizableCornerLaw R ξ u) := by
  rw [iidRealizableCornerLaw_def]
  exact isProb_map_of_measurable (measurable_realizableCornerProcess R u)

/-- Law of the horizon-`n` Markov approximation process $X_n$ on `ℕ → RealizableCoker R u`,
agreeing with `iidRealizableCornerLaw R ξ u` through step `n` and evolving via
`cokerTransitionKernel R u` thereafter. -/
noncomputable def approxRealizableCornerLaw (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] (ξ : Measure R) (u n : ℕ) : Measure (ℕ → RealizableCoker R u) :=
  extendMarkovLaw (cokerTransitionKernel R u) (iidRealizableCornerLaw R ξ u) n

/-- Definitional unfolding of `approxRealizableCornerLaw`. -/
theorem approxRealizableCornerLaw_def (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] (ξ : Measure R) (u n : ℕ) :
    approxRealizableCornerLaw R ξ u n =
      extendMarkovLaw (cokerTransitionKernel R u) (iidRealizableCornerLaw R ξ u) n := by rfl

/-- `approxRealizableCornerLaw R ξ u n` is a probability measure whenever `ξ` is. -/
instance instIsProbabilityMeasureApproxRealizableCornerLaw (R : Type*) [CommRing R]
    [IsLocalRing R] [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (u n : ℕ) :
    IsProbabilityMeasure (approxRealizableCornerLaw R ξ u n) := by
  rw [approxRealizableCornerLaw_def]; infer_instance

/-- Law of the corner cokernel process $X_\infty = (\mathrm{coker}(\mathcal{M}_{i, i + u}))_{i}$
on `ℕ → FinModIsoClass R` under `infMatrixMeasure ξ`. -/
noncomputable def iidCokerProcessLaw (R : Type*) [CommRing R] [Finite R] [MeasurableSpace R]
    (ξ : Measure R) (u : ℕ) : Measure (ℕ → FinModIsoClass R) :=
  (infMatrixMeasure ξ).map (cokerCornerProcess R u)

/-- Definitional unfolding of `iidCokerProcessLaw`. -/
theorem iidCokerProcessLaw_def (R : Type*) [CommRing R] [Finite R] [MeasurableSpace R]
    (ξ : Measure R) (u : ℕ) :
    iidCokerProcessLaw R ξ u = (infMatrixMeasure ξ).map (cokerCornerProcess R u) := by rfl

/-- `iidCokerProcessLaw R ξ u` is a probability measure whenever `ξ` is. -/
instance instIsProbabilityMeasureIidCokerProcessLaw (R : Type*) [CommRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) [IsProbabilityMeasure ξ]
    (u : ℕ) : IsProbabilityMeasure (iidCokerProcessLaw R ξ u) := by
  rw [iidCokerProcessLaw_def]
  exact isProb_map_of_measurable (measurable_cokerCornerProcess_path R u)

/-- Law of the horizon-`n` Markov approximation process $X_n$ on `ℕ → FinModIsoClass R`, agreeing
with `iidCokerProcessLaw R ξ u` through step `n` and evolving via `cokerTransitionKernelClass R u`
thereafter. -/
noncomputable def approxCokerProcessLaw (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] (ξ : Measure R) (u n : ℕ) : Measure (ℕ → FinModIsoClass R) :=
  extendMarkovLaw (cokerTransitionKernelClass R u) (iidCokerProcessLaw R ξ u) n

/-- Definitional unfolding of `approxCokerProcessLaw`. -/
theorem approxCokerProcessLaw_def (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] (ξ : Measure R) (u n : ℕ) :
    approxCokerProcessLaw R ξ u n =
      extendMarkovLaw (cokerTransitionKernelClass R u) (iidCokerProcessLaw R ξ u) n := by rfl

/-- `approxCokerProcessLaw R ξ u n` is a probability measure whenever `ξ` is. -/
instance instIsProbabilityMeasureApproxCokerProcessLaw (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (u n : ℕ) :
    IsProbabilityMeasure (approxCokerProcessLaw R ξ u n) := by
  rw [approxCokerProcessLaw_def]; infer_instance

private lemma measurable_valPath (R : Type*) [CommRing R] [IsLocalRing R] (u : ℕ) :
    Measurable (fun (ω : ℕ → RealizableCoker R u) (i : ℕ) ↦ (ω i).1) :=
  measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)

/-- Pushing `iidRealizableCornerLaw R ξ u` forward coordinatewise along `Subtype.val` recovers
`iidCokerProcessLaw R ξ u`. -/
theorem iidRealizableCornerLaw_map_val (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) (u : ℕ) :
    (iidRealizableCornerLaw R ξ u).map (fun ω i ↦ (ω i).1) = iidCokerProcessLaw R ξ u := by
  rw [iidRealizableCornerLaw_def, iidCokerProcessLaw_def,
    Measure.map_map (measurable_valPath R u) (measurable_realizableCornerProcess R u)]
  congr 1; ext M i; exact realizableCornerProcess_val R u M i

private lemma extendMarkovPrefix_map_valPath (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (u n : ℕ) (μ : Measure (Fin (n + 1) → RealizableCoker R u)) :
    (extendMarkovPrefix (cokerTransitionKernel R u) μ).map (fun ω i ↦ (ω i).1) =
      extendMarkovPrefix (cokerTransitionKernelClass R u) (μ.map (valPrefix (n + 1))) := by
  let vp := fun (ω : ℕ → RealizableCoker R u) (i : ℕ) ↦ (ω i).1
  have hvp : Measurable vp := measurable_valPath R u
  ext s hs
  rw [Measure.map_apply hvp hs, extendMarkovPrefix_def, extendMarkovPrefix_def,
    Measure.bind_apply (hs.preimage hvp) (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_valPrefix (n + 1))]
  refine lintegral_congr fun w ↦ ?_
  have hsp_r : Measurable (fun t : ℕ → RealizableCoker R u ↦ splicePrefixTail n (w, t)) :=
    (measurable_splicePrefixTail n).comp measurable_prodMk_left
  have hsp_c : Measurable
      (fun t' : ℕ → FinModIsoClass R ↦ splicePrefixTail n (valPrefix (n + 1) w, t')) :=
    (measurable_splicePrefixTail n).comp measurable_prodMk_left
  have hdir : (Measure.dirac (w (Fin.last n))).map Subtype.val =
      Measure.dirac ((valPrefix (n + 1) w) (Fin.last n)) := by
    ext t ht; rw [Measure.map_apply measurable_subtype_coe ht, Measure.dirac_apply' _ ht,
      Measure.dirac_apply' _ (ht.preimage measurable_subtype_coe)]; rfl
  have hcomm : vp ∘ (fun t : ℕ → RealizableCoker R u ↦ splicePrefixTail n (w, t)) =
      (fun t' : ℕ → FinModIsoClass R ↦ splicePrefixTail n (valPrefix (n + 1) w, t')) ∘ vp := by
    funext t; ext k; by_cases hk : k < n + 1
    · simp [vp, valPrefix, splicePrefixTail_apply_lt hk]
    · simp [vp, splicePrefixTail_apply_ge (Nat.not_lt.mp hk)]
  rw [extendMarkovKernel_apply, extendMarkovKernel_apply, ← hdir,
    ← Measure.markovChainLaw_map_comp (Measure.dirac (w (Fin.last n)))
      (cokerTransitionKernel R u) (cokerTransitionKernelClass R u) measurable_subtype_coe
      (cokerTransitionKernel_map_val R u),
    Measure.map_map hsp_c hvp, ← hcomm, ← Measure.map_map hvp hsp_r,
    Measure.map_apply hvp hs]

/-- Pushing `approxRealizableCornerLaw R ξ u n` forward coordinatewise along `Subtype.val` recovers
`approxCokerProcessLaw R ξ u n`. -/
theorem approxRealizableCornerLaw_map_val (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (ξ : Measure R) (u n : ℕ) :
    (approxRealizableCornerLaw R ξ u n).map (fun ω i ↦ (ω i).1) =
      approxCokerProcessLaw R ξ u n := by
  rw [approxRealizableCornerLaw_def, approxCokerProcessLaw_def, extendMarkovLaw_def,
    extendMarkovLaw_def, extendMarkovPrefix_map_valPath R u n]
  congr 1
  rw [← iidRealizableCornerLaw_map_val R ξ u,
    Measure.map_map (measurable_valPrefix (n + 1)) (measurable_prefixProj (n + 1)),
    Measure.map_map (measurable_prefixProj (n + 1)) (measurable_valPath R u)]; rfl

/-- Prefix agreement for `approxRealizableCornerLaw`: for every `i ≤ n`, the `(i + 1)`-coordinate
prefix of `approxRealizableCornerLaw R ξ u n` coincides with that of
`iidRealizableCornerLaw R ξ u`. -/
theorem approxRealizableCornerLaw_map_prefixProj_of_le (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] (ξ : Measure R) (u : ℕ) {i n : ℕ} (hin : i ≤ n) :
    (approxRealizableCornerLaw R ξ u n).map (prefixProj (RealizableCoker R u) (i + 1)) =
      (iidRealizableCornerLaw R ξ u).map (prefixProj (RealizableCoker R u) (i + 1)) := by
  rw [approxRealizableCornerLaw_def]
  exact map_prefixProj_extendMarkovLaw_of_le (cokerTransitionKernel R u)
    (iidRealizableCornerLaw R ξ u) (Nat.succ_le_succ hin)

/-- Prefix agreement for `approxCokerProcessLaw`: for every `i ≤ n`, the `(i + 1)`-coordinate
prefix of `approxCokerProcessLaw R ξ u n` coincides with that of `iidCokerProcessLaw R ξ u`. -/
theorem approxCokerProcessLaw_map_prefixProj_of_le (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] (ξ : Measure R) (u : ℕ) {i n : ℕ} (hin : i ≤ n) :
    (approxCokerProcessLaw R ξ u n).map (prefixProj (FinModIsoClass R) (i + 1)) =
      (iidCokerProcessLaw R ξ u).map (prefixProj (FinModIsoClass R) (i + 1)) := by
  rw [approxCokerProcessLaw_def]
  exact map_prefixProj_extendMarkovLaw_of_le (cokerTransitionKernelClass R u)
    (iidCokerProcessLaw R ξ u) (Nat.succ_le_succ hin)

/-- Pre-horizon coordinate marginal of `approxCokerProcessLaw`: for `i ≤ n`, coordinate `i` of
`X_n` has the exact corner cokernel law of `M_{i, i + u}`. -/
theorem approxCokerProcessLaw_map_eval_of_le_left (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) (u : ℕ) {i n : ℕ} (hin : i ≤ n) :
    (approxCokerProcessLaw R ξ u n).map (fun ω ↦ ω i) =
      (infMatrixMeasure ξ).map (fun M ↦ cokerCornerProcess R u M i) := by
  have hev : (fun ω : ℕ → FinModIsoClass R ↦ ω i) =
      (fun w : Fin (i + 1) → FinModIsoClass R ↦ w (Fin.last i)) ∘
        prefixProj (FinModIsoClass R) (i + 1) := rfl
  rw [hev, ← Measure.map_map (measurable_pi_apply (Fin.last i)) (measurable_prefixProj (i + 1)),
    approxCokerProcessLaw_map_prefixProj_of_le R ξ u hin,
    Measure.map_map (measurable_pi_apply (Fin.last i)) (measurable_prefixProj (i + 1)), ← hev,
    iidCokerProcessLaw_def,
    Measure.map_map (measurable_pi_apply i) (measurable_cokerCornerProcess_path R u)]; rfl

/-- Post-horizon coordinate marginal of `approxRealizableCornerLaw`: for `n ≤ i`, coordinate `i`
of `approxRealizableCornerLaw R ξ u n` has law
`((infMatrixMeasure ξ).map (fun M ↦ realizableCornerProcess R u M n)).bind
  (cokerTransitionKernel R u ^ (i - n))`. -/
theorem approxRealizableCornerLaw_map_eval_of_le (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) (u : ℕ) {n i : ℕ} (hni : n ≤ i) :
    (approxRealizableCornerLaw R ξ u n).map (fun ω ↦ ω i) =
      ((infMatrixMeasure ξ).map (fun M ↦ realizableCornerProcess R u M n)).bind
        (cokerTransitionKernel R u ^ (i - n) : Kernel _ _) := by
  rw [approxRealizableCornerLaw_def,
    map_eval_extendMarkovLaw_of_le (cokerTransitionKernel R u) (iidRealizableCornerLaw R ξ u) hni,
    iidRealizableCornerLaw_def,
    Measure.map_map (measurable_pi_apply n) (measurable_realizableCornerProcess R u)]; rfl

/-- Post-horizon coordinate marginal of `approxCokerProcessLaw`: for `n ≤ i`, coordinate `i` of
`X_n` has law $\Delta_u^{i - n} \mathrm{coker}(\mathcal{M}_{n, n + u})$. -/
theorem approxCokerProcessLaw_map_eval_of_le (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) (u : ℕ) {n i : ℕ} (hni : n ≤ i) :
    (approxCokerProcessLaw R ξ u n).map (fun ω ↦ ω i) =
      ((infMatrixMeasure ξ).map (fun M ↦ cokerCornerProcess R u M n)).bind
        (cokerTransitionKernelClass R u ^ (i - n) : Kernel _ _) := by
  rw [approxCokerProcessLaw_def,
    map_eval_extendMarkovLaw_of_le (cokerTransitionKernelClass R u) (iidCokerProcessLaw R ξ u) hni,
    iidCokerProcessLaw_def,
    Measure.map_map (measurable_pi_apply n) (measurable_cokerCornerProcess_path R u)]; rfl

end ProcessLaws

/-! ### 3. Consecutive-horizon bound and path-space total-variation convergence -/

section PathSpaceConvergence

/-- Consecutive Markov horizon approximations on `RealizableCoker R u` satisfy
`probTvDist (approxRealizableCornerLaw R ξ u n) (approxRealizableCornerLaw R ξ u (n + 1)) ≤
C * θ ^ n` with `θ ∈ [0, 1)` depending only on `(R, ξ)`. -/
theorem exists_theta_probTvDist_approxRealizableCornerLaw_succ_le
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ u : ℕ, ∃ C ≥ 0, ∀ n : ℕ,
      probTvDist (approxRealizableCornerLaw R ξ u n)
        (approxRealizableCornerLaw R ξ u (n + 1)) ≤ C * θ ^ n := by
  obtain ⟨θ, hθ, hstep⟩ := exists_theta_probTvDist_realizableCornerPrefix_le R ξ hξ
  refine ⟨θ, hθ, fun u ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hstep u
  exact ⟨C, hC0, fun n ↦ probTvDist_extendMarkovLaw_succ_le (cokerTransitionKernel R u)
    (iidRealizableCornerLaw R ξ u) n (hC n)⟩

/-- Consecutive Markov horizon approximations $X_n$ and $X_{n + 1}$ on `ℕ → FinModIsoClass R`
satisfy $d_{\mathrm{TV}}(X_n, X_{n + 1}) \le C \theta^n$ with $\theta \in [0, 1)$ depending only
on $(R, \xi)$. -/
theorem exists_theta_probTvDist_approxCokerProcessLaw_succ_le
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ u : ℕ, ∃ C ≥ 0, ∀ n : ℕ,
      probTvDist (approxCokerProcessLaw R ξ u n)
        (approxCokerProcessLaw R ξ u (n + 1)) ≤ C * θ ^ n := by
  obtain ⟨θ, hθ, hstep⟩ := exists_theta_probTvDist_cokerCornerPrefix_le R ξ hξ
  refine ⟨θ, hθ, fun u ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hstep u
  exact ⟨C, hC0, fun n ↦ probTvDist_extendMarkovLaw_succ_le (cokerTransitionKernelClass R u)
    (iidCokerProcessLaw R ξ u) n (hC n)⟩

/-- `approxRealizableCornerLaw R ξ u n` converges geometrically in total variation to
`iidRealizableCornerLaw R ξ u` at rate `θ ^ n` for `θ ∈ [0, 1)` depending only on `(R, ξ)`. -/
theorem exists_theta_probTvDist_approxRealizableCornerLaw_le
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ u : ℕ, ∃ C ≥ 0, ∀ n : ℕ,
      probTvDist (approxRealizableCornerLaw R ξ u n)
        (iidRealizableCornerLaw R ξ u) ≤ C * θ ^ n := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hstep⟩ := exists_theta_probTvDist_realizableCornerPrefix_le R ξ hξ
  refine ⟨θ, ⟨hθ0, hθ1⟩, fun u ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hstep u
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  exact ⟨C / (1 - θ), div_nonneg hC0 h1θ.le, fun n ↦
    probTvDist_extendMarkovLaw_le_geom (cokerTransitionKernel R u)
      (iidRealizableCornerLaw R ξ u) hC0 hθ0 hθ1 hC n⟩

/-- Exponential path-space total-variation convergence $d_{\mathrm{TV}}(X_n, X_\infty) \le
C \theta^n$ between `approxCokerProcessLaw R ξ u n` and `iidCokerProcessLaw R ξ u`, with
$\theta \in [0, 1)$ depending only on $(R, \xi)$. -/
theorem exists_theta_probTvDist_approxCokerProcessLaw_le
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ u : ℕ, ∃ C ≥ 0, ∀ n : ℕ,
      probTvDist (approxCokerProcessLaw R ξ u n) (iidCokerProcessLaw R ξ u) ≤ C * θ ^ n := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hstep⟩ := exists_theta_probTvDist_cokerCornerPrefix_le R ξ hξ
  refine ⟨θ, ⟨hθ0, hθ1⟩, fun u ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hstep u
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  exact ⟨C / (1 - θ), div_nonneg hC0 h1θ.le, fun n ↦
    probTvDist_extendMarkovLaw_le_geom (cokerTransitionKernelClass R u)
      (iidCokerProcessLaw R ξ u) hC0 hθ0 hθ1 hC n⟩

/-- Path-space total-variation limit `approxRealizableCornerLaw R ξ u n` to
`iidRealizableCornerLaw R ξ u` as `n → ∞`. -/
theorem tendsto_probTvDist_approxRealizableCornerLaw
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ) :
    Tendsto
      (fun n : ℕ ↦ probTvDist (approxRealizableCornerLaw R ξ u n) (iidRealizableCornerLaw R ξ u))
      atTop (𝓝 0) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hstep⟩ := exists_theta_probTvDist_realizableCornerPrefix_le R ξ hξ
  obtain ⟨C, hC0, hC⟩ := hstep u
  exact tendsto_probTvDist_extendMarkovLaw (cokerTransitionKernel R u)
    (iidRealizableCornerLaw R ξ u) hC0 hθ0 hθ1 hC

/-- Path-space total-variation limit $d_{\mathrm{TV}}(X_n, X_\infty) \to 0$ as $n \to \infty$ for
`approxCokerProcessLaw R ξ u n` and `iidCokerProcessLaw R ξ u`. -/
theorem tendsto_probTvDist_approxCokerProcessLaw
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ) :
    Tendsto
      (fun n : ℕ ↦ probTvDist (approxCokerProcessLaw R ξ u n) (iidCokerProcessLaw R ξ u))
      atTop (𝓝 0) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hstep⟩ := exists_theta_probTvDist_cokerCornerPrefix_le R ξ hξ
  obtain ⟨C, hC0, hC⟩ := hstep u
  exact tendsto_probTvDist_extendMarkovLaw (cokerTransitionKernelClass R u)
    (iidCokerProcessLaw R ξ u) hC0 hθ0 hθ1 hC

end PathSpaceConvergence

/-! ### 4. Asymptotic cokernel universality -/

section AsymptoticUniversality

/-- Dynamic asymptotic universality on `RealizableCoker R u`: the time-`i` marginal of
`realizableCornerProcess R u` under `infMatrixMeasure ξ` converges in total variation to
`cohenLenstraRealizableMeasure R u`. -/
theorem tendsto_probTvDist_iid_realizableCornerProcess
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ) :
    Tendsto (fun i : ℕ ↦
      probTvDist ((infMatrixMeasure ξ).map (fun M ↦ realizableCornerProcess R u M i))
        (cohenLenstraRealizableMeasure R u)) atTop (𝓝 0) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hstep⟩ := exists_theta_probTvDist_realizableCornerPrefix_le R ξ hξ
  obtain ⟨C, hC0, hC⟩ := hstep u
  have hlim := tendsto_probTvDist_map_eval_of_markov_approx
    (X_inf := iidRealizableCornerLaw R ξ u)
    (cokerTransitionKernel_invariant_cohenLenstraRealizableMeasure R u)
    (isAperiodic_cokerTransitionKernel R u) hC0 hθ0 hθ1 hC
  refine hlim.congr fun i ↦ ?_
  rw [iidRealizableCornerLaw_def,
    Measure.map_map (measurable_pi_apply i) (measurable_realizableCornerProcess R u)]
  rfl

/-- Asymptotic cokernel universality in total variation: for any finite commutative local ring `R`,
any probability measure `ξ` not supported on any coset of a proper ideal or a unit-multiple of a
proper unital subring, and any `u : ℕ`, the law of `coker(M_{i, i + u})` under
`infMatrixMeasure ξ` converges in total variation to the local Cohen–Lenstra measure
`cohenLenstraLocalMeasure R u`. -/
theorem tendsto_probTvDist_iid_cokerCornerProcess
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ) :
    Tendsto (fun i : ℕ ↦
      probTvDist ((infMatrixMeasure ξ).map (fun M ↦ cokerCornerProcess R u M i))
        (cohenLenstraLocalMeasure R u)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ probTvDist_nonneg _ _) (fun i ↦ ?_)
    (tendsto_probTvDist_iid_realizableCornerProcess R ξ hξ u)
  have hmap_i :
      ((infMatrixMeasure ξ).map (fun M ↦ realizableCornerProcess R u M i)).map Subtype.val =
        (infMatrixMeasure ξ).map (fun M ↦ cokerCornerProcess R u M i) := by
    rw [Measure.map_map measurable_subtype_coe (measurable_realizableCornerProcess_eval R u i)]
    congr 1; ext M; exact realizableCornerProcess_val R u M i
  have : IsProbabilityMeasure
      ((infMatrixMeasure ξ).map (fun M ↦ realizableCornerProcess R u M i)) :=
    isProb_map_of_measurable (measurable_realizableCornerProcess_eval R u i)
  rw [← hmap_i, ← cohenLenstraRealizableMeasure_map_val R u]
  exact probTvDist_map_le _ _ measurable_subtype_coe

/-- Asymptotic cokernel universality for individual module isomorphism types: for every finite
`R`-module `A`, the probability that the `n × (n + u)` top-left corner `M_{n, n + u}` of an
infinite i.i.d. `ξ`-random matrix has cokernel isomorphic to `A` converges as `n → ∞` to
`cohenLenstraLocalWeight R u A`. -/
theorem tendsto_iid_matrixCoker_equiv_cohenLenstraLocalWeight
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ)
    (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    Tendsto (fun n : ℕ ↦
      ((infMatrixMeasure ξ).map (infCornerMatrix n (n + u))).real
        {M | Nonempty (matrixCoker M ≃ₗ[R] A)})
      atTop (𝓝 (cohenLenstraLocalWeight R u A)) := by
  have : IsProbabilityMeasure (cohenLenstraLocalMeasure R u) :=
    isProbabilityMeasure_cohenLenstraLocalMeasure R u
  have hmass : (cohenLenstraLocalMeasure R u).real {modClass R A} =
      cohenLenstraLocalWeight R u A := by
    rw [cohenLenstraLocalMeasure_real_singleton, cohenLenstraLocalWeightClass_modClass]
  have hev : ∀ n : ℕ,
      ((infMatrixMeasure ξ).map (infCornerMatrix n (n + u))).real
        {M | Nonempty (matrixCoker M ≃ₗ[R] A)} =
      ((infMatrixMeasure ξ).map (fun M ↦ cokerCornerProcess R u M n)).real {modClass R A} :=
    fun n ↦ by
      have hf : Measurable (fun M : Matrix (Fin n) (Fin (n + u)) R ↦ modClass R (matrixCoker M)) :=
        fun _ _ ↦ (Set.toFinite _).measurableSet
      have hset : {M : Matrix (Fin n) (Fin (n + u)) R | Nonempty (matrixCoker M ≃ₗ[R] A)} =
          (fun M ↦ modClass R (matrixCoker M)) ⁻¹' {modClass R A} := by
        ext M; simp [modClass_eq_iff]
      rw [show (fun M : InfMatrix R ↦ cokerCornerProcess R u M n) =
          (fun M : Matrix (Fin n) (Fin (n + u)) R ↦ modClass R (matrixCoker M)) ∘
            infCornerMatrix n (n + u) from rfl,
        ← Measure.map_map hf (measurable_infCornerMatrix n (n + u)),
        measureReal_def, measureReal_def,
        Measure.map_apply hf (measurableSet_singleton (modClass R A)), hset]
  simp_rw [hev, ← hmass]; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_probTvDist_iid_cokerCornerProcess R ξ hξ u)
  have : IsProbabilityMeasure ((infMatrixMeasure ξ).map (fun M ↦ cokerCornerProcess R u M n)) :=
    isProb_map_of_measurable (measurable_cokerCornerProcess R u n)
  simpa [Real.norm_eq_abs] using abs_measureReal_sub_le_probTvDist
    ((infMatrixMeasure ξ).map (fun M ↦ cokerCornerProcess R u M n))
    (cohenLenstraLocalMeasure R u) (measurableSet_singleton (modClass R A))

/-- Finite-product `Measure.pi` matrix formulation of
`tendsto_iid_matrixCoker_equiv_cohenLenstraLocalWeight`. -/
theorem tendsto_iidMatMeasure_matrixCoker_equiv_cohenLenstraLocalWeight
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ)
    (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    Tendsto (fun n : ℕ ↦
      ((Measure.pi fun _ : Fin n × Fin (n + u) ↦ ξ).map matOfPair).real
        {M | Nonempty (matrixCoker M ≃ₗ[R] A)})
      atTop (𝓝 (cohenLenstraLocalWeight R u A)) := by
  refine (tendsto_iid_matrixCoker_equiv_cohenLenstraLocalWeight R ξ hξ u A).congr fun n ↦ ?_
  rw [infMatrixMeasure_map_infCornerMatrix]; rfl

end AsymptoticUniversality

/-! ### 5. Almost-sure Cesàro ergodic universality -/

section ErgodicUniversality

/-- Almost-sure Cesàro ergodic universality on `RealizableCoker R u`: for any set
`E : Set (RealizableCoker R u)`, the empirical average of `realizableCornerProcess R u M i ∈ E`
over `1 ≤ i ≤ N` converges almost surely under `infMatrixMeasure ξ` to
`(cohenLenstraRealizableMeasure R u).real E`. -/
theorem ae_tendsto_cesaro_iid_realizableCornerProcess_indicator
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ)
    (E : Set (RealizableCoker R u)) :
    ∀ᵐ M ∂infMatrixMeasure ξ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
        E.indicator (1 : RealizableCoker R u → ℝ) (realizableCornerProcess R u M i))
        atTop (𝓝 ((cohenLenstraRealizableMeasure R u).real E)) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hstep⟩ := exists_theta_probTvDist_realizableCornerPrefix_le R ξ hξ
  obtain ⟨C, hC0, hC⟩ := hstep u
  have hae := ae_tendsto_cesaro_Icc_indicator_of_markov_approx
    (X_inf := iidRealizableCornerLaw R ξ u)
    (cokerTransitionKernel_invariant_cohenLenstraRealizableMeasure R u) hC0 hθ0 hθ1 hC E
  rw [iidRealizableCornerLaw_def] at hae
  exact ae_of_ae_map (measurable_realizableCornerProcess R u).aemeasurable hae

/-- Almost-sure Cesàro ergodic universality for isomorphism classes (`FinModIsoClass R`):
for every `c : FinModIsoClass R`, the empirical frequency of `cokerCornerProcess R u M i = c` over
`1 ≤ i ≤ N` converges almost surely under `infMatrixMeasure ξ` to
`(cohenLenstraLocalMeasure R u).real {c}`. -/
theorem ae_tendsto_cesaro_iid_cokerCornerProcess_singleton
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ)
    (c : FinModIsoClass R) :
    ∀ᵐ M ∂infMatrixMeasure ξ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
        ({c} : Set (FinModIsoClass R)).indicator (1 : FinModIsoClass R → ℝ)
          (cokerCornerProcess R u M i))
        atTop (𝓝 ((cohenLenstraLocalMeasure R u).real {c})) := by
  by_cases hc : 0 ≤ cokerDimDiffClass R c + (u : ℤ)
  · let c₀ : RealizableCoker R u := ⟨c, hc⟩
    have hmass : (cohenLenstraRealizableMeasure R u).real {c₀} =
        (cohenLenstraLocalMeasure R u).real {c} :=
      cohenLenstraRealizableMeasure_real_singleton R u c₀
    filter_upwards [ae_tendsto_cesaro_iid_realizableCornerProcess_indicator R ξ hξ u {c₀}]
      with M hM
    rw [← hmass]; refine hM.congr fun N ↦ ?_; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : realizableCornerProcess R u M i = c₀
    · have hi' : cokerCornerProcess R u M i = c := by rw [← realizableCornerProcess_val, hi]
      rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hi),
        Set.indicator_of_mem (Set.mem_singleton_iff.mpr hi'), Pi.one_apply, Pi.one_apply]
    · have hi' : cokerCornerProcess R u M i ≠ c := fun heq ↦
        hi (Subtype.ext (by rw [realizableCornerProcess_val]; exact heq))
      rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hi),
        Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hi')]
  · have hmass0 : (cohenLenstraLocalMeasure R u).real {c} = 0 := by
      rw [← cohenLenstraRealizableMeasure_map_val R u, measureReal_def,
        Measure.map_apply measurable_subtype_coe (measurableSet_singleton c),
        show (Subtype.val : RealizableCoker R u → FinModIsoClass R) ⁻¹' {c} = ∅ by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro rfl; exact hc x.2,
        measure_empty, ENNReal.toReal_zero]
    rw [hmass0]; refine Eventually.of_forall fun M ↦ ?_
    have hind0 : ∀ i : ℕ,
        ({c} : Set (FinModIsoClass R)).indicator (1 : FinModIsoClass R → ℝ)
          (cokerCornerProcess R u M i) = 0 := fun i ↦ by
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
      rw [Set.mem_singleton_iff, ← realizableCornerProcess_val] at hmem
      exact hc (hmem ▸ (realizableCornerProcess R u M i).2)
    refine tendsto_const_nhds.congr fun N ↦ ?_; simp_rw [hind0]; simp

/-- Almost-sure Cesàro ergodic universality in isomorphism-class indicator form: for any finite
`R`-module `A`, the empirical frequency of `cokerCornerProcess R u M i = modClass R A` converges
almost surely under `infMatrixMeasure ξ` to `cohenLenstraLocalWeight R u A`. -/
theorem ae_tendsto_cesaro_iid_cokerCornerProcess_modClass
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ)
    (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    ∀ᵐ M ∂infMatrixMeasure ξ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
        ({modClass R A} : Set (FinModIsoClass R)).indicator (1 : FinModIsoClass R → ℝ)
          (cokerCornerProcess R u M i))
        atTop (𝓝 (cohenLenstraLocalWeight R u A)) := by
  have hmass : (cohenLenstraLocalMeasure R u).real {modClass R A} =
      cohenLenstraLocalWeight R u A := by
    rw [cohenLenstraLocalMeasure_real_singleton, cohenLenstraLocalWeightClass_modClass]
  rw [← hmass]
  exact ae_tendsto_cesaro_iid_cokerCornerProcess_singleton R ξ hξ u (modClass R A)

/-- Almost-sure Cesàro ergodic universality for infinite i.i.d. random matrices over finite
commutative local rings: for any probability measure `ξ` on `R` not supported on any coset of a
proper ideal or a unit-multiple of a proper unital subring, any `u : ℕ`, and any finite `R`-module
`A`, the empirical average of `Nonempty (matrixCoker (infCornerMatrix i (i + u) M) ≃ₗ[R] A)` over
`1 ≤ i ≤ N` converges almost surely under `infMatrixMeasure ξ` to
`cohenLenstraLocalWeight R u A`. -/
theorem ae_tendsto_cesaro_iid_matrixCoker_equiv
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ)
    (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    ∀ᵐ M ∂infMatrixMeasure ξ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
        {B : Matrix (Fin i) (Fin (i + u)) R | Nonempty (matrixCoker B ≃ₗ[R] A)}.indicator
          (1 : Matrix (Fin i) (Fin (i + u)) R → ℝ) (infCornerMatrix i (i + u) M))
        atTop (𝓝 (cohenLenstraLocalWeight R u A)) := by
  filter_upwards [ae_tendsto_cesaro_iid_cokerCornerProcess_modClass R ξ hξ u A] with M hM
  refine hM.congr fun N ↦ ?_; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  let S_i : Set (Matrix (Fin i) (Fin (i + u)) R) := {B | Nonempty (matrixCoker B ≃ₗ[R] A)}
  by_cases hi : infCornerMatrix i (i + u) M ∈ S_i
  · have hc : cokerCornerProcess R u M i = modClass R A := by
      rwa [cokerCornerProcess_def, modClass_eq_iff]
    rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hc), Set.indicator_of_mem hi,
      Pi.one_apply, Pi.one_apply]
  · have hc : cokerCornerProcess R u M i ≠ modClass R A := by
      rwa [cokerCornerProcess_def, ne_eq, modClass_eq_iff]
    rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hc), Set.indicator_of_notMem hi]

/-- Conditional `ite` formulation of almost-sure Cesàro ergodic universality, matching
`ae_tendsto_cesaro_uniform_coker_ite` in the uniform case. -/
theorem ae_tendsto_cesaro_iid_matrixCoker_ite
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    (ξ : Measure R) [IsProbabilityMeasure ξ] (hξ : NotSupportedOnIdealOrUnitSubringCoset ξ)
    (u : ℕ)
    (A : Type*) [AddCommGroup A] [Module R A] [Finite A] :
    ∀ᵐ M ∂infMatrixMeasure ξ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
        @ite ℝ (Nonempty (matrixCoker (infCornerMatrix i (i + u) M) ≃ₗ[R] A))
          (Classical.propDecidable _) 1 0)
        atTop (𝓝 (cohenLenstraLocalWeight R u A)) :=
  ae_tendsto_cesaro_iid_matrixCoker_equiv R ξ hξ u A

end ErgodicUniversality

/-! ### 6. Intended-domain joint non-vacuity witness on non-field local ring `ZMod 4` -/

section ZMod4Witness

/-- `ZMod 4` is a commutative local ring. -/
theorem isLocalRing_zmod4 : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))

/-- Local instance equipping `ZMod 4` with its local-ring structure. -/
local instance instIsLocalRingZMod4 : IsLocalRing (ZMod 4) := isLocalRing_zmod4

/-- `ZMod 4` is not a field (`2 ≠ 0` is a zero divisor). -/
theorem not_isField_zmod4 : ¬ IsField (ZMod 4) := by
  intro hf; obtain ⟨y, hy⟩ := hf.mul_inv_cancel (by decide : (2 : ZMod 4) ≠ 0)
  have hmul := congrArg ((2 : ZMod 4) * ·) hy
  rw [← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul, mul_one] at hmul
  exact (by decide : (0 : ZMod 4) ≠ 2) hmul

/-- Non-uniform probability measure `ξ = (1 / 2) • (δ_0 + δ_1)` on `ZMod 4`. -/
noncomputable def zmod4HalfLaw : Measure (ZMod 4) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ZMod 4) + Measure.dirac (1 : ZMod 4))

/-- Definitional unfolding of `zmod4HalfLaw`. -/
theorem zmod4HalfLaw_def : zmod4HalfLaw =
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ZMod 4) + Measure.dirac (1 : ZMod 4)) := by rfl

/-- `zmod4HalfLaw` is a probability measure on `ZMod 4`. -/
instance instIsProbabilityMeasureZMod4HalfLaw : IsProbabilityMeasure zmod4HalfLaw where
  measure_univ := by
    rw [zmod4HalfLaw_def, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem trivial,
      Set.indicator_of_mem trivial, Pi.one_apply, Pi.one_apply, smul_eq_mul,
      show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `zmod4HalfLaw` is strictly non-uniform (`≠ uniformFinMeasure (ZMod 4)`). -/
theorem zmod4HalfLaw_ne_uniformFinMeasure : zmod4HalfLaw ≠ uniformFinMeasure (ZMod 4) := by
  intro heq
  have h0 := congrArg (fun μ : Measure (ZMod 4) ↦ μ {(0 : ZMod 4)}) heq
  rw [zmod4HalfLaw_def, smul_apply, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem rfl, Set.indicator_of_notMem (by decide),
    Pi.one_apply, add_zero, smul_eq_mul, mul_one,
    uniformFinMeasure_singleton, ZMod.card] at h0
  have h0_inv := congrArg Inv.inv h0; rw [inv_inv, inv_inv] at h0_inv; norm_num at h0_inv

/-- `zmod4HalfLaw` is not supported on any coset of a proper additive subgroup of `ZMod 4`. -/
theorem notSupportedOnAddSubgroupCoset_zmod4HalfLaw :
    NotSupportedOnAddSubgroupCoset zmod4HalfLaw := by
  intro H hH c
  let S : Set (ZMod 4) := (c + ·) '' (H : Set (ZMod 4))
  have hnot_both : ¬ ((0 : ZMod 4) ∈ S ∧ (1 : ZMod 4) ∈ S) := by
    rintro ⟨⟨x, hx, hx0⟩, ⟨y, hy, hy1⟩⟩; dsimp only at hx0 hy1; apply hH
    have h1_eq : y - x = (1 : ZMod 4) := by
      have hdiff : (c + y) - (c + x) = (1 : ZMod 4) - 0 := by rw [hy1, hx0]
      simpa [sub_add_sub_cancel'] using hdiff
    have h1 : (1 : ZMod 4) ∈ H := h1_eq ▸ H.sub_mem hy hx
    rw [AddSubgroup.eq_top_iff']; intro z
    have hz : z.val • (1 : ZMod 4) = z := by rw [nsmul_one, ZMod.natCast_zmod_val]
    exact hz ▸ H.nsmul_mem h1 z.val
  rw [zmod4HalfLaw_def, smul_apply, add_apply,
    Measure.dirac_apply' _ (Set.toFinite S).measurableSet,
    Measure.dirac_apply' _ (Set.toFinite S).measurableSet, smul_eq_mul]
  by_cases h0 : (0 : ZMod 4) ∈ S
  · have h1 : (1 : ZMod 4) ∉ S := fun h1 ↦ hnot_both ⟨h0, h1⟩
    rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, Pi.one_apply]
    simp [ENNReal.inv_lt_one]
  · rw [Set.indicator_of_notMem h0, zero_add]
    by_cases h1 : (1 : ZMod 4) ∈ S
    · rw [Set.indicator_of_mem h1, Pi.one_apply]; simp [ENNReal.inv_lt_one]
    · rw [Set.indicator_of_notMem h1]; simp

/-- The `1 × 1` matrix `[2]` over `ZMod 4`, whose cokernel is the non-free torsion module
`ZMod 4 ⧸ (2)`. -/
def zmod4TwoMat : Matrix (Fin 1) (Fin 1) (ZMod 4) := Matrix.of fun _ _ ↦ 2

/-- Entrywise evaluation of `zmod4TwoMat`. -/
@[simp, grind =]
theorem zmod4TwoMat_apply (i j : Fin 1) : zmod4TwoMat i j = 2 := by rfl

/-- Intended-domain joint non-vacuity witness on `ZMod 4`: `ZMod 4` is a non-field finite
commutative local ring, and `zmod4HalfLaw` is a non-uniform probability measure satisfying
`NotSupportedOnAddSubgroupCoset`, jointly instantiating geometric path-space TV convergence of
`approxCokerProcessLaw`, asymptotic marginal TV universality, and almost-sure Cesàro ergodic
universality (with strictly positive limiting frequency on the torsion module
`matrixCoker zmod4TwoMat`). -/
theorem zmod4_nonfield_dynamic_universality_witness :
    IsLocalRing (ZMod 4) ∧ ¬ IsField (ZMod 4) ∧
    zmod4HalfLaw ≠ uniformFinMeasure (ZMod 4) ∧
    NotSupportedOnAddSubgroupCoset zmod4HalfLaw ∧
    (∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ u : ℕ, ∃ C ≥ 0, ∀ n : ℕ,
      probTvDist (approxCokerProcessLaw (ZMod 4) zmod4HalfLaw u n)
        (iidCokerProcessLaw (ZMod 4) zmod4HalfLaw u) ≤ C * θ ^ n) ∧
    (∀ u : ℕ, Tendsto (fun i : ℕ ↦
      probTvDist ((infMatrixMeasure zmod4HalfLaw).map
        (fun M ↦ cokerCornerProcess (ZMod 4) u M i))
        (cohenLenstraLocalMeasure (ZMod 4) u)) atTop (𝓝 0)) ∧
    (∀ u : ℕ, 0 < cohenLenstraLocalWeight (ZMod 4) u (matrixCoker zmod4TwoMat) ∧
      ∀ᵐ M ∂infMatrixMeasure zmod4HalfLaw,
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
          {B : Matrix (Fin i) (Fin (i + u)) (ZMod 4) |
            Nonempty (matrixCoker B ≃ₗ[ZMod 4] matrixCoker zmod4TwoMat)}.indicator
            (1 : Matrix (Fin i) (Fin (i + u)) (ZMod 4) → ℝ) (infCornerMatrix i (i + u) M))
          atTop (𝓝 (cohenLenstraLocalWeight (ZMod 4) u (matrixCoker zmod4TwoMat)))) := by
  refine ⟨isLocalRing_zmod4, not_isField_zmod4, zmod4HalfLaw_ne_uniformFinMeasure,
    notSupportedOnAddSubgroupCoset_zmod4HalfLaw,
    exists_theta_probTvDist_approxCokerProcessLaw_le (ZMod 4) zmod4HalfLaw
      (notSupportedOnAddSubgroupCoset_imp_idealOrUnitSubring
        notSupportedOnAddSubgroupCoset_zmod4HalfLaw),
    tendsto_probTvDist_iid_cokerCornerProcess (ZMod 4) zmod4HalfLaw
      (notSupportedOnAddSubgroupCoset_imp_idealOrUnitSubring
        notSupportedOnAddSubgroupCoset_zmod4HalfLaw),
    fun u ↦ ⟨?_, ae_tendsto_cesaro_iid_matrixCoker_equiv (ZMod 4) zmod4HalfLaw
      (notSupportedOnAddSubgroupCoset_imp_idealOrUnitSubring
        notSupportedOnAddSubgroupCoset_zmod4HalfLaw) u (matrixCoker zmod4TwoMat)⟩⟩
  have hd0 : 0 ≤ cokerDimDiff (ZMod 4) (matrixCoker zmod4TwoMat) + (0 : ℤ) :=
    cokerDimDiff_add_nonneg_of_matrixCoker (u := 0) zmod4TwoMat
  exact (cohenLenstraLocalWeight_pos_iff (ZMod 4) u (matrixCoker zmod4TwoMat)).mpr (by omega)

end ZMod4Witness

/-! ### 7. Sharpness and universality witness on `GaloisField 2 3` ($\mathbb{F}_8$) -/

section F8SharpnessWitness

/-- Scoped discrete measurable space on `GaloisField 2 3`. -/
scoped instance instMeasurableSpaceGaloisField23 : MeasurableSpace (GaloisField 2 3) := ⊤

/-- Scoped measurable-singleton instance on `GaloisField 2 3`. -/
scoped instance instMeasurableSingletonClassGaloisField23 :
    MeasurableSingletonClass (GaloisField 2 3) where
  measurableSet_singleton _ := trivial

private noncomputable def f8Basis : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
  (Module.finBasis (ZMod 2) (GaloisField 2 3)).reindex
    (finCongr (GaloisField.finrank 2 (by norm_num)))

/-- Two-dimensional `ZMod 2`-subspace of `GaloisField 2 3` (cardinality `4`). -/
noncomputable def f8Subspace : Submodule (ZMod 2) (GaloisField 2 3) :=
  LinearMap.ker ((LinearMap.proj (0 : Fin 3)).comp f8Basis.equivFun.toLinearMap)

/-- Canonical bijection `f8Subspace ≃ (ZMod 2 × ZMod 2)`. -/
noncomputable def f8SubspaceEquiv : f8Subspace ≃ (ZMod 2 × ZMod 2) where
  toFun x := (f8Basis.equivFun x.1 1, f8Basis.equivFun x.1 2)
  invFun p := ⟨f8Basis.equivFun.symm ![0, p.1, p.2], by
    change (f8Basis.equivFun (f8Basis.equivFun.symm ![0, p.1, p.2])) 0 = 0
    rw [LinearEquiv.apply_symm_apply]; rfl⟩
  left_inv x := Subtype.ext <| f8Basis.equivFun.injective <| by
    rw [LinearEquiv.apply_symm_apply]
    have hx0 : f8Basis.equivFun x.1 0 = 0 := x.2
    ext i; fin_cases i
    · exact hx0.symm
    · rfl
    · rfl
  right_inv p := by
    ext <;> change (f8Basis.equivFun (f8Basis.equivFun.symm ![0, p.1, p.2])) _ = _ <;>
      rw [LinearEquiv.apply_symm_apply] <;> rfl

/-- `f8Subspace` has cardinality `4`. -/
theorem natCard_f8Subspace : Nat.card f8Subspace = 4 := by
  rw [Nat.card_congr f8SubspaceEquiv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

/-- Uniform probability measure supported on the `4`-element additive subgroup `f8Subspace` of
`GaloisField 2 3`. -/
noncomputable def f8SubspaceLaw : Measure (GaloisField 2 3) :=
  (uniformFinMeasure (ZMod 2 × ZMod 2)).map (fun p ↦ (f8SubspaceEquiv.symm p : GaloisField 2 3))

/-- Definitional unfolding of `f8SubspaceLaw`. -/
theorem f8SubspaceLaw_def :
    f8SubspaceLaw =
      (uniformFinMeasure (ZMod 2 × ZMod 2)).map
        (fun p ↦ (f8SubspaceEquiv.symm p : GaloisField 2 3)) := by
  rfl

/-- `f8SubspaceLaw` is a probability measure on `GaloisField 2 3`. -/
instance instIsProbabilityMeasureF8SubspaceLaw : IsProbabilityMeasure f8SubspaceLaw := by
  rw [f8SubspaceLaw_def]
  exact isProb_map_of_measurable (measurable_of_finite _)

private lemma f8SubspaceLaw_lt_one_of_not_subset {S : Set (GaloisField 2 3)}
    (hnot : ¬ ((f8Subspace : Set (GaloisField 2 3)) ⊆ S)) : f8SubspaceLaw S < 1 := by
  classical
  obtain ⟨x, hxH, hxS⟩ := Set.not_subset.mp hnot
  let p₀ : ZMod 2 × ZMod 2 := f8SubspaceEquiv ⟨x, hxH⟩
  have hxpos : 0 < f8SubspaceLaw {x} := by
    have hp₀ : (f8SubspaceEquiv.symm p₀ : GaloisField 2 3) = x :=
      congrArg Subtype.val (f8SubspaceEquiv.symm_apply_apply ⟨x, hxH⟩)
    rw [f8SubspaceLaw_def,
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton x)]
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hp₀))
    rw [uniformFinMeasure_singleton]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hle : f8SubspaceLaw S + f8SubspaceLaw {x} ≤ 1 := by
    have hdisj : Disjoint S {x} := Set.disjoint_singleton_right.mpr hxS
    calc f8SubspaceLaw S + f8SubspaceLaw {x}
        = f8SubspaceLaw (S ∪ {x}) := (measure_union hdisj (Set.toFinite _).measurableSet).symm
      _ ≤ f8SubspaceLaw Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hlt1 : f8SubspaceLaw S < f8SubspaceLaw S + f8SubspaceLaw {x} :=
    ENNReal.lt_add_right (measure_ne_top _ _) hxpos.ne'
  exact lt_of_lt_of_le hlt1 hle

private lemma natCard_subring_f8_lt_four {S : Subring (GaloisField 2 3)} (hS : S ≠ ⊤) :
    Nat.card S < 4 := by
  classical
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  let U : Subgroup (GaloisField 2 3)ˣ :=
    { carrier := { u | (u : GaloisField 2 3) ∈ S }
      one_mem' := S.one_mem
      mul_mem' := fun ha hb ↦ S.mul_mem ha hb
      inv_mem' := fun {u} hu ↦ by
        have hcard7 : Fintype.card (GaloisField 2 3)ˣ = 7 := by
          rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by norm_num)]
          norm_num
        have hpow : u ^ 7 = 1 := by rw [← hcard7]; exact pow_card_eq_one
        have hinv : (u⁻¹ : (GaloisField 2 3)ˣ) = u ^ 6 := by
          apply mul_left_cancel (a := u)
          calc u * u⁻¹ = 1 := mul_inv_cancel u
            _ = u ^ 7 := hpow.symm
            _ = u * u ^ 6 := by rw [← pow_succ']
        change ((u⁻¹ : (GaloisField 2 3)ˣ) : GaloisField 2 3) ∈ S
        rw [hinv, Units.val_pow_eq_pow_val]
        exact S.pow_mem hu 6 }
  have hU_dvd : Nat.card U ∣ 7 := by
    have h := Subgroup.card_subgroup_dvd_card U
    have hcard7 : Nat.card (GaloisField 2 3)ˣ = 7 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
        GaloisField.card 2 3 (by norm_num)]
      norm_num
    rwa [hcard7] at h
  have hS_eq : Nat.card S = Nat.card U + 1 := by
    let e : { x : S // x ≠ 0 } ≃ U :=
      { toFun := fun x ↦ ⟨Units.mk0 x.1.1 (fun h0 ↦ x.2 (Subtype.ext h0)), x.1.2⟩
        invFun := fun u ↦ ⟨⟨(u.1 : GaloisField 2 3), u.2⟩, fun h0 ↦
          u.1.ne_zero (congrArg Subtype.val h0)⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun u ↦ Subtype.ext (Units.ext rfl) }
    have he2 : S ≃ Option { x : S // x ≠ 0 } :=
      { toFun := fun x ↦ if h : x = 0 then none else some ⟨x, h⟩
        invFun := fun o ↦ match o with | none => 0 | some y => y.1
        left_inv := fun x ↦ by by_cases h : x = 0 <;> simp [h]
        right_inv := fun o ↦ by
          rcases o with _ | y
          · simp
          · exact dite_eq_right y.2 }
    rw [Nat.card_eq_fintype_card, Fintype.card_congr he2, Fintype.card_option,
      Fintype.card_congr e, ← Nat.card_eq_fintype_card]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hU_dvd with h1 | h7
  · omega
  · exfalso; apply hS
    rw [Subring.eq_top_iff']
    have hS8 : Nat.card S = 8 := by omega
    have hbij : Function.Bijective (Subtype.val : S → GaloisField 2 3) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.coe_injective, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hS8,
          GaloisField.card 2 3 (by norm_num)]; norm_num⟩
    intro x; obtain ⟨⟨y, hy⟩, rfl⟩ := hbij.2 x; exact hy

/-- `f8SubspaceLaw` satisfies `NotSupportedOnIdealOrUnitSubringCoset`: it avoids every coset of
every proper ideal and every coset of every unit-multiple of every proper unital subring of
`GaloisField 2 3`. -/
theorem notSupportedOnIdealOrUnitSubringCoset_f8SubspaceLaw :
    NotSupportedOnIdealOrUnitSubringCoset f8SubspaceLaw := by
  refine ⟨fun I hI c ↦ f8SubspaceLaw_lt_one_of_not_subset fun hsub ↦ ?_,
    fun S hS u c ↦ f8SubspaceLaw_lt_one_of_not_subset fun hsub ↦ ?_⟩
  · have hbot : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI
    have himg : (c + ·) '' (I : Set (GaloisField 2 3)) = {c} := by ext x; simp [hbot]
    have hcard : Nat.card f8Subspace ≤ Nat.card ({c} : Set (GaloisField 2 3)) := by
      rw [← himg]
      exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    rw [natCard_f8Subspace, Nat.card_unique] at hcard; omega
  · have hlt4 := natCard_subring_f8_lt_four hS
    have hle1 : Nat.card f8Subspace ≤
        Nat.card ((c + ·) '' (((u : GaloisField 2 3) * ·) '' (S : Set (GaloisField 2 3)))) :=
      Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    have hle2 :
        Nat.card ((c + ·) '' (((u : GaloisField 2 3) * ·) '' (S : Set (GaloisField 2 3)))) ≤
          Nat.card S :=
      (Nat.card_image_le (Set.toFinite _)).trans (Nat.card_image_le (Set.toFinite _))
    rw [natCard_f8Subspace] at hle1; omega

/-- `f8SubspaceLaw` fails `NotSupportedOnAddSubgroupCoset` since it is supported on the proper
additive subgroup `f8Subspace` of cardinality `4 < 8`. -/
theorem not_notSupportedOnAddSubgroupCoset_f8SubspaceLaw :
    ¬ NotSupportedOnAddSubgroupCoset f8SubspaceLaw := by
  intro hnot
  have hne : f8Subspace.toAddSubgroup ≠ ⊤ := fun htop ↦ by
    have hmem : f8Basis 0 ∈ f8Subspace.toAddSubgroup := htop ▸ trivial
    have h0 : f8Basis.equivFun (f8Basis 0) 0 = 0 := hmem
    simp [f8Basis.equivFun_self] at h0
  have hlt := hnot f8Subspace.toAddSubgroup hne 0
  have heq : f8SubspaceLaw ((0 + ·) '' (f8Subspace.toAddSubgroup : Set (GaloisField 2 3))) = 1 := by
    rw [f8SubspaceLaw_def,
      Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
      show (fun p : ZMod 2 × ZMod 2 ↦ (f8SubspaceEquiv.symm p : GaloisField 2 3)) ⁻¹'
          ((0 + ·) '' (f8Subspace.toAddSubgroup : Set (GaloisField 2 3))) = Set.univ by
        ext p; simp,
      measure_univ]
  rw [heq] at hlt; exact lt_irrefl 1 hlt

/-- Joint sharpness and universality witness on $\mathbb{F}_8$ (`GaloisField 2 3`): `f8SubspaceLaw`
violates `NotSupportedOnAddSubgroupCoset`, satisfies `NotSupportedOnIdealOrUnitSubringCoset`, and
instantiates geometric path-space TV mixing, marginal TV universality, and almost-sure Cesàro
universality (with strictly positive limiting frequency on `matrixCoker (0 : Matrix (Fin 1) (Fin 1)
(GaloisField 2 3))`). -/
theorem f8_sharpness_universality_witness :
    ¬ NotSupportedOnAddSubgroupCoset f8SubspaceLaw ∧
    NotSupportedOnIdealOrUnitSubringCoset f8SubspaceLaw ∧
    (∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ u : ℕ, ∃ C ≥ 0, ∀ n : ℕ,
      probTvDist (approxCokerProcessLaw (GaloisField 2 3) f8SubspaceLaw u n)
        (iidCokerProcessLaw (GaloisField 2 3) f8SubspaceLaw u) ≤ C * θ ^ n) ∧
    (∀ u : ℕ, Tendsto (fun i : ℕ ↦
      probTvDist ((infMatrixMeasure f8SubspaceLaw).map
        (fun M ↦ cokerCornerProcess (GaloisField 2 3) u M i))
        (cohenLenstraLocalMeasure (GaloisField 2 3) u)) atTop (𝓝 0)) ∧
    (∀ u : ℕ, 0 < cohenLenstraLocalWeight (GaloisField 2 3) u
        (matrixCoker (0 : Matrix (Fin 1) (Fin 1) (GaloisField 2 3))) ∧
      ∀ᵐ M ∂infMatrixMeasure f8SubspaceLaw,
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
          {B : Matrix (Fin i) (Fin (i + u)) (GaloisField 2 3) |
            Nonempty (matrixCoker B ≃ₗ[GaloisField 2 3]
              matrixCoker (0 : Matrix (Fin 1) (Fin 1) (GaloisField 2 3)))}.indicator
            (1 : Matrix (Fin i) (Fin (i + u)) (GaloisField 2 3) → ℝ)
            (infCornerMatrix i (i + u) M))
          atTop (𝓝 (cohenLenstraLocalWeight (GaloisField 2 3) u
            (matrixCoker (0 : Matrix (Fin 1) (Fin 1) (GaloisField 2 3)))))) := by
  refine ⟨not_notSupportedOnAddSubgroupCoset_f8SubspaceLaw,
    notSupportedOnIdealOrUnitSubringCoset_f8SubspaceLaw,
    exists_theta_probTvDist_approxCokerProcessLaw_le (GaloisField 2 3) f8SubspaceLaw
      notSupportedOnIdealOrUnitSubringCoset_f8SubspaceLaw,
    tendsto_probTvDist_iid_cokerCornerProcess (GaloisField 2 3) f8SubspaceLaw
      notSupportedOnIdealOrUnitSubringCoset_f8SubspaceLaw,
    fun u ↦ ⟨?_, ae_tendsto_cesaro_iid_matrixCoker_equiv (GaloisField 2 3) f8SubspaceLaw
      notSupportedOnIdealOrUnitSubringCoset_f8SubspaceLaw u _⟩⟩
  have hd0 : 0 ≤ cokerDimDiff (GaloisField 2 3)
      (matrixCoker (0 : Matrix (Fin 1) (Fin 1) (GaloisField 2 3))) + (0 : ℤ) :=
    cokerDimDiff_add_nonneg_of_matrixCoker (u := 0)
      (0 : Matrix (Fin 1) (Fin 1) (GaloisField 2 3))
  exact (cohenLenstraLocalWeight_pos_iff (GaloisField 2 3) u _).mpr (by omega)

end F8SharpnessWitness

end Papers.arxiv_2609_10894
