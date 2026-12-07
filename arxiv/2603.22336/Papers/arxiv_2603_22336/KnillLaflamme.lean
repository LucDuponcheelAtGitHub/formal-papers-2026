module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento Rosales, Egor Maximenko,
   Dionisio Manuel Tun Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo
   Leon Morales, "Geometric Classification of Biased Quantum Capacity via Harmonic Translation",
   arXiv:2603.22336 (v1), https://arxiv.org/abs/2603.22336. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22336.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The Knill–Laflamme Theorem for Error Detection and CPTP Recovery

Self-contained formalization of Theorem 2.4 of `arXiv:2603.22336v1`
(Knill–Laflamme, *Phys. Rev. A* 55 (1997), 900–911):
1. **Detection (`knill_laflamme_detection`)**: `Detects C E` holds if and only if for every error
   index `a`, there exists a scalar `λ_a : ℂ` such that
   `C.starProjection ∘L E a ∘L C.starProjection = λ_a • C.starProjection`.
2. **Exact Correction (`knill_laflamme_correction` & `corrects_iff_detects_products`)**:
   `Corrects C E` (existence of a finite CPTP Kraus recovery channel `R` with `IsCPTP R` and
   `RecoversChannel R C E c`) holds if and only if for all `a, b`, there exists `c_{ab} : ℂ` with
   `C.starProjection ∘L (E a)† ∘L E b ∘L C.starProjection = c_{ab} • C.starProjection`, and if and
   only if `C` detects the product family `fun p : ι × ι => (E p.1).adjoint.comp (E p.2)`.
3. **Trace-preserving specialization (`recoversChannel_const_eq_one_of_isCPTP`)**: when the error
   family `E` is itself trace-preserving (`IsCPTP E`), the recovery constant on nontrivial codes is
   `c = 1`.

## Main declarations
* `knill_laflamme_detection`: Theorem 2.4(1)
* `knill_laflamme_correction`: Theorem 2.4(2)
* `corrects_iff_detects_products`: equivalence between correction of `E` and detection of
  `{(E a)† (E b)}`
* `recoversChannel_const_eq_one_of_isCPTP`: trace-preserving specialization (`c = 1`)
-/

public section

namespace Papers.arxiv_2603_22336

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

/-! ### 1. Orthogonal projection helpers and Theorem 2.4(1) (Detection) -/

section Detection

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
private lemma exists_unit_mem_of_ne_bot {C : Submodule ℂ H} (hC : C ≠ ⊥) :
    ∃ e₀ ∈ C, ‖e₀‖ = 1 ∧ ⟪e₀, e₀⟫_ℂ = 1 := by
  obtain ⟨u₀, hu₀C, hu₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hn₀ : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu₀ne
  refine ⟨((‖u₀‖ : ℂ)⁻¹) • u₀, C.smul_mem _ hu₀C, ?_, ?_⟩
  · simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact inv_mul_cancel₀ hn₀
  · simp only [inner_self_eq_norm_sq_to_K, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hn₀]
    norm_num

omit [FiniteDimensional ℂ H] in
/-- Polarization identity on a complex subspace `C`: if `T` maps orthogonal vectors in `C` to
orthogonal expectations (`⟪u, T v⟫ = 0` when `⟪u, v⟫ = 0`) and has constant unit-vector expectation,
then `⟪u, T v⟫ = μ * ⟪u, v⟫` for all `u, v ∈ C`. -/
private lemma inner_eq_mul_of_detects_single {C : Submodule ℂ H} {T : H →L[ℂ] H}
    (horth : ∀ u ∈ C, ∀ v ∈ C, ⟪u, v⟫_ℂ = 0 → ⟪u, T v⟫_ℂ = 0)
    (hdiag : ∀ u ∈ C, ∀ v ∈ C, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, T u⟫_ℂ = ⟪v, T v⟫_ℂ) :
    ∃ μ : ℂ, ∀ u ∈ C, ∀ v ∈ C, ⟪u, T v⟫_ℂ = μ * ⟪u, v⟫_ℂ := by
  by_cases hC : C = ⊥
  · refine ⟨0, fun u hu _ _ => ?_⟩
    rw [hC, Submodule.mem_bot] at hu
    subst hu; simp
  · obtain ⟨e₀, he₀C, he₀norm, _⟩ := exists_unit_mem_of_ne_bot hC
    refine ⟨⟪e₀, T e₀⟫_ℂ, fun u hu v hv => ?_⟩
    have hself : ∀ w ∈ C, ⟪w, T w⟫_ℂ = ⟪e₀, T e₀⟫_ℂ * ⟪w, w⟫_ℂ := fun w hw => by
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
        let ew : H := ((‖w‖ : ℂ)⁻¹) • w
        have hewC : ew ∈ C := C.smul_mem _ hw
        have hewnorm : ‖ew‖ = 1 := by
          simp only [ew, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
          exact inv_mul_cancel₀ hnw
        have hd := hdiag ew hewC e₀ he₀C hewnorm he₀norm
        have hweq : w = (‖w‖ : ℂ) • ew := by
          simp only [ew, smul_smul]
          rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnw), one_smul]
        conv_lhs => rw [hweq]
        conv_rhs => rw [hweq]
        simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        rw [hd]
        have hew_in : ⟪ew, ew⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hewnorm]; simp
        rw [hew_in]; ring
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have huin : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu0
      let α : ℂ := ⟪u, v⟫_ℂ / ⟪u, u⟫_ℂ
      let w : H := v - α • u
      have hwC : w ∈ C := C.sub_mem hv (C.smul_mem α hu)
      have huw : ⟪u, w⟫_ℂ = 0 := by
        simp only [w, inner_sub_right, inner_smul_right, α]
        rw [div_mul_cancel₀ _ huin, sub_self]
      have hTuw : ⟪u, T w⟫_ℂ = 0 := horth u hu w hwC huw
      have hv_eq : v = α • u + w := by simp [w]
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, inner_add_right, inner_smul_right, hTuw, add_zero, hself u hu]
      simp only [α]
      field_simp [huin]

/-- **Theorem 2.4(1) (Knill–Laflamme Detection)**:
A quantum code `C ⊆ H` detects a family of error operators `E` if and only if for every index `a`,
`P (E a) P = λ_a • P` for some scalar `λ_a ∈ ℂ`, where `P = C.starProjection`. -/
theorem knill_laflamme_detection (C : Submodule ℂ H) (E : ι → H →L[ℂ] H) :
    Detects C E ↔
      ∀ a : ι, ∃ μ : ℂ,
        C.starProjection.comp ((E a).comp C.starProjection) = μ • C.starProjection := by
  rw [detects_def]
  constructor
  · intro h a
    obtain ⟨μ, hμ⟩ := inner_eq_mul_of_detects_single (h a).1 (h a).2
    refine ⟨μ, ?_⟩
    ext x : 1
    refine ext_inner_right ℂ fun y => ?_
    have hPy : C.starProjection y ∈ C := Submodule.starProjection_apply_mem C y
    have hPx : C.starProjection x ∈ C := Submodule.starProjection_apply_mem C x
    have hself : ∀ u z : H, ⟪C.starProjection u, z⟫_ℂ = ⟪u, C.starProjection z⟫_ℂ := fun u z => by
      have h1 : u - C.starProjection u ∈ Cᗮ := Submodule.sub_starProjection_mem_orthogonal u
      have h2 : z - C.starProjection z ∈ Cᗮ := Submodule.sub_starProjection_mem_orthogonal z
      have ho1 : ⟪u - C.starProjection u, C.starProjection z⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' C _).mp h1 _ (Submodule.starProjection_apply_mem C z)
      have ho2 : ⟪C.starProjection u, z - C.starProjection z⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        simp [(Submodule.mem_orthogonal' C _).mp h2 _ (Submodule.starProjection_apply_mem C u)]
      rw [inner_sub_left, sub_eq_zero] at ho1
      rw [inner_sub_right, sub_eq_zero] at ho2
      exact ho2.trans ho1.symm
    simp only [ContinuousLinearMap.comp_apply, smul_apply, inner_smul_left]
    rw [hself ((E a) (C.starProjection x)) y]
    have hflip1 : ⟪(E a) (C.starProjection x), C.starProjection y⟫_ℂ =
        star ⟪C.starProjection y, (E a) (C.starProjection x)⟫_ℂ :=
      (inner_conj_symm _ _).symm
    have hflip2 : ⟪C.starProjection x, y⟫_ℂ = ⟪C.starProjection x, C.starProjection y⟫_ℂ := by
      have h2 : y - C.starProjection y ∈ Cᗮ := Submodule.sub_starProjection_mem_orthogonal y
      have ho2 : ⟪C.starProjection x, y - C.starProjection y⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        simp [(Submodule.mem_orthogonal' C _).mp h2 _ hPx]
      rwa [inner_sub_right, sub_eq_zero] at ho2
    rw [hflip1, hμ _ hPy _ hPx, star_mul', RCLike.star_def, inner_conj_symm, hflip2]
  · intro h a
    obtain ⟨μ, hμ⟩ := h a
    have hP_id : ∀ w ∈ C, C.starProjection w = w := fun w hw =>
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw (by simp)
    have hinner : ∀ u ∈ C, ∀ v ∈ C, ⟪u, E a v⟫_ℂ = μ * ⟪u, v⟫_ℂ := fun u hu v hv => by
      have happ := congrArg (fun L : H →L[ℂ] H => ⟪u, L v⟫_ℂ) hμ
      simp only [ContinuousLinearMap.comp_apply, smul_apply, inner_smul_right,
        hP_id v hv] at happ
      have hPu : C.starProjection ((E a) v) - (E a) v ∈ Cᗮ := by
        rw [← neg_sub]
        exact Cᗮ.neg_mem (Submodule.sub_starProjection_mem_orthogonal ((E a) v))
      have ho : ⟪u, C.starProjection ((E a) v) - (E a) v⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        simp [(Submodule.mem_orthogonal' C _).mp hPu u hu]
      rw [inner_sub_right, sub_eq_zero] at ho
      rwa [ho] at happ
    refine ⟨fun u hu v hv huv => by rw [hinner u hu v hv, huv, mul_zero],
      fun u hu v hv hnu hnv => ?_⟩
    rw [hinner u hu u hu, hinner v hv v hv, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, hnu, hnv]

end Detection

/-! ### 2. Theorem 2.4(2) (Exact Correction via CPTP Kraus Operators) -/

section Correction

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] [Fintype ι]

private lemma starProjection_selfAdjoint (C : Submodule ℂ H) :
    C.starProjection.adjoint = C.starProjection := by
  ext x : 1
  refine ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : x - C.starProjection x ∈ Cᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have h2 : y - C.starProjection y ∈ Cᗮ := Submodule.sub_starProjection_mem_orthogonal y
  have ho1 : ⟪x - C.starProjection x, C.starProjection y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' C _).mp h1 _ (Submodule.starProjection_apply_mem C y)
  have ho2 : ⟪C.starProjection x, y - C.starProjection y⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    simp [(Submodule.mem_orthogonal' C _).mp h2 _ (Submodule.starProjection_apply_mem C x)]
  rw [inner_sub_left, sub_eq_zero] at ho1
  rw [inner_sub_right, sub_eq_zero] at ho2
  exact ho1.trans ho2.symm

omit [CompleteSpace H] in
private lemma starProjection_comp_self (C : Submodule ℂ H) :
    C.starProjection.comp C.starProjection = C.starProjection := by
  ext x
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.starProjection_apply_mem C x) (by simp)

omit [CompleteSpace H] in
private lemma starProjection_eq_id_on_mem {C : Submodule ℂ H} {u : H} (hu : u ∈ C) :
    C.starProjection u = u :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu (by simp)

/-- Forward direction of Theorem 2.4(2): if a CPTP channel `R` recovers `E` on `C`, then the
algebraic Knill–Laflamme matrix condition `P (E a)† (E b) P = c_{ab} • P` holds. -/
private lemma kl_matrix_of_corrects {C : Submodule ℂ H} {E : ι → H →L[ℂ] H}
    (hcorr : Corrects C E) :
    ∀ a b : ι, ∃ cab : ℂ,
      C.starProjection.comp ((E a).adjoint.comp ((E b).comp C.starProjection)) =
        cab • C.starProjection := by
  rcases (corrects_def C E).mp hcorr with ⟨m, R, c, hCPTP, hRec⟩
  rw [isCPTP_def] at hCPTP
  rw [recoversChannel_def] at hRec
  rcases hRec with ⟨_, hRec⟩
  by_cases hC : C = ⊥
  · intro a b
    refine ⟨0, ?_⟩
    have hP0 : C.starProjection = 0 := by
      ext x
      simp only [zero_apply]
      have hm : C.starProjection x ∈ C := Submodule.starProjection_apply_mem C x
      rw [hC, Submodule.mem_bot] at hm
      rw [← hC] at hm
      exact hm
    simp [hP0]
  have hsupp_rankOne : ∀ {x y : H}, x ∈ C → y ∈ C →
      C.starProjection.comp (InnerProductSpace.rankOne ℂ x y) = InnerProductSpace.rankOne ℂ x y ∧
      (InnerProductSpace.rankOne ℂ x y).comp C.starProjection =
        InnerProductSpace.rankOne ℂ x y := fun {x y} hx hy => by
    refine ⟨by ext z; simp [starProjection_eq_id_on_mem hx], by
      ext z; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply]
      congr 1
      have hz : z - C.starProjection z ∈ Cᗮ := Submodule.sub_starProjection_mem_orthogonal z
      have ho : ⟪y, z - C.starProjection z⟫_ℂ = 0 := by
        rw [← inner_conj_symm]; simp [(Submodule.mem_orthogonal' C _).mp hz y hy]
      rw [inner_sub_right, sub_eq_zero] at ho
      exact ho.symm⟩
  have horth_any : ∀ (k : Fin m) (a : ι) (u w : H), u ∈ C → ⟪u, w⟫_ℂ = 0 →
      ⟪w, R k (E a u)⟫_ℂ = 0 := by
    intro k a u w hu huw
    by_cases hu0 : u = 0
    · subst hu0; simp
    have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    let eu : H := ((‖u‖ : ℂ)⁻¹) • u
    have heuC : eu ∈ C := C.smul_mem _ hu
    have hEq := congrArg (fun L : H →L[ℂ] H => ⟪w, L w⟫_ℂ)
      (hRec _ (hsupp_rankOne heuC heuC).1 (hsupp_rankOne heuC heuC).2)
    have hwe : ⟪eu, w⟫_ℂ = 0 := by simp [eu, inner_smul_left, huw]
    simp only [sum_apply, ContinuousLinearMap.comp_apply, smul_apply,
      inner_sum, inner_smul_right, InnerProductSpace.rankOne_apply, hwe, zero_smul,
      inner_zero_right] at hEq
    have hterm : ∀ (k' : Fin m) (a' : ι),
        ⟪w, R k' ((E a') (⟪eu, ((E a').adjoint ((R k').adjoint w))⟫_ℂ • eu))⟫_ℂ =
          ((‖⟪w, R k' (E a' eu)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun k' a' => by
      rw [map_smul, map_smul, inner_smul_right]
      have hadj : ⟪eu, (E a').adjoint ((R k').adjoint w)⟫_ℂ = ⟪R k' (E a' eu), w⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      rw [hadj, ← inner_conj_symm w (R k' (E a' eu)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, starRingEnd_apply, norm_star, norm_inner_symm]
    simp_rw [hterm] at hEq
    have hre := congrArg Complex.re hEq
    simp only [Complex.re_sum, Complex.ofReal_re, mul_zero, Complex.zero_re] at hre
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hre k (Finset.mem_univ k)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hall0 a
      (Finset.mem_univ a)
    have hzero_eu : ⟪w, R k (E a eu)⟫_ℂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
    have hueq : u = (‖u‖ : ℂ) • eu := by
      simp only [eu, smul_smul]
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnu), one_smul]
    rw [hueq, map_smul, map_smul, inner_smul_right, hzero_eu, mul_zero]
  have hunit_diag : ∀ (k : Fin m) (a : ι) (u v : H), u ∈ C → v ∈ C → ‖u‖ = 1 → ‖v‖ = 1 →
      ⟪u, R k (E a u)⟫_ℂ = ⟪v, R k (E a v)⟫_ℂ := by
    intro k a u v hu hv hnu hnv
    have hu_in : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnu]; simp
    have hv_in : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnv]; simp
    have eval_rec : ∀ {x y : H} (hx : x ∈ C) (hy : y ∈ C),
        ∑ k' : Fin m, ∑ a' : ι, ⟪x, R k' (E a' x)⟫_ℂ * star ⟪y, R k' (E a' y)⟫_ℂ =
          (c : ℂ) * (⟪x, x⟫_ℂ * ⟪y, y⟫_ℂ) := fun {x y} hx hy => by
      have h1 := congrArg (fun L : H →L[ℂ] H => ⟪x, L y⟫_ℂ)
        (hRec _ (hsupp_rankOne hx hy).1 (hsupp_rankOne hx hy).2)
      simp only [sum_apply, ContinuousLinearMap.comp_apply, smul_apply,
        inner_sum, inner_smul_right, InnerProductSpace.rankOne_apply,
        mul_comm ⟪y, y⟫_ℂ ⟪x, x⟫_ℂ] at h1
      refine (Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun a' _ => ?_).symm.trans h1
      rw [map_smul, map_smul, inner_smul_right]
      have hadj : ⟪y, (E a').adjoint ((R k').adjoint y)⟫_ℂ = star ⟪y, R k' (E a' y)⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
          ← starRingEnd_apply, inner_conj_symm]
      rw [hadj, mul_comm]
    have h_uu := eval_rec hu hu
    have h_vv := eval_rec hv hv
    have h_uv := eval_rec hu hv
    have h_vu := eval_rec hv hu
    rw [hu_in, mul_one, mul_one] at h_uu
    rw [hv_in, mul_one, mul_one] at h_vv
    rw [hu_in, hv_in, mul_one, mul_one] at h_uv h_vu
    have hdiff : ∑ k' : Fin m, ∑ a' : ι,
        ‖⟪u, R k' (E a' u)⟫_ℂ - ⟪v, R k' (E a' v)⟫_ℂ‖ ^ 2 = 0 := by
      have hsq : ∀ z₁ z₂ : ℂ,
          ((‖z₁ - z₂‖ ^ 2 : ℝ) : ℂ) =
            z₁ * star z₁ + z₂ * star z₂ - z₁ * star z₂ - z₂ * star z₁ := fun z₁ z₂ => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply, star_sub]
        ring
      have hC_zero : ((∑ k' : Fin m, ∑ a' : ι,
          ‖⟪u, R k' (E a' u)⟫_ℂ - ⟪v, R k' (E a' v)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simp only [Complex.ofReal_sum, hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          h_uu, h_vv, h_uv, h_vu]
        ring
      exact Complex.ofReal_eq_zero.mp hC_zero
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hdiff k (Finset.mem_univ k)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hk0 a
      (Finset.mem_univ a)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ha0))
  have hRkEa : ∀ (k : Fin m) (a : ι), ∃ α : ℂ, ∀ u ∈ C, R k (E a u) = α • u := by
    intro k a
    have hmemC : ∀ u ∈ C, R k (E a u) ∈ C := fun u hu => by
      have hmem2 : R k (E a u) ∈ Cᗮᗮ := by
        rw [Submodule.mem_orthogonal']
        intro w hw
        have hwu : ⟪u, w⟫_ℂ = 0 := by
          rw [← inner_conj_symm]; simp [(Submodule.mem_orthogonal' C w).mp hw u hu]
        exact (inner_conj_symm _ _).symm.trans (by rw [horth_any k a u w hu hwu, map_zero])
      rwa [Submodule.orthogonal_orthogonal] at hmem2
    obtain ⟨α, hα⟩ := inner_eq_mul_of_detects_single
      (T := (R k).comp (E a))
      (fun u hu v _ huv => by
        have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
        exact horth_any k a v u ‹_› hvu)
      (fun u hu v hv hnu hnv => hunit_diag k a u v hu hv hnu hnv)
    refine ⟨α, fun u hu => ?_⟩
    have hdiffC : R k (E a u) - α • u ∈ C := C.sub_mem (hmemC u hu) (C.smul_mem α hu)
    have h0 : ⟪R k (E a u) - α • u, R k (E a u) - α • u⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right]
      exact sub_eq_zero.mpr (hα _ hdiffC u hu)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  choose α hα using hRkEa
  intro a b
  refine ⟨∑ k : Fin m, star (α k a) * α k b, ?_⟩
  ext x : 1
  refine ext_inner_right ℂ fun y => ?_
  have hPx : C.starProjection x ∈ C := Submodule.starProjection_apply_mem C x
  have hPy : C.starProjection y ∈ C := Submodule.starProjection_apply_mem C y
  have hLHS : ⟪(C.starProjection.comp ((E a).adjoint.comp ((E b).comp C.starProjection))) x, y⟫_ℂ =
      ⟪(E b) (C.starProjection x), (E a) (C.starProjection y)⟫_ℂ := by
    simp only [ContinuousLinearMap.comp_apply]
    nth_rw 1 [← starProjection_selfAdjoint C]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have hid := congrArg (fun L : H →L[ℂ] H => ⟪L ((E b) (C.starProjection x)),
    (E a) (C.starProjection y)⟫_ℂ) hCPTP.symm
  simp only [ContinuousLinearMap.id_apply, sum_apply,
    ContinuousLinearMap.comp_apply, sum_inner] at hid
  rw [hLHS, hid]
  have hsum :
      ∑ k : Fin m, ⟪(R k).adjoint (R k ((E b) (C.starProjection x))),
          (E a) (C.starProjection y)⟫_ℂ =
        ∑ k : Fin m, star (α k b) * α k a * ⟪C.starProjection x, y⟫_ℂ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hα k b _ hPx, hα k a _ hPy,
      inner_smul_left, inner_smul_right]
    have hPxy : ⟪C.starProjection x, C.starProjection y⟫_ℂ = ⟪C.starProjection x, y⟫_ℂ := by
      nth_rw 1 [← starProjection_selfAdjoint C]
      rw [ContinuousLinearMap.adjoint_inner_left, starProjection_eq_id_on_mem hPy,
        ← starProjection_selfAdjoint C, ContinuousLinearMap.adjoint_inner_right,
        starProjection_selfAdjoint C]
    simp only [hPxy, starRingEnd_apply]; ring
  rw [hsum]
  simp only [smul_apply, inner_smul_left, map_sum, map_mul, starRingEnd_apply, star_star]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Reverse direction of Theorem 2.4(2): if `P (E a)† (E b) P = c_{ab} • P` for all `a, b`,
construct an explicit finite CPTP Kraus recovery channel `R` via unitary diagonalization of the
Hermitian PSD matrix `(c_{ab})` and orthogonal syndrome projections. -/
private lemma corrects_of_kl_matrix {C : Submodule ℂ H} {E : ι → H →L[ℂ] H}
    (hKL : ∀ a b : ι, ∃ cab : ℂ,
      C.starProjection.comp ((E a).adjoint.comp ((E b).comp C.starProjection)) =
        cab • C.starProjection) :
    Corrects C E := by
  classical
  by_cases hC : C = ⊥
  · refine (corrects_def C E).mpr ⟨1, fun _ => ContinuousLinearMap.id ℂ H, 1, ?_, ?_⟩
    · rw [isCPTP_def]; simp [ContinuousLinearMap.adjoint_id]
    · rw [recoversChannel_def]
      refine ⟨zero_le_one, fun ρ hPρ _ => ?_⟩
      have hP0 : C.starProjection = 0 := by
        ext x
        simp only [zero_apply]
        have hm : C.starProjection x ∈ C := Submodule.starProjection_apply_mem C x
        rw [hC, Submodule.mem_bot] at hm
        rw [← hC] at hm
        exact hm
      have hρ0 : ρ = 0 := by rw [← hPρ, hP0, ContinuousLinearMap.zero_comp]
      simp [hρ0]
  by_cases hι : IsEmpty ι
  · refine (corrects_def C E).mpr ⟨1, fun _ => ContinuousLinearMap.id ℂ H, 0, ?_, ?_⟩
    · rw [isCPTP_def]; simp [ContinuousLinearMap.adjoint_id]
    · rw [recoversChannel_def]; exact ⟨le_rfl, fun ρ _ _ => by simp⟩
  rw [not_isEmpty_iff] at hι
  obtain ⟨e₀, he₀C, _, he₀in⟩ := exists_unit_mem_of_ne_bot hC
  choose M hM using hKL
  have hM_inner : ∀ (a b : ι) (u v : H), u ∈ C → v ∈ C →
      ⟪E a u, E b v⟫_ℂ = M a b * ⟪u, v⟫_ℂ := fun a b u v hu hv => by
    have happ := congrArg (fun L : H →L[ℂ] H => ⟪u, L v⟫_ℂ) (hM a b)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, inner_smul_right] at happ
    rw [starProjection_eq_id_on_mem hv] at happ
    have hadj1 : ⟪u, C.starProjection ((E a).adjoint ((E b) v))⟫_ℂ =
        ⟪C.starProjection u, (E a).adjoint ((E b) v)⟫_ℂ := by
      nth_rw 1 [← starProjection_selfAdjoint C]
      exact ContinuousLinearMap.adjoint_inner_right _ _ _
    rw [hadj1, starProjection_eq_id_on_mem hu, ContinuousLinearMap.adjoint_inner_right] at happ
    exact happ
  have hM_entry : ∀ a b : ι, M a b = ⟪E a e₀, E b e₀⟫_ℂ := fun a b => by
    rw [hM_inner a b e₀ e₀ he₀C he₀C, he₀in, mul_one]
  let Cmat : Matrix ι ι ℂ := fun a b => M a b
  have hHerm : Cmat.IsHermitian := by
    ext a b
    change star (Cmat b a) = Cmat a b
    rw [show Cmat b a = M b a from rfl, show Cmat a b = M a b from rfl, hM_entry, hM_entry,
      RCLike.star_def, inner_conj_symm]
  let U : Matrix ι ι ℂ := hHerm.eigenvectorUnitary
  let d : ι → ℝ := hHerm.eigenvalues
  let Fop : ι → H →L[ℂ] H := fun k => ∑ a : ι, (U a k) • E a
  have hF_inner : ∀ (j k : ι) (u v : H), u ∈ C → v ∈ C →
      ⟪Fop j u, Fop k v⟫_ℂ = (if j = k then (d k : ℂ) else 0) * ⟪u, v⟫_ℂ := by
    intro j k u v hu hv
    simp only [Fop, sum_apply, smul_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, hM_inner _ _ u v hu hv]
    have hmat : ∑ b : ι, U b k * ∑ a : ι, starRingEnd ℂ (U a j) * (M a b * ⟪u, v⟫_ℂ) =
        (Uᴴ * Cmat * U) j k * ⟪u, v⟫_ℂ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
        starRingEnd_apply]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
        simp only [Cmat]; ring
    rw [hmat]
    have hdiag := congrArg (fun X : Matrix ι ι ℂ => X j k)
      hHerm.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_apply, Function.comp_apply] at hdiag
    change (Uᴴ * Cmat * U) j k * ⟪u, v⟫_ℂ = _
    rw [hdiag]
    split_ifs with hjk
    · subst hjk; simp [d]
    · simp
  have hd_nonneg : ∀ k : ι, 0 ≤ d k := fun k => by
    have h := hF_inner k k e₀ e₀ he₀C he₀C
    simp only [↓reduceIte, he₀in, mul_one, inner_self_eq_norm_sq_to_K] at h
    have hre : ((‖Fop k e₀‖ ^ 2 : ℝ) : ℂ) = (d k : ℂ) := by
      simpa [Complex.ofReal_pow] using h
    have hre' : ‖Fop k e₀‖ ^ 2 = d k := Complex.ofReal_inj.mp hre
    rw [← hre']; exact sq_nonneg _
  have hF_zero : ∀ k : ι, d k = 0 → ∀ u ∈ C, Fop k u = 0 := fun k hdk u hu => by
    have h := hF_inner k k u u hu hu
    simp only [↓reduceIte, hdk, Complex.ofReal_zero, zero_mul] at h
    exact inner_self_eq_zero.mp h
  let PosIdx : Finset ι := Finset.univ.filter fun k => 0 < d k
  let L : ι → H →L[ℂ] H := fun k =>
    if 0 < d k then ((Real.sqrt (d k) : ℝ) : ℂ)⁻¹ • Fop k else 0
  have hF_eq_sqrt_L : ∀ k : ι, ∀ u ∈ C,
      Fop k u = ((Real.sqrt (d k) : ℝ) : ℂ) • L k u := fun k u hu => by
    by_cases hdk : 0 < d k
    · simp only [L, hdk, ↓reduceIte, smul_apply, smul_smul]
      have hne : ((Real.sqrt (d k) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdk).ne'
      rw [mul_inv_cancel₀ hne, one_smul]
    · have hd0 : d k = 0 := le_antisymm (not_lt.mp hdk) (hd_nonneg k)
      simp [hF_zero k hd0 u hu, hd0]
  have hL_inner : ∀ (j k : ι) (u v : H), u ∈ C → v ∈ C → 0 < d j → 0 < d k →
      ⟪L j u, L k v⟫_ℂ = if j = k then ⟪u, v⟫_ℂ else 0 := by
    intro j k u v hu hv hdj hdk
    simp only [L, hdj, hdk, ↓reduceIte, smul_apply, inner_smul_left, inner_smul_right,
      hF_inner j k u v hu hv]
    split_ifs with hjk
    · subst hjk
      have hsq : ((Real.sqrt (d j) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdj).ne'
      have hmul : (((Real.sqrt (d j) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (d j) : ℝ) : ℂ)⁻¹) *
          (d j : ℂ) = 1 := by
        have hs : ((Real.sqrt (d j) : ℝ) : ℂ) * ((Real.sqrt (d j) : ℝ) : ℂ) = (d j : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt hdj.le
        rw [← hs]; field_simp [hsq]
      simp only [map_inv₀, Complex.conj_ofReal]
      linear_combination ⟪u, v⟫_ℂ * hmul
    · simp
  let W : ι → Submodule ℂ H := fun k => C.map (L k).toLinearMap
  have hW_orth : ∀ j ∈ PosIdx, ∀ k ∈ PosIdx, j ≠ k →
      ∀ x ∈ W j, ∀ y ∈ W k, ⟪x, y⟫_ℂ = 0 := by
    intro j hj k hk hjk x hx y hy
    rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
    have hdj : 0 < d j := (Finset.mem_filter.mp hj).2
    have hdk : 0 < d k := (Finset.mem_filter.mp hk).2
    change ⟪L j u, L k v⟫_ℂ = 0
    simp [hL_inner j k u v hu hv hdj hdk, hjk]
  let Rmain : ι → H →L[ℂ] H := fun k =>
    if k ∈ PosIdx then C.starProjection.comp ((L k).adjoint.comp (W k).starProjection) else 0
  have hRmain_on_L : ∀ k ∈ PosIdx, ∀ u ∈ C, Rmain k (L k u) = u := by
    intro k hk u hu
    have hdk : 0 < d k := (Finset.mem_filter.mp hk).2
    have hmemW : L k u ∈ W k := Submodule.mem_map_of_mem hu
    simp only [Rmain, hk, ↓reduceIte, ContinuousLinearMap.comp_apply,
      starProjection_eq_id_on_mem hmemW]
    have hdiffC : C.starProjection ((L k).adjoint (L k u)) - u ∈ C :=
      C.sub_mem (Submodule.starProjection_apply_mem C _) hu
    have horth : ∀ w ∈ C, ⟪w, C.starProjection ((L k).adjoint (L k u)) - u⟫_ℂ = 0 := fun w hw => by
      rw [inner_sub_right]
      have h1 : ⟪w, C.starProjection ((L k).adjoint (L k u))⟫_ℂ =
          ⟪w, (L k).adjoint (L k u)⟫_ℂ := by
        nth_rw 1 [← starProjection_selfAdjoint C]
        rw [ContinuousLinearMap.adjoint_inner_right, starProjection_eq_id_on_mem hw]
      rw [h1, ContinuousLinearMap.adjoint_inner_right, hL_inner k k w u hw hu hdk hdk]
      simp
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth _ hdiffC))
  have hRmain_orth : ∀ k ∈ PosIdx, ∀ j ∈ PosIdx, j ≠ k → ∀ u ∈ C, Rmain k (L j u) = 0 := by
    intro k hk j hj hjk u hu
    have hmemWj : L j u ∈ W j := Submodule.mem_map_of_mem hu
    have hmemWk_orth : L j u ∈ (W k)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro y hy
      rw [← inner_conj_symm]
      simp [hW_orth j hj k hk hjk _ hmemWj y hy]
    have hproj0 : (W k).starProjection (L j u) = 0 :=
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero (W k).zero_mem fun w hw => by
        rw [sub_zero]; exact (Submodule.mem_orthogonal' (W k) _).mp hmemWk_orth w hw
    simp [Rmain, hk, hproj0]
  have hRmain_adj_comp : ∀ k : ι,
      (Rmain k).adjoint.comp (Rmain k) = if k ∈ PosIdx then (W k).starProjection else 0 := by
    intro k
    by_cases hk : k ∈ PosIdx
    · simp only [hk, ↓reduceIte]
      have hdk : 0 < d k := (Finset.mem_filter.mp hk).2
      ext x : 1
      refine ext_inner_right ℂ fun y => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
      let xW := (W k).starProjection x
      let yW := (W k).starProjection y
      have hxW : xW ∈ W k := Submodule.starProjection_apply_mem (W k) x
      have hyW : yW ∈ W k := Submodule.starProjection_apply_mem (W k) y
      rcases Submodule.mem_map.mp hxW with ⟨ux, hux, hLx⟩
      rcases Submodule.mem_map.mp hyW with ⟨uy, huy, hLy⟩
      have hRx : Rmain k x = ux := by
        have hPxW : (W k).starProjection xW = xW := starProjection_eq_id_on_mem hxW
        have h1 : Rmain k x = Rmain k xW := by simp [Rmain, hk, xW, hPxW]
        rw [h1, ← hLx]; exact hRmain_on_L k hk ux hux
      have hRy : Rmain k y = uy := by
        have hPyW : (W k).starProjection yW = yW := starProjection_eq_id_on_mem hyW
        have h1 : Rmain k y = Rmain k yW := by simp [Rmain, hk, yW, hPyW]
        rw [h1, ← hLy]; exact hRmain_on_L k hk uy huy
      rw [hRx, hRy]
      have hLxy : ⟪ux, uy⟫_ℂ = ⟪xW, yW⟫_ℂ := by
        rw [← hLx, ← hLy]
        change ⟪ux, uy⟫_ℂ = ⟪L k ux, L k uy⟫_ℂ
        simp [hL_inner k k ux uy hux huy hdk hdk]
      have hPxy : ⟪xW, yW⟫_ℂ = ⟪xW, y⟫_ℂ := by
        have hyo : y - yW ∈ (W k)ᗮ := Submodule.sub_starProjection_mem_orthogonal y
        have ho : ⟪xW, y - yW⟫_ℂ = 0 := by
          rw [← inner_conj_symm]; simp [(Submodule.mem_orthogonal' (W k) _).mp hyo xW hxW]
        rw [inner_sub_right, sub_eq_zero] at ho
        exact ho.symm
      exact hLxy.trans hPxy
    · simp [Rmain, hk]
  have hP_comp_zero : ∀ j ∈ PosIdx, ∀ k ∈ PosIdx, j ≠ k →
      ((W j).starProjection).comp (W k).starProjection = 0 := by
    intro j hj k hk hjk
    ext x
    have hx : (W k).starProjection x ∈ W k := Submodule.starProjection_apply_mem (W k) x
    have horth : (W k).starProjection x ∈ (W j)ᗮ := by
      rw [Submodule.mem_orthogonal']
      exact fun y hy => hW_orth k hk j hj hjk.symm _ hx y hy
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (W j).zero_mem fun w hw => by
      rw [sub_zero]; exact (Submodule.mem_orthogonal' (W j) _).mp horth w hw
  let Ptot : H →L[ℂ] H := ∑ k ∈ PosIdx, (W k).starProjection
  let Rrest : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - Ptot
  have hPtot_sa : Ptot.adjoint = Ptot := by
    simp only [Ptot, map_sum, starProjection_selfAdjoint]
  have hPtot_idem : Ptot.comp Ptot = Ptot := by
    ext x
    simp only [Ptot, ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hterm : ∀ k ∈ PosIdx,
        (W k).starProjection ((W j).starProjection x) =
          if k = j then (W j).starProjection x else 0 := fun k hk => by
      split_ifs with hkj
      · rw [hkj]
        exact congrArg (fun T : H →L[ℂ] H => T x) (starProjection_comp_self (W j))
      · exact congrArg (fun T : H →L[ℂ] H => T x) (hP_comp_zero k hk j hj hkj)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hj]
  have hRrest_adj_comp : Rrest.adjoint.comp Rrest = Rrest := by
    have hsa : Rrest.adjoint = Rrest := by
      simp [Rrest, map_sub, ContinuousLinearMap.adjoint_id, hPtot_sa]
    rw [hsa]
    simp only [Rrest, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hPtot_idem]
    abel
  have hRmain_Fop : ∀ (k j : ι),
      (Rmain k).comp ((Fop j).comp C.starProjection) =
        if k ∈ PosIdx ∧ j = k then ((Real.sqrt (d k) : ℝ) : ℂ) • C.starProjection else 0 := by
    intro k j
    ext x
    have hPx : C.starProjection x ∈ C := Submodule.starProjection_apply_mem C x
    simp only [ContinuousLinearMap.comp_apply]
    rw [hF_eq_sqrt_L j _ hPx, map_smul]
    by_cases hk : k ∈ PosIdx
    · by_cases hjk : j = k
      · subst hjk
        simp only [hk, and_self, ↓reduceIte, hRmain_on_L j hk _ hPx, smul_apply]
      · simp only [hjk, and_false, ↓reduceIte, zero_apply]
        by_cases hj : j ∈ PosIdx
        · rw [hRmain_orth k hk j hj hjk _ hPx, smul_zero]
        · have hdj0 : ¬ 0 < d j := by simpa [PosIdx] using hj
          simp [L, hdj0]
    · simp [hk, Rmain]
  have hRrest_Fop : ∀ j : ι, Rrest.comp ((Fop j).comp C.starProjection) = 0 := by
    intro j
    ext x
    have hPx : C.starProjection x ∈ C := Submodule.starProjection_apply_mem C x
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    by_cases hj : j ∈ PosIdx
    · rw [hF_eq_sqrt_L j _ hPx, map_smul]
      suffices Rrest (L j (C.starProjection x)) = 0 by rw [this, smul_zero]
      have hmemWj : L j (C.starProjection x) ∈ W j := Submodule.mem_map_of_mem hPx
      have hPtot_Lj : Ptot (L j (C.starProjection x)) = L j (C.starProjection x) := by
        simp only [Ptot, sum_apply]
        have hterm : ∀ k ∈ PosIdx, (W k).starProjection (L j (C.starProjection x)) =
            if k = j then L j (C.starProjection x) else 0 := fun k hk => by
          split_ifs with hkj
          · subst hkj; exact starProjection_eq_id_on_mem hmemWj
          · have heq0 := congrArg (fun T : H →L[ℂ] H => T (L j (C.starProjection x)))
              (hP_comp_zero k hk j hj hkj)
            simpa [starProjection_eq_id_on_mem hmemWj] using heq0
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [hj]
      simp [Rrest, hPtot_Lj]
    · have hdj0 : d j = 0 := le_antisymm (not_lt.mp (by simpa [PosIdx] using hj)) (hd_nonneg j)
      rw [hF_zero j hdj0 _ hPx, map_zero]
  have hUnitary_sum : ∀ ρ : H →L[ℂ] H,
      ∑ a : ι, (E a).comp (ρ.comp (E a).adjoint) =
        ∑ j : ι, (Fop j).comp (ρ.comp (Fop j).adjoint) := fun ρ => by
    have hUU : U * Uᴴ = 1 := by
      have h := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose] using h
    refine (calc
      ∑ j : ι, (Fop j).comp (ρ.comp (Fop j).adjoint)
        = ∑ j : ι, ∑ a : ι, ∑ b : ι,
            (U a j * starRingEnd ℂ (U b j)) • ((E a).comp (ρ.comp (E b).adjoint)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          ext x
          have hFadj : (Fop j).adjoint = ∑ b : ι, starRingEnd ℂ (U b j) • (E b).adjoint := by
            ext z
            refine ext_inner_right ℂ fun w => ?_
            simp only [Fop, sum_apply, smul_apply, ContinuousLinearMap.adjoint_inner_left,
              sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
              star_star]
          simp only [Fop, hFadj, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
            map_sum, map_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
      _ = ∑ a : ι, ∑ b : ι, (∑ j : ι, U a j * starRingEnd ℂ (U b j)) •
            ((E a).comp (ρ.comp (E b).adjoint)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_smul.symm
      _ = ∑ a : ι, ∑ b : ι, ((U * Uᴴ) a b) • ((E a).comp (ρ.comp (E b).adjoint)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => rfl
      _ = ∑ a : ι, (E a).comp (ρ.comp (E a).adjoint) := by
          simp_rw [hUU, Matrix.one_apply, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]).symm
  let Ropt : Option ι → H →L[ℂ] H
    | some k => Rmain k
    | none => Rrest
  let eqv : Fin (Fintype.card ι + 1) ≃ Option ι :=
    Fintype.equivOfCardEq (by simp [Fintype.card_option])
  let Rfin : Fin (Fintype.card ι + 1) → H →L[ℂ] H := fun i => Ropt (eqv i)
  let c_tot : ℝ := ∑ j ∈ PosIdx, d j
  refine (corrects_def C E).mpr ⟨Fintype.card ι + 1, Rfin, c_tot, ?_, ?_⟩
  · rw [isCPTP_def]
    have hbij : ∑ i : Fin (Fintype.card ι + 1), (Rfin i).adjoint.comp (Rfin i) =
        ∑ o : Option ι, (Ropt o).adjoint.comp (Ropt o) :=
      eqv.sum_comp fun o => (Ropt o).adjoint.comp (Ropt o)
    rw [hbij, Fintype.sum_option]
    simp only [Ropt, hRrest_adj_comp, hRmain_adj_comp]
    have hsumP : (∑ x : ι, if x ∈ PosIdx then (W x).starProjection else 0) = Ptot := by
      simp only [Ptot, ← Finset.sum_filter]
      congr 1; ext k; simp [PosIdx]
    rw [hsumP]
    simp [Rrest]
  · rw [recoversChannel_def]
    refine ⟨Finset.sum_nonneg fun j _ => hd_nonneg j, fun ρ hPρ hρP => ?_⟩
    have dinner' : ∀ Rk : H →L[ℂ] H,
        ∑ a : ι, Rk.comp ((E a).comp (ρ.comp ((E a).adjoint.comp Rk.adjoint))) =
          ∑ j : ι, (Rk.comp ((Fop j).comp C.starProjection)).comp
            (ρ.comp (Rk.comp ((Fop j).comp C.starProjection)).adjoint) := fun Rk => by
      have hρ_eq : ρ = C.starProjection.comp (ρ.comp C.starProjection) := by rw [hρP, hPρ]
      have hsumL : ∀ G : ι → H →L[ℂ] H,
          ∑ x : ι, Rk.comp ((G x).comp (ρ.comp ((G x).adjoint.comp Rk.adjoint))) =
            Rk.comp ((∑ x : ι, (G x).comp (ρ.comp (G x).adjoint)).comp Rk.adjoint) := fun G => by
        ext z; simp [sum_apply, map_sum]
      calc
        ∑ a : ι, Rk.comp ((E a).comp (ρ.comp ((E a).adjoint.comp Rk.adjoint)))
          = Rk.comp ((∑ a : ι, (E a).comp (ρ.comp (E a).adjoint)).comp Rk.adjoint) := hsumL E
        _ = Rk.comp ((∑ j : ι, (Fop j).comp (ρ.comp (Fop j).adjoint)).comp Rk.adjoint) := by
            rw [hUnitary_sum ρ]
        _ = ∑ j : ι, Rk.comp ((Fop j).comp (ρ.comp ((Fop j).adjoint.comp Rk.adjoint))) :=
            (hsumL Fop).symm
        _ = ∑ j : ι, (Rk.comp ((Fop j).comp C.starProjection)).comp
              (ρ.comp (Rk.comp ((Fop j).comp C.starProjection)).adjoint) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            conv_lhs => rw [hρ_eq]
            simp only [ContinuousLinearMap.adjoint_comp, starProjection_selfAdjoint,
              ContinuousLinearMap.comp_assoc]
    simp_rw [dinner']
    have hbij :
        ∑ i : Fin (Fintype.card ι + 1), ∑ j : ι,
            ((Rfin i).comp ((Fop j).comp C.starProjection)).comp
              (ρ.comp ((Rfin i).comp ((Fop j).comp C.starProjection)).adjoint) =
          ∑ o : Option ι, ∑ j : ι,
            ((Ropt o).comp ((Fop j).comp C.starProjection)).comp
              (ρ.comp ((Ropt o).comp ((Fop j).comp C.starProjection)).adjoint) :=
      eqv.sum_comp fun o => ∑ j : ι,
        ((Ropt o).comp ((Fop j).comp C.starProjection)).comp
          (ρ.comp ((Ropt o).comp ((Fop j).comp C.starProjection)).adjoint)
    rw [hbij, Fintype.sum_option]
    simp only [Ropt, hRrest_Fop, map_zero, ContinuousLinearMap.zero_comp,
      Finset.sum_const_zero, zero_add]
    have hEach : ∀ k : ι,
        ∑ j : ι, ((Rmain k).comp ((Fop j).comp C.starProjection)).comp
            (ρ.comp ((Rmain k).comp ((Fop j).comp C.starProjection)).adjoint) =
          if k ∈ PosIdx then (d k : ℂ) • ρ else 0 := fun k => by
      simp_rw [hRmain_Fop k]
      by_cases hk : k ∈ PosIdx
      · have hdk : 0 < d k := (Finset.mem_filter.mp hk).2
        have hterm : ∀ j : ι,
            (if k ∈ PosIdx ∧ j = k then ((Real.sqrt (d k) : ℝ) : ℂ) • C.starProjection else 0).comp
              (ρ.comp (if k ∈ PosIdx ∧ j = k then
                ((Real.sqrt (d k) : ℝ) : ℂ) • C.starProjection else 0).adjoint) =
              if j = k then (d k : ℂ) • ρ else 0 := fun j => by
          by_cases hjk : j = k
          · rw [hjk]
            have hc : k ∈ PosIdx ∧ k = k := ⟨hk, rfl⟩
            simp only [hc, and_self, ↓reduceIte]
            ext z
            simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smulₛₗ,
              starProjection_selfAdjoint, smul_smul]
            have hρz : C.starProjection (ρ (C.starProjection z)) = ρ z := by
              have h1 := congrArg (fun L : H →L[ℂ] H => C.starProjection (L z)) hρP
              have h2 := congrArg (fun L : H →L[ℂ] H => L z) hPρ
              simpa [ContinuousLinearMap.comp_apply] using h1.trans h2
            rw [hρz]
            congr 1
            simp only [RingHom.id_apply, Complex.conj_ofReal]
            exact_mod_cast Real.mul_self_sqrt hdk.le
          · simp [hjk]
        rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq']
        simp [hk]
      · simp [hk]
    simp_rw [hEach]
    rw [← Finset.sum_filter]
    have hflt : (Finset.univ.filter fun k : ι => k ∈ PosIdx) = PosIdx := by
      ext k; simp [PosIdx]
    rw [hflt, ← Finset.sum_smul]
    simp [c_tot]

/-- **Theorem 2.4(2) (Knill–Laflamme Exact Correction)**:
A quantum code `C ⊆ H` is recoverable from a finite error family `E` via a CPTP Kraus recovery
channel (`Corrects C E`) if and only if for all `a, b`, `P (E a)† (E b) P = c_{ab} • P` for some
scalar `c_{ab} ∈ ℂ`, where `P = C.starProjection`. -/
theorem knill_laflamme_correction (C : Submodule ℂ H) (E : ι → H →L[ℂ] H) :
    Corrects C E ↔
      ∀ a b : ι, ∃ cab : ℂ,
        C.starProjection.comp ((E a).adjoint.comp ((E b).comp C.starProjection)) =
          cab • C.starProjection :=
  ⟨kl_matrix_of_corrects, corrects_of_kl_matrix⟩

/-- Equivalence stated in Theorem 2.4(2): exact correction of `E` is equivalent
to detection of the product error family `{(E a)† (E b)}_{a, b}`. -/
theorem corrects_iff_detects_products (C : Submodule ℂ H) (E : ι → H →L[ℂ] H) :
    Corrects C E ↔ Detects C (fun p : ι × ι => (E p.1).adjoint.comp (E p.2)) := by
  rw [knill_laflamme_correction, knill_laflamme_detection]
  refine ⟨fun h ⟨a, b⟩ => ?_, fun h a b => ?_⟩
  · obtain ⟨cab, hcab⟩ := h a b
    exact ⟨cab, by simpa [ContinuousLinearMap.comp_assoc] using hcab⟩
  · obtain ⟨cab, hcab⟩ := h (a, b)
    exact ⟨cab, by simpa [ContinuousLinearMap.comp_assoc] using hcab⟩

/-- When the error family `E` is itself trace-preserving (`IsCPTP E`) and `C ≠ ⊥`, any CPTP recovery
channel `R` recovering `E` on `C` has exact proportionality constant `c = 1`. -/
theorem recoversChannel_const_eq_one_of_isCPTP {κ : Type*} [Fintype κ]
    {C : Submodule ℂ H} (hC : C ≠ ⊥) {E : ι → H →L[ℂ] H} (hE : IsCPTP E)
    {R : κ → H →L[ℂ] H} (hR : IsCPTP R)
    {c : ℝ} (hRec : RecoversChannel R C E c) : c = 1 := by
  rw [isCPTP_def] at hE hR
  rw [recoversChannel_def] at hRec
  obtain ⟨e₀, he₀C, _, he₀in⟩ := exists_unit_mem_of_ne_bot hC
  let ρ₀ : H →L[ℂ] H := InnerProductSpace.rankOne ℂ e₀ e₀
  have hPρ : C.starProjection.comp ρ₀ = ρ₀ := by
    ext z; simp [ρ₀, starProjection_eq_id_on_mem he₀C]
  have hρP : ρ₀.comp C.starProjection = ρ₀ := by
    ext z; simp only [ContinuousLinearMap.comp_apply, ρ₀, InnerProductSpace.rankOne_apply]
    congr 1
    have hz : z - C.starProjection z ∈ Cᗮ := Submodule.sub_starProjection_mem_orthogonal z
    have ho : ⟪e₀, z - C.starProjection z⟫_ℂ = 0 := by
      rw [← inner_conj_symm]; simp [(Submodule.mem_orthogonal' C _).mp hz e₀ he₀C]
    rw [inner_sub_right, sub_eq_zero] at ho
    exact ho.symm
  let b := stdOrthonormalBasis ℂ H
  have hEq := hRec.2 ρ₀ hPρ hρP
  have htr :
      ∑ i, ⟪b i, (∑ k : κ, ∑ a : ι,
        (R k).comp ((E a).comp (ρ₀.comp ((E a).adjoint.comp (R k).adjoint)))) (b i)⟫_ℂ =
      ∑ i, ⟪b i, ((c : ℂ) • ρ₀) (b i)⟫_ℂ := by rw [hEq]
  have hRHS : ∑ i, ⟪b i, ((c : ℂ) • ρ₀) (b i)⟫_ℂ = (c : ℂ) := by
    simp only [smul_apply, inner_smul_right, ← Finset.mul_sum, ρ₀,
      InnerProductSpace.rankOne_apply]
    have hparseval : ∑ i, ⟪b i, e₀⟫_ℂ * ⟪e₀, b i⟫_ℂ = ⟪e₀, e₀⟫_ℂ :=
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (b.sum_inner_mul_inner e₀ e₀)
    rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _, hparseval, he₀in, mul_one]
  have hLHS :
      ∑ i, ⟪b i, (∑ k : κ, ∑ a : ι,
        (R k).comp ((E a).comp (ρ₀.comp ((E a).adjoint.comp (R k).adjoint)))) (b i)⟫_ℂ = 1 := by
    simp only [sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
      ρ₀, InnerProductSpace.rankOne_apply, map_smul, inner_smul_right]
    rw [Finset.sum_comm]
    have hstep1 : ∀ k : κ,
        ∑ i, ∑ a : ι, ⟪e₀, (E a).adjoint ((R k).adjoint (b i))⟫_ℂ *
            ⟪b i, R k (E a e₀)⟫_ℂ =
          ∑ a : ι, ⟪R k (E a e₀), R k (E a e₀)⟫_ℂ := fun k => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hadj : ∀ i, ⟪e₀, (E a).adjoint ((R k).adjoint (b i))⟫_ℂ =
          ⟪R k (E a e₀), b i⟫_ℂ := fun i => by
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      simp_rw [hadj]
      exact b.sum_inner_mul_inner (R k (E a e₀)) (R k (E a e₀))
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hstep2 : ∀ a : ι,
        ∑ k : κ, ⟪R k (E a e₀), R k (E a e₀)⟫_ℂ = ⟪E a e₀, E a e₀⟫_ℂ := fun a => by
      have h1 := congrArg (fun L : H →L[ℂ] H => ⟪E a e₀, L (E a e₀)⟫_ℂ) hR
      simp only [sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, inner_sum] at h1
      exact (Finset.sum_congr rfl fun k _ => by
        rw [ContinuousLinearMap.adjoint_inner_right]).trans h1
    simp_rw [hstep2]
    have hstep3 : ∑ a : ι, ⟪E a e₀, E a e₀⟫_ℂ = ⟪e₀, e₀⟫_ℂ := by
      have h1 := congrArg (fun L : H →L[ℂ] H => ⟪e₀, L e₀⟫_ℂ) hE
      simp only [sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, inner_sum] at h1
      exact (Finset.sum_congr rfl fun a _ => by
        rw [ContinuousLinearMap.adjoint_inner_right]).trans h1
    rw [hstep3, he₀in]
  rw [hLHS, hRHS] at htr
  exact_mod_cast htr.symm

end Correction

end Papers.arxiv_2603_22336
