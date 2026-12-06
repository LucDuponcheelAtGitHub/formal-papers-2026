module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.EuclideanPlaneBasis

/-!
# Euclidean Plane Polynomial Fouling Systems (Degrees 0–3)

This module formalizes the coordinate PDEs and polynomial fouling-map characterizations of
Sections 5.1–5.3 (`ReebCosy.tex`, lines 968–1200, `arXiv:2607.17407v2`) on `(E^2, dx^2 + dy^2)`
with mechanical Hamiltonian `H = (1 / 2)(p_x^2 + p_y^2) + V(x, y)`:

1. **Degree 0 (`T_0`)**: closedness of `\flat T_0`, vanishing of `R_{T_0}`, and fouling
   characterization `\partial_x B_0 - \partial_y A_0 = 0`.
2. **Degree 1 (`T_0 + T_1`)**: obstruction table `R_{T_1}`, constancy of
   `(A_1, B_1, C_1)`, closedness condition `d(\flat(i_{dV} T_1)) = 0` (Eq. (5.5) and
   Eq. (5.19)), coordinate map `Ψ_{T_0} + Ψ_{T_1}`, and `isFoulingMap_plane_deg1_iff`.
3. **Degree 2 (`T_0 + T_1 + T_2`)**: obstruction table `R_{T_2}`,
   constancy of `(A_2, B_2, C_2, D_2)`, algebraic system `i_{dV} T_2 = 0`,
   and `isFoulingMap_plane_deg2_iff`.
4. **Degree 3 (`T_0 + T_1 + T_2 + T_3`)**: obstruction table `R_{T_3}` (lines 1150–1160),
   constancy of `(A_3, B_3, C_3, D_3, F_3)`, contraction `i_{dV} T_3`, coupled PDE system
   `R_{T_1} = i_{dV} T_3` with compatibility `\partial_y A_1 = \partial_x B_1`
   and `\partial_x C_1 = \partial_y B_1`, simplified `d(\flat(i_{dV} T_1)) = 0`,
   and `isFoulingMap_plane_deg3_iff`.

## Main declarations

- `Papers.arxiv_2607_17407.isClosed_flatVectorField_plane_iff`,
  `Papers.arxiv_2607_17407.foulingObstruction_plane_ofVectorField_eq_zero_iff`,
  `Papers.arxiv_2607_17407.isFoulingMap_plane_deg0_iff`
- `Papers.arxiv_2607_17407.foulingObstruction_planeSymmTensor1_eq_zero_iff`,
  `Papers.arxiv_2607_17407.isClosed_flat_contractFirst_planeSymmTensor1_const_iff`,
  `Papers.arxiv_2607_17407.isFoulingMap_plane_deg1_iff`,
  `Papers.arxiv_2607_17407.plane_deg1_bundleMap_apply`
- `Papers.arxiv_2607_17407.foulingObstruction_planeSymmTensor2_eq_zero_iff`,
  `Papers.arxiv_2607_17407.contractFirst_planeSymmTensor2_const_eq_zero_iff`,
  `Papers.arxiv_2607_17407.isFoulingMap_plane_deg2_iff`
- `Papers.arxiv_2607_17407.foulingObstruction_planeSymmTensor3_eq_zero_iff`,
  `foulingObstruction_planeSymmTensor1_eq_contractFirst_planeSymmTensor3_iff`,
  `Papers.arxiv_2607_17407.isClosed_flat_contractFirst_planeSymmTensor1_iff`,
  `Papers.arxiv_2607_17407.isFoulingMap_plane_deg3_iff`
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms
  isSymmetric_of_le_one)
open scoped ContDiff Manifold Topology

section PlaneSystems

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "𝔛E²" =>
  Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _)⟯
local notation "Ω¹E²" =>
  SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1
local notation "𝒯E²" =>
  ContravariantTensor 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))

/-! ### Section 5.1: Degree 0 (`T₀`) and Degree 1 (`T₀ + T₁`) -/

/-- Coordinate expansion `\flat(A₀ ∂_x + B₀ ∂_y) = A₀ dx + B₀ dy`. -/
theorem flatVectorField_plane (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) :
    flatVectorField euclideanMetric2 (A₀ • vecX + B₀ • vecY) =
      A₀ • dxForm + B₀ • dyForm := by
  rw [flatVectorField_add, flatVectorField_smul_contMDiffMap, flatVectorField_smul_contMDiffMap,
    dxForm_def, dyForm_def]

/-- Basis evaluations of `R_{T₀}` for `T₀ = A₀ ∂_x + B₀ ∂_y` on `E^2`. -/
theorem evalForms_vectorObstruction_plane (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) :
    evalForms (vectorObstruction euclideanMetric2 (A₀ • vecX + B₀ • vecY))
        ![dxForm, dxForm] = 0 ∧
      evalForms (vectorObstruction euclideanMetric2 (A₀ • vecX + B₀ • vecY))
        ![dxForm, dyForm] = partialX B₀ - partialY A₀ ∧
      evalForms (vectorObstruction euclideanMetric2 (A₀ • vecX + B₀ • vecY))
        ![dyForm, dxForm] = -(partialX B₀ - partialY A₀) ∧
      evalForms (vectorObstruction euclideanMetric2 (A₀ • vecX + B₀ • vecY))
        ![dyForm, dyForm] = 0 := by
  let T₀ := A₀ • vecX + B₀ • vecY
  have hdx : evalForms (ofVectorField T₀) ![dxForm] = A₀ := by ext q; simp [T₀]
  have hdy : evalForms (ofVectorField T₀) ![dyForm] = B₀ := by ext q; simp [T₀]
  have hxy : evalForms (vectorObstruction euclideanMetric2 T₀) ![dxForm, dyForm] =
      partialX B₀ - partialY A₀ := by
    have hneg : evalForms (foulingObstruction euclideanMetric2 (ofVectorField T₀))
        (fun j : Fin 2 ↦ planeBasisForm (![false, true] j)) =
        partialY A₀ - partialX B₀ := by
      rw [evalForms_foulingObstruction_basis, Fin.sum_univ_one]
      have h0 : Function.update (Fin.tail fun j : Fin 2 ↦ planeBasisForm (![false, true] j))
          0 (planeBasisForm false) = ![dxForm] :=
        funext fun i ↦ by fin_cases i; simp
      have h1 : (Fin.tail fun j : Fin 2 ↦ planeBasisForm (![false, true] j)) = ![dyForm] :=
        funext fun i ↦ by fin_cases i; simp [Fin.tail]
      rw [show planeBasisForm (![false, true] 0) = planeBasisForm false from rfl, h0, h1, hdx, hdy,
        Fin.succ_zero_eq_one]; simp
    rw [foulingObstruction_ofVectorField, evalForms_neg] at hneg
    have hb : (fun j : Fin 2 ↦ planeBasisForm (![false, true] j)) = ![dxForm, dyForm] :=
      funext fun j ↦ by fin_cases j <;> simp
    rw [hb] at hneg
    have hpos := congrArg Neg.neg hneg
    rw [neg_neg, neg_sub] at hpos; exact hpos
  refine ⟨?_, hxy, ?_, ?_⟩
  · have ha := vectorObstruction_antisymm euclideanMetric2 T₀ dxForm dxForm
    ext q; have hq := congrArg (· q) ha
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at hq
    change _ = (0 : ℝ); linarith
  · rw [vectorObstruction_antisymm euclideanMetric2 T₀ dyForm dxForm, hxy]
  · have ha := vectorObstruction_antisymm euclideanMetric2 T₀ dyForm dyForm
    ext q; have hq := congrArg (· q) ha
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at hq
    change _ = (0 : ℝ); linarith

/-- **Equation** (`ReebCosy.tex`, lines 981–983): `\flat(A₀ ∂_x + B₀ ∂_y)` is
closed if and only if `\partial_x B₀ - \partial_y A₀ = 0`. -/
theorem isClosed_flatVectorField_plane_iff (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) :
    (flatVectorField euclideanMetric2 (A₀ • vecX + B₀ • vecY)).IsClosed ↔
      partialX B₀ - partialY A₀ = 0 := by
  let T₀ := A₀ • vecX + B₀ • vecY
  rw [← vectorObstruction_eq_zero_iff_isClosed_flat euclideanMetric2 T₀]
  have htab := evalForms_vectorObstruction_plane A₀ B₀
  refine ⟨fun h ↦ ?_, fun h0 ↦ plane_evalForms_eq_zero_of_basis fun b ↦ ?_⟩
  · have he := congrArg (fun S ↦ evalForms S ![dxForm, dyForm]) h
    rw [htab.2.1, evalForms_zero] at he; exact he
  · have hpair : ∀ b₀ b₁ : Bool,
        evalForms (vectorObstruction euclideanMetric2 T₀)
          ![planeBasisForm b₀, planeBasisForm b₁] = 0 := by
      intro b₀ b₁; cases b₀ <;> cases b₁
      · simpa only [planeBasisForm_false] using htab.1
      · simpa only [planeBasisForm_false, planeBasisForm_true, h0] using htab.2.1
      · simpa only [planeBasisForm_false, planeBasisForm_true, h0, neg_zero] using htab.2.2.1
      · simpa only [planeBasisForm_true] using htab.2.2.2
    rw [show (fun j : Fin 2 ↦ planeBasisForm (b j)) = ![planeBasisForm (b 0), planeBasisForm (b 1)]
      from funext fun j ↦ by fin_cases j <;> rfl]
    exact hpair (b 0) (b 1)

/-- Vanishing of `R_{T₀}` for `T₀ = A₀ ∂_x + B₀ ∂_y` on `E^2`. -/
theorem foulingObstruction_plane_ofVectorField_eq_zero_iff (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) :
    foulingObstruction euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) = 0 ↔
      partialX B₀ - partialY A₀ = 0 := by
  rw [foulingObstruction_ofVectorField, neg_eq_zero,
    vectorObstruction_eq_zero_iff_isClosed_flat, isClosed_flatVectorField_plane_iff]

/-- Degree-0 fouling characterization on `E^2` (Eq. (5.2), lines 981–983). -/
theorem isFoulingMap_plane_deg0_iff (V A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian euclideanMetric2 V)
        (bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY))) ↔
      partialX B₀ - partialY A₀ = 0 :=
  (isFoulingMap_ofVectorField_iff_isClosed_flat euclideanMetric2 _ V).trans
    (isClosed_flatVectorField_plane_iff A₀ B₀)

/-- Momentum coordinates `(p_x, p_y)` of `Ψ_{T₀}` for `T₀ = A₀ ∂_x + B₀ ∂_y`. -/
theorem plane_deg0_bundleMap_px_py (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (α : CotangentBundle I₂ E²) :
    px (bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) α) =
        A₀ α.proj ∧
      py (bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) α) =
        B₀ α.proj := by
  refine ⟨?_, ?_⟩
  · rw [px_bundleMapOfTensor_apply, bundleMapOfTensor_ofVectorField, euclideanMetric2.apply_comm,
      euclideanMetric2_vecX, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, degreeOneEquiv_dxForm_apply, degreeOneEquiv_dxForm_apply,
      proj_zero_vecX, proj_zero_vecY]
    ring
  · rw [py_bundleMapOfTensor_apply, bundleMapOfTensor_ofVectorField, euclideanMetric2.apply_comm,
      euclideanMetric2_vecY, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, degreeOneEquiv_dyForm_apply, degreeOneEquiv_dyForm_apply,
      proj_one_vecX, proj_one_vecY]
    ring

/-- **Equation** (`ReebCosy.tex`, lines 994–1003): all 8 basis values of `R_{T₁}` on
`(dx, dy)^3` for `T₁ = planeSymmTensor1 A₁ B₁ C₁`. -/
theorem evalForms_foulingObstruction_planeSymmTensor1 (A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯) :
    evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁))
        ![dxForm, dxForm, dxForm] = partialX A₁ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁))
        ![dxForm, dxForm, dyForm] = partialY A₁ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁))
        ![dyForm, dxForm, dxForm] = (2 : ℝ) • partialX B₁ - partialY A₁ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁))
        ![dxForm, dyForm, dxForm] = partialY A₁ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁))
        ![dyForm, dyForm, dxForm] = partialX C₁ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁))
        ![dxForm, dyForm, dyForm] = (2 : ℝ) • partialY B₁ - partialX C₁ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁))
        ![dyForm, dxForm, dyForm] = partialX C₁ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁))
        ![dyForm, dyForm, dyForm] = partialY C₁ := by
  rw [planeSymmTensor1_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine eval_RT_at _ _ ![false, false, false] 0
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp)
  · refine eval_RT_at _ _ ![false, false, true] 1
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp)
  · refine eval_RT_at _ _ ![true, false, false] 0
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul]; ring)
  · refine eval_RT_at _ _ ![false, true, false] 1
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp)
  · refine eval_RT_at _ _ ![true, true, false] 1
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp)
  · refine eval_RT_at _ _ ![false, true, true] 2
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul]; ring)
  · refine eval_RT_at _ _ ![true, false, true] 1
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp)
  · refine eval_RT_at _ _ ![true, true, true] 2
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp; ring)

/-- Vanishing of `R_{T₁}` is equivalent to constancy of `(A₁, B₁, C₁)` (`ReebCosy.tex`,
line 1004). -/
theorem foulingObstruction_planeSymmTensor1_eq_zero_iff (A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯) :
    foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) = 0 ↔
      ∃ a₁ b₁ c₁ : ℝ, A₁ = constFun a₁ ∧ B₁ = constFun b₁ ∧ C₁ = constFun c₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨a₁, b₁, c₁, hA, hB, hC⟩ ↦ ?_⟩
  · have htab := evalForms_foulingObstruction_planeSymmTensor1 A₁ B₁ C₁
    have ev0 : ∀ α : Fin 3 → Ω¹E²,
        evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁)) α = 0 :=
      fun α ↦ by rw [h, evalForms_zero]
    have hAx : partialX A₁ = 0 := by simpa [htab.1] using ev0 ![dxForm, dxForm, dxForm]
    have hAy : partialY A₁ = 0 := by simpa [htab.2.1] using ev0 ![dxForm, dxForm, dyForm]
    have hCx : partialX C₁ = 0 := by
      simpa [htab.2.2.2.2.1] using ev0 ![dyForm, dyForm, dxForm]
    have hCy : partialY C₁ = 0 := by
      simpa [htab.2.2.2.2.2.2.2] using ev0 ![dyForm, dyForm, dyForm]
    have hBx : partialX B₁ = 0 := by
      have h' : (2 : ℝ) • partialX B₁ - partialY A₁ = 0 := by
        simpa [htab.2.2.1] using ev0 ![dyForm, dxForm, dxForm]
      exact partial_eq_zero_of_smul_eq_zero (by simpa [hAy] using h') two_ne_zero
    have hBy : partialY B₁ = 0 := by
      have h' : (2 : ℝ) • partialY B₁ - partialX C₁ = 0 := by
        simpa [htab.2.2.2.2.2.1] using ev0 ![dxForm, dyForm, dyForm]
      exact partial_eq_zero_of_smul_eq_zero (by simpa [hCx] using h') two_ne_zero
    obtain ⟨a₁, rfl⟩ := isConst_of_partial_eq_zero hAx hAy
    obtain ⟨b₁, rfl⟩ := isConst_of_partial_eq_zero hBx hBy
    obtain ⟨c₁, rfl⟩ := isConst_of_partial_eq_zero hCx hCy
    exact ⟨a₁, b₁, c₁, rfl, rfl, rfl⟩
  · subst hA; subst hB; subst hC; rw [planeSymmTensor1_def]
    simpa only [show ![constFun a₁, constFun b₁, constFun c₁] =
        fun m : Fin 3 ↦ constFun (![a₁, b₁, c₁] m) from funext fun m ↦ by fin_cases m <;> rfl]
      using foulingObstruction_planeSymmTensor_const ![a₁, b₁, c₁]

/-- Coordinate basis evaluations of `i_{dV} T₁` for `T₁ = planeSymmTensor1 A₁ B₁ C₁`. -/
theorem evalForms_contractFirst_planeSymmTensor1 (V A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯) :
    evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
        (planeSymmTensor1 A₁ B₁ C₁)) ![dxForm] =
        A₁ * partialX V + B₁ * partialY V ∧
      evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
        (planeSymmTensor1 A₁ B₁ C₁)) ![dyForm] =
        B₁ * partialX V + C₁ * partialY V := by
  have h0 : ![dxForm] = fun j : Fin 1 ↦ planeBasisForm (![false] j) :=
    funext fun j ↦ by fin_cases j; simp
  have h1 : ![dyForm] = fun j : Fin 1 ↦ planeBasisForm (![true] j) :=
    funext fun j ↦ by fin_cases j; simp
  rw [planeSymmTensor1_def]
  refine ⟨?_, ?_⟩
  · rw [h0, evalForms_contractFirst_planeSymmTensor]
    have h0' : (⟨(Finset.univ.filter (fun j : Fin 1 ↦ ![false] j = true)).card, by
        have := (Finset.card_filter_le Finset.univ (fun j : Fin 1 ↦ ![false] j = true)).trans_eq
          (Fintype.card_fin 1); omega⟩ : Fin 3) = 0 := Fin.ext (by decide)
    have h1' : (⟨(Finset.univ.filter (fun j : Fin 1 ↦ ![false] j = true)).card + 1, by
        have := (Finset.card_filter_le Finset.univ (fun j : Fin 1 ↦ ![false] j = true)).trans_eq
          (Fintype.card_fin 1); omega⟩ : Fin 3) = 1 := Fin.ext (by decide)
    rw [h0', h1']; ext q; simp [mul_comm]
  · rw [h1, evalForms_contractFirst_planeSymmTensor]
    have h0' : (⟨(Finset.univ.filter (fun j : Fin 1 ↦ ![true] j = true)).card, by
        have := (Finset.card_filter_le Finset.univ (fun j : Fin 1 ↦ ![true] j = true)).trans_eq
          (Fintype.card_fin 1); omega⟩ : Fin 3) = 1 := Fin.ext (by decide)
    have h1' : (⟨(Finset.univ.filter (fun j : Fin 1 ↦ ![true] j = true)).card + 1, by
        have := (Finset.card_filter_le Finset.univ (fun j : Fin 1 ↦ ![true] j = true)).trans_eq
          (Fintype.card_fin 1); omega⟩ : Fin 3) = 2 := Fin.ext (by decide)
    rw [h0', h1']; ext q; simp [mul_comm]

/-- Closedness characterization of `\flat(i_{dV} T₁)` for arbitrary smooth `(A₁, B₁, C₁)` on
`E^2`. -/
theorem isClosed_flat_contractFirst_planeSymmTensor1_iff (V A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯) :
    (flatTensorOne euclideanMetric2
        (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
          (planeSymmTensor1 A₁ B₁ C₁))).IsClosed ↔
      (partialX B₁ - partialY A₁) * partialX V + (partialX C₁ - partialY B₁) * partialY V +
        (C₁ - A₁) * partialX (partialY V) +
        B₁ * (partialX (partialX V) - partialY (partialY V)) = 0 := by
  let S := contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V)) (planeSymmTensor1 A₁ B₁ C₁)
  let T := sharpOneForm euclideanMetric2 (flatTensorOne euclideanMetric2 S)
  have hS : ofVectorField T = S := ofVectorField_sharpOneForm_flatTensorOne euclideanMetric2 S
  have hfl : flatVectorField euclideanMetric2 T = flatTensorOne euclideanMetric2 S :=
    flatVectorField_sharpOneForm euclideanMetric2 _
  have hTS : T = evalForms S ![dxForm] • vecX + evalForms S ![dyForm] • vecY := by
    ext q
    let tE : E² := T q
    have hx : tE 0 = evalForms S ![dxForm] q := by
      rw [← hS, evalForms_ofVectorField, evalVectorField_apply, Matrix.cons_val_zero,
        degreeOneEquiv_dxForm_apply]; rfl
    have hy : tE 1 = evalForms S ![dyForm] q := by
      rw [← hS, evalForms_ofVectorField, evalVectorField_apply, Matrix.cons_val_zero,
        degreeOneEquiv_dyForm_apply]; rfl
    change tE = _
    rw [vec_eq_coord tE, hx, hy, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.smul_apply, ContMDiffSection.smul_apply]
    change (evalForms S ![dxForm] q • (eX : E²) + evalForms S ![dyForm] q • (eY : E²)) =
      (evalForms S ![dxForm] q • (vecX q : E²) + evalForms S ![dyForm] q • (vecY q : E²))
    rw [vecX_apply, vecY_apply]; exact PiLp.ext fun _ ↦ rfl
  rw [← hfl, hTS, isClosed_flatVectorField_plane_iff]
  have hcf := evalForms_contractFirst_planeSymmTensor1 V A₁ B₁ C₁
  rw [hcf.1, hcf.2]
  have hderiv : partialX (B₁ * partialX V + C₁ * partialY V) -
      partialY (A₁ * partialX V + B₁ * partialY V) =
      (partialX B₁ - partialY A₁) * partialX V + (partialX C₁ - partialY B₁) * partialY V +
        (C₁ - A₁) * partialX (partialY V) +
        B₁ * (partialX (partialX V) - partialY (partialY V)) := by
    simp only [partialX_add, partialY_add, partialX_mul, partialY_mul, partialX_partialY_comm V]
    ext q; simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
  rw [hderiv]

/-- **Equation** (`ReebCosy.tex`, line 1194): under `\partial_y A₁ = \partial_x B₁`
and `\partial_x C₁ = \partial_y B₁` (which hold automatically when `R_{T₁} = i_{dV} T₃`),
`d(\flat(i_{dV} T₁)) = 0` simplifies to
`(C₁ - A₁) \partial_x \partial_y V + B₁ (\partial_x \partial_x V - \partial_y \partial_y V) = 0`. -/
theorem isClosed_flat_contractFirst_planeSymmTensor1_of_compat_iff
    {V A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯}
    (h1 : partialY A₁ = partialX B₁) (h2 : partialX C₁ = partialY B₁) :
    (flatTensorOne euclideanMetric2
        (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
          (planeSymmTensor1 A₁ B₁ C₁))).IsClosed ↔
      (C₁ - A₁) * partialX (partialY V) +
        B₁ * (partialX (partialX V) - partialY (partialY V)) = 0 := by
  rw [isClosed_flat_contractFirst_planeSymmTensor1_iff, h1, h2, sub_self, sub_self, zero_mul,
    zero_mul, add_zero, zero_add]

/-- **Equation** (`ReebCosy.tex`, lines 1007–1015): for constant `(a₁, b₁, c₁)`,
`d(\flat(i_{dV} T₁)) = 0` iff
`(a₁ - c₁) \partial_y \partial_x V + b₁ (\partial_y \partial_y V - \partial_x \partial_x V) = 0`. -/
theorem isClosed_flat_contractFirst_planeSymmTensor1_const_iff
    (V : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ : ℝ) :
    (flatTensorOne euclideanMetric2
        (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
          (planeSymmTensor1 (constFun a₁) (constFun b₁) (constFun c₁)))).IsClosed ↔
      (a₁ - c₁) • partialY (partialX V) +
        b₁ • (partialY (partialY V) - partialX (partialX V)) = 0 := by
  rw [isClosed_flat_contractFirst_planeSymmTensor1_of_compat_iff (by simp) (by simp),
    partialX_partialY_comm V]
  have hneg : (constFun c₁ - constFun a₁) * partialY (partialX V) +
      constFun b₁ * (partialX (partialX V) - partialY (partialY V)) =
      -((a₁ - c₁) • partialY (partialX V) +
        b₁ • (partialY (partialY V) - partialX (partialX V))) := by
    ext q; simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_neg, ContMDiffMap.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.neg_apply, Pi.smul_apply, constFun_apply, smul_eq_mul]; ring
  rw [hneg, neg_eq_zero]

/-- Momentum coordinates `(p_x, p_y)` of `Ψ_{T₁}` for `T₁ = planeSymmTensor1 A₁ B₁ C₁`. -/
theorem plane_deg1_tensor_bundleMap_px_py (A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯)
    (α : CotangentBundle I₂ E²) :
    px (bundleMapOfTensor euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) α) =
        A₁ α.proj * px α + B₁ α.proj * py α ∧
      py (bundleMapOfTensor euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) α) =
        B₁ α.proj * px α + C₁ α.proj * py α := by
  have hc0 : (fun m : Fin 2 ↦ ![A₁, B₁, C₁] ⟨m.val, by omega⟩) = ![A₁, B₁] :=
    funext fun m ↦ by fin_cases m <;> rfl
  have hc1 : (fun m : Fin 2 ↦ ![A₁, B₁, C₁] ⟨m.val + 1, by omega⟩) = ![B₁, C₁] :=
    funext fun m ↦ by fin_cases m <;> rfl
  refine ⟨?_, ?_⟩
  · rw [px_bundleMapOfTensor_apply, bundleMapOfTensor_fiberMap_apply, planeSymmTensor1_def,
      euclideanMetric2_vecX, planeSymmTensor_snoc_dx, hc0, planeSymmTensor_repeat1]
    norm_num [Nat.factorial]
  · rw [py_bundleMapOfTensor_apply, bundleMapOfTensor_fiberMap_apply, planeSymmTensor1_def,
      euclideanMetric2_vecY, planeSymmTensor_snoc_dy, hc1, planeSymmTensor_repeat1]
    norm_num [Nat.factorial]

/-- Coordinate formula for `Ψ_{T₀} + Ψ_{T₁}` on `T* E^2` (`ReebCosy.tex`, line 1030):
`Ψ_T(x, y, p_x, p_y) = (x, y, A₀ + a₁ p_x + b₁ p_y, B₀ + b₁ p_x + c₁ p_y)`. -/
theorem plane_deg1_bundleMap_apply (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ : ℝ)
    (α : CotangentBundle I₂ E²) :
    let Ψ := bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
      bundleMapOfTensor euclideanMetric2
        (planeSymmTensor1 (constFun a₁) (constFun b₁) (constFun c₁))
    (Ψ α).proj = α.proj ∧
      px (Ψ α) = A₀ α.proj + a₁ * px α + b₁ * py α ∧
      py (Ψ α) = B₀ α.proj + b₁ * px α + c₁ * py α := by
  intro Ψ
  have h0 := plane_deg0_bundleMap_px_py A₀ B₀ α
  have h1 := plane_deg1_tensor_bundleMap_px_py (constFun a₁) (constFun b₁) (constFun c₁) α
  simp only [px_bundleMapOfTensor_apply, py_bundleMapOfTensor_apply, constFun_apply] at h0 h1
  refine ⟨BundleMapOverId.proj_apply Ψ α, ?_, ?_⟩
  · rw [px_bundleMapOverId_apply]; dsimp [Ψ]; rw [BundleMapOverId.add_fiberMap, add_apply, h0.1,
      h1.1]; ring
  · rw [py_bundleMapOverId_apply]; dsimp [Ψ]; rw [BundleMapOverId.add_fiberMap, add_apply, h0.2,
      h1.2]; ring

/-- Degree-1 polynomial fouling-map characterization on `E^2` (`ReebCosy.tex`, lines 968–1017). -/
theorem isFoulingMap_plane_deg1_iff (V A₀ B₀ A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian euclideanMetric2 V)
        (bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
          bundleMapOfTensor euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁)) ↔
      partialX B₀ - partialY A₀ = 0 ∧
        ∃ a₁ b₁ c₁ : ℝ, A₁ = constFun a₁ ∧ B₁ = constFun b₁ ∧ C₁ = constFun c₁ ∧
          (a₁ - c₁) • partialY (partialX V) +
            b₁ • (partialY (partialY V) - partialX (partialX V)) = 0 := by
  let T : (k : ℕ) → 𝒯E² (k + 1)
    | 0 => ofVectorField (A₀ • vecX + B₀ • vecY)
    | 1 => planeSymmTensor1 A₁ B₁ C₁
    | _ + 2 => 0
  have hT : ∀ k ≤ 1, (T k).IsSymmetric := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact isSymmetric_of_le_one le_rfl _
    · exact isSymmetric_planeSymmTensor1 _ _ _
  have hsum : ∑ k ∈ Finset.range (1 + 1), bundleMapOfTensor euclideanMetric2 (T k) =
      bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
        bundleMapOfTensor euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [← hsum, isFoulingMap_poly_iff euclideanMetric2 le_rfl T hT V]
  constructor
  · rintro ⟨_, ⟨hR1, h0⟩, hcl⟩
    change foulingObstruction euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) = 0 at h0
    rw [foulingObstruction_plane_ofVectorField_eq_zero_iff] at h0
    obtain ⟨a₁, b₁, c₁, rfl, rfl, rfl⟩ :=
      (foulingObstruction_planeSymmTensor1_eq_zero_iff A₁ B₁ C₁).mp hR1
    exact ⟨h0, a₁, b₁, c₁, rfl, rfl, rfl,
      (isClosed_flat_contractFirst_planeSymmTensor1_const_iff V a₁ b₁ c₁).mp hcl⟩
  · rintro ⟨h0, a₁, b₁, c₁, rfl, rfl, rfl, hcond⟩
    refine ⟨fun k hk ↦ absurd hk (by omega), ⟨?_, ?_⟩, ?_⟩
    · exact (foulingObstruction_planeSymmTensor1_eq_zero_iff _ _ _).mpr
        ⟨a₁, b₁, c₁, rfl, rfl, rfl⟩
    · exact (foulingObstruction_plane_ofVectorField_eq_zero_iff A₀ B₀).mpr h0
    · exact (isClosed_flat_contractFirst_planeSymmTensor1_const_iff V a₁ b₁ c₁).mpr hcond

/-! ### Section 5.2: Degree 2 (`T₀ + T₁ + T₂`) -/

/-- **Equation** (`ReebCosy.tex`, lines 1063–1073): the 8 displayed basis components
(and the two complementary components needed to solve `R_{T₂} = 0`) on `(dx, dy)^4`. -/
theorem evalForms_foulingObstruction_planeSymmTensor2 (A₂ B₂ C₂ D₂ : C^∞⟮I₂, E²; ℝ⟯) :
    evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂))
        ![dxForm, dxForm, dxForm, dxForm] = (2 : ℝ) • partialX A₂ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂))
        ![dxForm, dxForm, dxForm, dyForm] = partialX B₂ + partialY A₂ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂))
        ![dxForm, dxForm, dyForm, dxForm] = partialX B₂ + partialY A₂ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂))
        ![dxForm, dxForm, dyForm, dyForm] = (2 : ℝ) • partialY B₂ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂))
        ![dyForm, dyForm, dxForm, dxForm] = (2 : ℝ) • partialX C₂ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂))
        ![dyForm, dyForm, dyForm, dxForm] = partialY C₂ + partialX D₂ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂))
        ![dyForm, dyForm, dxForm, dyForm] = partialY C₂ + partialX D₂ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂))
        ![dyForm, dyForm, dyForm, dyForm] = (2 : ℝ) • partialY D₂ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂))
        ![dyForm, dxForm, dxForm, dxForm] = (3 : ℝ) • partialX B₂ - partialY A₂ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂))
        ![dxForm, dyForm, dyForm, dyForm] = (3 : ℝ) • partialY C₂ - partialX D₂ := by
  rw [planeSymmTensor2_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine eval_RT_at _ _ ![false, false, false, false] 0
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul])
  · refine eval_RT_at _ _ ![false, false, false, true] 1
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp; ring)
  · refine eval_RT_at _ _ ![false, false, true, false] 1
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp; ring)
  · refine eval_RT_at _ _ ![false, false, true, true] 2
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul])
  · refine eval_RT_at _ _ ![true, true, false, false] 1
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul])
  · refine eval_RT_at _ _ ![true, true, true, false] 2
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp; ring)
  · refine eval_RT_at _ _ ![true, true, false, true] 2
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp; ring)
  · refine eval_RT_at _ _ ![true, true, true, true] 3
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul]; ring)
  · refine eval_RT_at _ _ ![true, false, false, false] 0
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul]; ring)
  · refine eval_RT_at _ _ ![false, true, true, true] 3
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul]; ring)

/-- Vanishing of `R_{T₂}` is equivalent to constancy of `(A₂, B₂, C₂, D₂)` (`ReebCosy.tex`,
line 1074). -/
theorem foulingObstruction_planeSymmTensor2_eq_zero_iff (A₂ B₂ C₂ D₂ : C^∞⟮I₂, E²; ℝ⟯) :
    foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂) = 0 ↔
      ∃ a₂ b₂ c₂ d₂ : ℝ,
        A₂ = constFun a₂ ∧ B₂ = constFun b₂ ∧ C₂ = constFun c₂ ∧ D₂ = constFun d₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨a₂, b₂, c₂, d₂, hA, hB, hC, hD⟩ ↦ ?_⟩
  · have htab := evalForms_foulingObstruction_planeSymmTensor2 A₂ B₂ C₂ D₂
    have ev0 : ∀ α : Fin 4 → Ω¹E²,
        evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂)) α = 0 :=
      fun α ↦ by rw [h, evalForms_zero]
    have hAx : partialX A₂ = 0 := partial_eq_zero_of_smul_eq_zero
      (by simpa [htab.1] using ev0 ![dxForm, dxForm, dxForm, dxForm]) two_ne_zero
    have hBy : partialY B₂ = 0 := partial_eq_zero_of_smul_eq_zero
      (by simpa [htab.2.2.2.1] using ev0 ![dxForm, dxForm, dyForm, dyForm]) two_ne_zero
    have hCx : partialX C₂ = 0 := partial_eq_zero_of_smul_eq_zero
      (by simpa [htab.2.2.2.2.1] using ev0 ![dyForm, dyForm, dxForm, dxForm]) two_ne_zero
    have hDy : partialY D₂ = 0 := partial_eq_zero_of_smul_eq_zero
      (by simpa [htab.2.2.2.2.2.2.2.1] using ev0 ![dyForm, dyForm, dyForm, dyForm]) two_ne_zero
    have h1 : (1 : ℝ) • partialX B₂ + (1 : ℝ) • partialY A₂ = 0 := by
      simpa [htab.2.1] using ev0 ![dxForm, dxForm, dxForm, dyForm]
    have h2 : (3 : ℝ) • partialX B₂ + (-1 : ℝ) • partialY A₂ = 0 := by
      simpa [htab.2.2.2.2.2.2.2.2.1, sub_eq_add_neg] using ev0 ![dyForm, dxForm, dxForm, dxForm]
    obtain ⟨hBx, hAy⟩ := eq_zero_of_lin2 h1 h2 (by norm_num) (by norm_num)
    have h3 : (1 : ℝ) • partialY C₂ + (1 : ℝ) • partialX D₂ = 0 := by
      simpa [htab.2.2.2.2.2.1] using ev0 ![dyForm, dyForm, dyForm, dxForm]
    have h4 : (3 : ℝ) • partialY C₂ + (-1 : ℝ) • partialX D₂ = 0 := by
      simpa [htab.2.2.2.2.2.2.2.2.2, sub_eq_add_neg] using ev0 ![dxForm, dyForm, dyForm, dyForm]
    obtain ⟨hCy, hDx⟩ := eq_zero_of_lin2 h3 h4 (by norm_num) (by norm_num)
    obtain ⟨a₂, rfl⟩ := isConst_of_partial_eq_zero hAx hAy
    obtain ⟨b₂, rfl⟩ := isConst_of_partial_eq_zero hBx hBy
    obtain ⟨c₂, rfl⟩ := isConst_of_partial_eq_zero hCx hCy
    obtain ⟨d₂, rfl⟩ := isConst_of_partial_eq_zero hDx hDy
    exact ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl⟩
  · subst hA; subst hB; subst hC; subst hD; rw [planeSymmTensor2_def]
    simpa only [show ![constFun a₂, constFun b₂, constFun c₂, constFun d₂] =
        fun m : Fin 4 ↦ constFun (![a₂, b₂, c₂, d₂] m) from funext fun m ↦ by fin_cases m <;> rfl]
      using foulingObstruction_planeSymmTensor_const ![a₂, b₂, c₂, d₂]

/-- **Equation** (`ReebCosy.tex`, lines 1078–1086): for constant
`T₂ = planeSymmTensor2 (constFun a₂) (constFun b₂) (constFun c₂) (constFun d₂)`, `i_{dV} T₂ = 0`
iff `(a₂ • ∂_x V + b₂ • ∂_y V = 0) ∧ (b₂ • ∂_x V + c₂ • ∂_y V = 0) ∧
(c₂ • ∂_x V + d₂ • ∂_y V = 0)`. -/
theorem contractFirst_planeSymmTensor2_const_eq_zero_iff
    (V : C^∞⟮I₂, E²; ℝ⟯) (a₂ b₂ c₂ d₂ : ℝ) :
    contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
        (planeSymmTensor2 (constFun a₂) (constFun b₂) (constFun c₂) (constFun d₂)) = 0 ↔
      (a₂ • partialX V + b₂ • partialY V = 0) ∧
        (b₂ • partialX V + c₂ • partialY V = 0) ∧
        (c₂ • partialX V + d₂ • partialY V = 0) := by
  let T₂ := planeSymmTensor2 (constFun a₂) (constFun b₂) (constFun c₂) (constFun d₂)
  have heval (b : Fin 2 → Bool) :
      evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V)) T₂)
          (fun j ↦ planeBasisForm (b j)) =
        match b 0, b 1 with
        | false, false => a₂ • partialX V + b₂ • partialY V
        | false, true => b₂ • partialX V + c₂ • partialY V
        | true, false => b₂ • partialX V + c₂ • partialY V
        | true, true => c₂ • partialX V + d₂ • partialY V := by
    rw [show T₂ = planeSymmTensor ![constFun a₂, constFun b₂, constFun c₂, constFun d₂]
      from planeSymmTensor2_def _ _ _ _, evalForms_contractFirst_planeSymmTensor]
    have hfin (n : ℕ) (hn : n ≤ 2)
        (hc : (Finset.univ.filter (fun j : Fin 2 ↦ b j = true)).card = n) :
        (∀ hp, (⟨(Finset.univ.filter (fun j : Fin 2 ↦ b j = true)).card, hp⟩ : Fin 4) =
          ⟨n, by omega⟩) ∧
        (∀ hp, (⟨(Finset.univ.filter (fun j : Fin 2 ↦ b j = true)).card + 1, hp⟩ : Fin 4) =
          ⟨n + 1, by omega⟩) :=
      ⟨fun _ ↦ Fin.ext hc, fun _ ↦ Fin.ext (congrArg (· + 1) hc)⟩
    cases hb0 : b 0 <;> cases hb1 : b 1
    · have hf := hfin 0 (by omega)
        (by simp only [Finset.card_filter, Fin.sum_univ_two, hb0, hb1]; decide)
      rw [hf.1, hf.2]; ext q; simp [smul_eq_mul]; ring
    · have hf := hfin 1 (by omega)
        (by simp only [Finset.card_filter, Fin.sum_univ_two, hb0, hb1]; decide)
      rw [hf.1, hf.2]; ext q; simp [Fin.reduceFinMk, smul_eq_mul]; ring
    · have hf := hfin 1 (by omega)
        (by simp only [Finset.card_filter, Fin.sum_univ_two, hb0, hb1]; decide)
      rw [hf.1, hf.2]; ext q; simp [Fin.reduceFinMk, smul_eq_mul]; ring
    · have hf := hfin 2 (by omega)
        (by simp only [Finset.card_filter, Fin.sum_univ_two, hb0, hb1]; decide)
      rw [hf.1, hf.2]; ext q; simp [Fin.reduceFinMk, smul_eq_mul]; ring
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ plane_evalForms_eq_zero_of_basis fun b ↦ ?_⟩
  · have h0 := congrArg (fun S ↦ evalForms S (fun j : Fin 2 ↦ planeBasisForm (![false, false] j))) h
    rw [heval ![false, false], evalForms_zero] at h0; exact h0
  · have h0 := congrArg (fun S ↦ evalForms S (fun j : Fin 2 ↦ planeBasisForm (![false, true] j))) h
    rw [heval ![false, true], evalForms_zero] at h0; exact h0
  · have h0 := congrArg (fun S ↦ evalForms S (fun j : Fin 2 ↦ planeBasisForm (![true, true] j))) h
    rw [heval ![true, true], evalForms_zero] at h0; exact h0
  · rw [heval b]; cases b 0 <;> cases b 1 <;> simp [h1, h2, h3]

/-- Momentum coordinates `(p_x, p_y)` of `Ψ_{T₂}` for `T₂ = planeSymmTensor2 A₂ B₂ C₂ D₂`. -/
theorem plane_deg2_tensor_bundleMap_px_py (A₂ B₂ C₂ D₂ : C^∞⟮I₂, E²; ℝ⟯)
    (α : CotangentBundle I₂ E²) :
    px (bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂) α) =
        (2⁻¹ : ℝ) * (A₂ α.proj * px α ^ 2 + 2 * B₂ α.proj * px α * py α +
          C₂ α.proj * py α ^ 2) ∧
      py (bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂) α) =
        (2⁻¹ : ℝ) * (B₂ α.proj * px α ^ 2 + 2 * C₂ α.proj * px α * py α +
          D₂ α.proj * py α ^ 2) := by
  have hc0 : (fun m : Fin 3 ↦ ![A₂, B₂, C₂, D₂] ⟨m.val, by omega⟩) = ![A₂, B₂, C₂] :=
    funext fun m ↦ by fin_cases m <;> rfl
  have hc1 : (fun m : Fin 3 ↦ ![A₂, B₂, C₂, D₂] ⟨m.val + 1, by omega⟩) = ![B₂, C₂, D₂] :=
    funext fun m ↦ by fin_cases m <;> rfl
  refine ⟨?_, ?_⟩
  · rw [px_bundleMapOfTensor_apply, bundleMapOfTensor_fiberMap_apply, planeSymmTensor2_def,
      euclideanMetric2_vecX, planeSymmTensor_snoc_dx, hc0, planeSymmTensor_repeat2]
    norm_num [Nat.factorial]
  · rw [py_bundleMapOfTensor_apply, bundleMapOfTensor_fiberMap_apply, planeSymmTensor2_def,
      euclideanMetric2_vecY, planeSymmTensor_snoc_dy, hc1, planeSymmTensor_repeat2]
    norm_num [Nat.factorial]

/-- Coordinate formula for `Ψ_{T₀} + Ψ_{T₁} + Ψ_{T₂}` on `T* E^2`. -/
theorem plane_deg2_bundleMap_apply (A₀ B₀ A₁ B₁ C₁ A₂ B₂ C₂ D₂ : C^∞⟮I₂, E²; ℝ⟯)
    (α : CotangentBundle I₂ E²) :
    let Ψ := bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
      bundleMapOfTensor euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) +
      bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂)
    (Ψ α).proj = α.proj ∧
      px (Ψ α) = A₀ α.proj + (A₁ α.proj * px α + B₁ α.proj * py α) +
        (2⁻¹ : ℝ) * (A₂ α.proj * px α ^ 2 + 2 * B₂ α.proj * px α * py α +
          C₂ α.proj * py α ^ 2) ∧
      py (Ψ α) = B₀ α.proj + (B₁ α.proj * px α + C₁ α.proj * py α) +
        (2⁻¹ : ℝ) * (B₂ α.proj * px α ^ 2 + 2 * C₂ α.proj * px α * py α +
          D₂ α.proj * py α ^ 2) := by
  intro Ψ
  have h0 := plane_deg0_bundleMap_px_py A₀ B₀ α
  have h1 := plane_deg1_tensor_bundleMap_px_py A₁ B₁ C₁ α
  have h2 := plane_deg2_tensor_bundleMap_px_py A₂ B₂ C₂ D₂ α
  simp only [px_bundleMapOfTensor_apply, py_bundleMapOfTensor_apply] at h0 h1 h2
  refine ⟨BundleMapOverId.proj_apply Ψ α, ?_, ?_⟩
  · rw [px_bundleMapOverId_apply]; dsimp [Ψ]
    rw [BundleMapOverId.add_fiberMap, BundleMapOverId.add_fiberMap, add_apply, add_apply,
      h0.1, h1.1, h2.1]
  · rw [py_bundleMapOverId_apply]; dsimp [Ψ]
    rw [BundleMapOverId.add_fiberMap, BundleMapOverId.add_fiberMap, add_apply, add_apply,
      h0.2, h1.2, h2.2]

/-- Degree-2 polynomial fouling-map characterization on `E^2` (`ReebCosy.tex`, lines 1043–1088). -/
theorem isFoulingMap_plane_deg2_iff (V A₀ B₀ A₁ B₁ C₁ A₂ B₂ C₂ D₂ : C^∞⟮I₂, E²; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian euclideanMetric2 V)
        (bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
          bundleMapOfTensor euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) +
          bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂)) ↔
      partialX B₀ - partialY A₀ = 0 ∧
        (∃ a₁ b₁ c₁ : ℝ, A₁ = constFun a₁ ∧ B₁ = constFun b₁ ∧ C₁ = constFun c₁ ∧
          (a₁ - c₁) • partialY (partialX V) +
            b₁ • (partialY (partialY V) - partialX (partialX V)) = 0) ∧
        (∃ a₂ b₂ c₂ d₂ : ℝ, A₂ = constFun a₂ ∧ B₂ = constFun b₂ ∧
          C₂ = constFun c₂ ∧ D₂ = constFun d₂ ∧
          (a₂ • partialX V + b₂ • partialY V = 0) ∧
          (b₂ • partialX V + c₂ • partialY V = 0) ∧
          (c₂ • partialX V + d₂ • partialY V = 0)) := by
  let T : (k : ℕ) → 𝒯E² (k + 1)
    | 0 => ofVectorField (A₀ • vecX + B₀ • vecY)
    | 1 => planeSymmTensor1 A₁ B₁ C₁
    | 2 => planeSymmTensor2 A₂ B₂ C₂ D₂
    | _ + 3 => 0
  have hT : ∀ k ≤ 2, (T k).IsSymmetric := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact isSymmetric_of_le_one le_rfl _
    · exact isSymmetric_planeSymmTensor1 _ _ _
    · exact isSymmetric_planeSymmTensor2 _ _ _ _
  have hsum : ∑ k ∈ Finset.range (2 + 1), bundleMapOfTensor euclideanMetric2 (T k) =
      bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
        bundleMapOfTensor euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) +
        bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [← hsum, isFoulingMap_poly_iff euclideanMetric2 (by omega : 1 ≤ 2) T hT V]
  constructor
  · rintro ⟨hrec, ⟨hR2, hR1⟩, hcl⟩
    have h02 := (foulingObstruction_zero_eq_contractFirst_iff euclideanMetric2 (T 0)
      (hT 2 le_rfl) V).mp (hrec 0 le_rfl)
    have h0 := (foulingObstruction_plane_ofVectorField_eq_zero_iff A₀ B₀).mp h02.1
    obtain ⟨a₁, b₁, c₁, rfl, rfl, rfl⟩ :=
      (foulingObstruction_planeSymmTensor1_eq_zero_iff A₁ B₁ C₁).mp hR1
    obtain ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl⟩ :=
      (foulingObstruction_planeSymmTensor2_eq_zero_iff A₂ B₂ C₂ D₂).mp hR2
    have hsys := (contractFirst_planeSymmTensor2_const_eq_zero_iff V a₂ b₂ c₂ d₂).mp h02.2
    exact ⟨h0, ⟨a₁, b₁, c₁, rfl, rfl, rfl,
        (isClosed_flat_contractFirst_planeSymmTensor1_const_iff V a₁ b₁ c₁).mp hcl⟩,
      ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl, hsys⟩⟩
  · rintro ⟨h0, ⟨a₁, b₁, c₁, rfl, rfl, rfl, hcond1⟩,
      ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl, hsys⟩⟩
    refine ⟨fun k hk ↦ ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [show k = 0 by omega]
      exact (foulingObstruction_zero_eq_contractFirst_iff euclideanMetric2 (T 0)
        (hT 2 le_rfl) V).mpr
        ⟨(foulingObstruction_plane_ofVectorField_eq_zero_iff A₀ B₀).mpr h0,
          (contractFirst_planeSymmTensor2_const_eq_zero_iff V a₂ b₂ c₂ d₂).mpr hsys⟩
    · exact (foulingObstruction_planeSymmTensor2_eq_zero_iff _ _ _ _).mpr
        ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl⟩
    · exact (foulingObstruction_planeSymmTensor1_eq_zero_iff _ _ _).mpr
        ⟨a₁, b₁, c₁, rfl, rfl, rfl⟩
    · exact (isClosed_flat_contractFirst_planeSymmTensor1_const_iff V a₁ b₁ c₁).mpr hcond1

/-! ### Section 5.3: Degree 3 (`T₀ + T₁ + T₂ + T₃`) -/

/-- Obstruction table `R_{T₃}` (`ReebCosy.tex`, lines 1147–1162): the 10 displayed basis components
(plus 3 complementary components used in solving `R_{T₃} = 0`) on `(dx, dy)^5`. -/
theorem evalForms_foulingObstruction_planeSymmTensor3 (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I₂, E²; ℝ⟯) :
    evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dxForm, dxForm, dxForm, dxForm, dxForm] = (3 : ℝ) • partialX A₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dxForm, dxForm, dxForm, dxForm, dyForm] = (2 : ℝ) • partialX B₃ + partialY A₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dxForm, dxForm, dxForm, dyForm, dxForm] = (2 : ℝ) • partialX B₃ + partialY A₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dxForm, dxForm, dxForm, dyForm, dyForm] = partialX C₃ + (2 : ℝ) • partialY B₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dxForm, dxForm, dyForm, dyForm, dxForm] = (2 : ℝ) • partialY B₃ + partialX C₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dxForm, dxForm, dyForm, dyForm, dyForm] = (3 : ℝ) • partialY C₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dxForm, dyForm, dxForm, dyForm, dxForm] = partialX C₃ + (2 : ℝ) • partialY B₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dxForm, dyForm, dyForm, dyForm, dyForm] = (4 : ℝ) • partialY D₃ - partialX F₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dyForm, dyForm, dyForm, dyForm, dxForm] = (2 : ℝ) • partialY D₃ + partialX F₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dyForm, dyForm, dyForm, dyForm, dyForm] = (3 : ℝ) • partialY F₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dyForm, dxForm, dxForm, dxForm, dxForm] = (4 : ℝ) • partialX B₃ - partialY A₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dyForm, dyForm, dxForm, dxForm, dxForm] = (3 : ℝ) • partialX C₃ ∧
      evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃))
        ![dyForm, dxForm, dxForm, dyForm, dyForm] = (2 : ℝ) • partialX D₃ + partialY C₃ := by
  rw [planeSymmTensor3_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eval_RT_at _ _ ![false, false, false, false, false] 0
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul])
  · exact eval_RT_at _ _ ![false, false, false, false, true] 1
      (funext fun j ↦ by fin_cases j <;> simp) (by decide)
      (by ext q; simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, smul_eq_mul]; ring)
  · exact eval_RT_at _ _ ![false, false, false, true, false] 1
      (funext fun j ↦ by fin_cases j <;> simp) (by decide)
      (by ext q; simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, smul_eq_mul]; ring)
  · exact eval_RT_at _ _ ![false, false, false, true, true] 2
      (funext fun j ↦ by fin_cases j <;> simp) (by decide)
      (by ext q; simp [smul_eq_mul]; ring)
  · exact eval_RT_at _ _ ![false, false, true, true, false] 2
      (funext fun j ↦ by fin_cases j <;> simp) (by decide)
      (by ext q; simp [smul_eq_mul]; ring)
  · exact eval_RT_at _ _ ![false, false, true, true, true] 3
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul])
  · exact eval_RT_at _ _ ![false, true, false, true, false] 2
      (funext fun j ↦ by fin_cases j <;> simp) (by decide)
      (by ext q; simp [smul_eq_mul]; ring)
  · exact eval_RT_at _ _ ![false, true, true, true, true] 4
      (funext fun j ↦ by fin_cases j <;> simp) (by decide)
      (by ext q; simp [smul_eq_mul]; ring)
  · exact eval_RT_at _ _ ![true, true, true, true, false] 3
      (funext fun j ↦ by fin_cases j <;> simp) (by decide)
      (by ext q; simp [smul_eq_mul]; ring)
  · exact eval_RT_at _ _ ![true, true, true, true, true] 4
      (funext fun j ↦ by fin_cases j <;> simp) (by decide)
      (by ext q; simp [smul_eq_mul]; ring)
  · exact eval_RT_at _ _ ![true, false, false, false, false] 0
      (funext fun j ↦ by fin_cases j <;> simp) (by decide)
      (by ext q; simp [smul_eq_mul]; ring)
  · exact eval_RT_at _ _ ![true, true, false, false, false] 1
      (funext fun j ↦ by fin_cases j <;> simp) (by decide) (by ext q; simp [smul_eq_mul])
  · exact eval_RT_at _ _ ![true, false, false, true, true] 2
      (funext fun j ↦ by fin_cases j <;> simp) (by decide)
      (by ext q; simp [smul_eq_mul]; ring)

/-- Vanishing of `R_{T₃}` is equivalent to constancy of `(A₃, B₃, C₃, D₃, F₃)` (`ReebCosy.tex`,
line 1163). -/
theorem foulingObstruction_planeSymmTensor3_eq_zero_iff (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I₂, E²; ℝ⟯) :
    foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃) = 0 ↔
      ∃ a₃ b₃ c₃ d₃ f₃ : ℝ,
        A₃ = constFun a₃ ∧ B₃ = constFun b₃ ∧ C₃ = constFun c₃ ∧
          D₃ = constFun d₃ ∧ F₃ = constFun f₃ := by
  refine ⟨fun h ↦ ?_, fun ⟨a₃, b₃, c₃, d₃, f₃, hA, hB, hC, hD, hF⟩ ↦ ?_⟩
  · have htab := evalForms_foulingObstruction_planeSymmTensor3 A₃ B₃ C₃ D₃ F₃
    have ev0 : ∀ α : Fin 5 → Ω¹E²,
        evalForms (foulingObstruction euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃)) α = 0 :=
      fun α ↦ by rw [h, evalForms_zero]
    have hAx0 : (3 : ℝ) • partialX A₃ = 0 := by
      simpa [htab.1] using ev0 ![dxForm, dxForm, dxForm, dxForm, dxForm]
    have hAx : partialX A₃ = 0 := partial_eq_zero_of_smul_eq_zero hAx0 (by norm_num)
    have h1 : (2 : ℝ) • partialX B₃ + (1 : ℝ) • partialY A₃ = 0 := by
      simpa [htab.2.1] using ev0 ![dxForm, dxForm, dxForm, dxForm, dyForm]
    have h2 : (4 : ℝ) • partialX B₃ + (-1 : ℝ) • partialY A₃ = 0 := by
      simpa [htab.2.2.2.2.2.2.2.2.2.2.1, sub_eq_add_neg] using
        ev0 ![dyForm, dxForm, dxForm, dxForm, dxForm]
    obtain ⟨hBx, hAy⟩ := eq_zero_of_lin2 h1 h2 (by norm_num) (by norm_num)
    have hCx0 : (3 : ℝ) • partialX C₃ = 0 := by
      simpa [htab.2.2.2.2.2.2.2.2.2.2.2.1] using ev0 ![dyForm, dyForm, dxForm, dxForm, dxForm]
    have hCx : partialX C₃ = 0 := partial_eq_zero_of_smul_eq_zero hCx0 (by norm_num)
    have hBy0 : (2 : ℝ) • partialY B₃ = 0 := by
      have h3 : partialX C₃ + (2 : ℝ) • partialY B₃ = 0 := by
        simpa [htab.2.2.2.1] using ev0 ![dxForm, dxForm, dxForm, dyForm, dyForm]
      simpa [hCx] using h3
    have hBy : partialY B₃ = 0 := partial_eq_zero_of_smul_eq_zero hBy0 two_ne_zero
    have hCy0 : (3 : ℝ) • partialY C₃ = 0 := by
      simpa [htab.2.2.2.2.2.1] using ev0 ![dxForm, dxForm, dyForm, dyForm, dyForm]
    have hCy : partialY C₃ = 0 := partial_eq_zero_of_smul_eq_zero hCy0 (by norm_num)
    have hDx0 : (2 : ℝ) • partialX D₃ = 0 := by
      have h4 : (2 : ℝ) • partialX D₃ + partialY C₃ = 0 := by
        simpa [htab.2.2.2.2.2.2.2.2.2.2.2.2] using ev0 ![dyForm, dxForm, dxForm, dyForm, dyForm]
      simpa [hCy] using h4
    have hDx : partialX D₃ = 0 := partial_eq_zero_of_smul_eq_zero hDx0 two_ne_zero
    have h5 : (4 : ℝ) • partialY D₃ + (-1 : ℝ) • partialX F₃ = 0 := by
      simpa [htab.2.2.2.2.2.2.2.1, sub_eq_add_neg] using
        ev0 ![dxForm, dyForm, dyForm, dyForm, dyForm]
    have h6 : (2 : ℝ) • partialY D₃ + (1 : ℝ) • partialX F₃ = 0 := by
      simpa [htab.2.2.2.2.2.2.2.2.1] using ev0 ![dyForm, dyForm, dyForm, dyForm, dxForm]
    obtain ⟨hDy, hFx⟩ := eq_zero_of_lin2 h5 h6 (by norm_num) one_ne_zero
    have hFy0 : (3 : ℝ) • partialY F₃ = 0 := by
      simpa [htab.2.2.2.2.2.2.2.2.2.1] using ev0 ![dyForm, dyForm, dyForm, dyForm, dyForm]
    have hFy : partialY F₃ = 0 := partial_eq_zero_of_smul_eq_zero hFy0 (by norm_num)
    obtain ⟨a₃, rfl⟩ := isConst_of_partial_eq_zero hAx hAy
    obtain ⟨b₃, rfl⟩ := isConst_of_partial_eq_zero hBx hBy
    obtain ⟨c₃, rfl⟩ := isConst_of_partial_eq_zero hCx hCy
    obtain ⟨d₃, rfl⟩ := isConst_of_partial_eq_zero hDx hDy
    obtain ⟨f₃, rfl⟩ := isConst_of_partial_eq_zero hFx hFy
    exact ⟨a₃, b₃, c₃, d₃, f₃, rfl, rfl, rfl, rfl, rfl⟩
  · subst hA; subst hB; subst hC; subst hD; subst hF; rw [planeSymmTensor3_def]
    simpa only [show ![constFun a₃, constFun b₃, constFun c₃, constFun d₃, constFun f₃] =
        fun m : Fin 5 ↦ constFun (![a₃, b₃, c₃, d₃, f₃] m) from
      funext fun m ↦ by fin_cases m <;> rfl]
      using foulingObstruction_planeSymmTensor_const ![a₃, b₃, c₃, d₃, f₃]

private theorem eval_contractFirst_T3_const_bool (V : C^∞⟮I₂, E²; ℝ⟯)
    (a₃ b₃ c₃ d₃ f₃ : ℝ) (b : Fin 3 → Bool) :
    evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
        (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃)
          (constFun f₃))) (fun j ↦ planeBasisForm (b j)) =
      match b 0, b 1, b 2 with
      | false, false, false => a₃ • partialX V + b₃ • partialY V
      | false, false, true => b₃ • partialX V + c₃ • partialY V
      | false, true, false => b₃ • partialX V + c₃ • partialY V
      | true, false, false => b₃ • partialX V + c₃ • partialY V
      | true, true, false => c₃ • partialX V + d₃ • partialY V
      | false, true, true => c₃ • partialX V + d₃ • partialY V
      | true, false, true => c₃ • partialX V + d₃ • partialY V
      | true, true, true => d₃ • partialX V + f₃ • partialY V := by
  rw [planeSymmTensor3_def, evalForms_contractFirst_planeSymmTensor]
  have hcnt : (Finset.univ.filter (fun j : Fin 3 ↦ b j = true)).card =
      (if b 0 then 1 else 0) + ((if b 1 then 1 else 0) + (if b 2 then 1 else 0)) := by
    simp only [Finset.card_filter, Fin.sum_univ_three, add_assoc]
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;>
    (simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add,
        Nat.reduceAdd] at hcnt
     simp only [hcnt, Fin.reduceFinMk]; ext q; simp [constFun_apply, smul_eq_mul]; ring)

/-- Basis evaluations of `i_{dV} T₃` for constant `T₃` (`ReebCosy.tex`, lines 1166–1175). -/
theorem evalForms_contractFirst_planeSymmTensor3_const (V : C^∞⟮I₂, E²; ℝ⟯)
    (a₃ b₃ c₃ d₃ f₃ : ℝ) :
    evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
        (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃)
          (constFun f₃))) ![dxForm, dxForm, dxForm] = a₃ • partialX V + b₃ • partialY V ∧
      evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
        (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃)
          (constFun f₃))) ![dxForm, dxForm, dyForm] = b₃ • partialX V + c₃ • partialY V ∧
      evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
        (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃)
          (constFun f₃))) ![dxForm, dyForm, dxForm] = b₃ • partialX V + c₃ • partialY V ∧
      evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
        (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃)
          (constFun f₃))) ![dyForm, dyForm, dxForm] = c₃ • partialX V + d₃ • partialY V ∧
      evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
        (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃)
          (constFun f₃))) ![dxForm, dyForm, dyForm] = c₃ • partialX V + d₃ • partialY V ∧
      evalForms (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
        (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃)
          (constFun f₃))) ![dyForm, dyForm, dyForm] = d₃ • partialX V + f₃ • partialY V := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ![dxForm, dxForm, dxForm] = fun j ↦ planeBasisForm (![false, false, false] j)
      from funext fun j ↦ by fin_cases j <;> simp, eval_contractFirst_T3_const_bool]; rfl
  · rw [show ![dxForm, dxForm, dyForm] = fun j ↦ planeBasisForm (![false, false, true] j)
      from funext fun j ↦ by fin_cases j <;> simp, eval_contractFirst_T3_const_bool]; rfl
  · rw [show ![dxForm, dyForm, dxForm] = fun j ↦ planeBasisForm (![false, true, false] j)
      from funext fun j ↦ by fin_cases j <;> simp, eval_contractFirst_T3_const_bool]; rfl
  · rw [show ![dyForm, dyForm, dxForm] = fun j ↦ planeBasisForm (![true, true, false] j)
      from funext fun j ↦ by fin_cases j <;> simp, eval_contractFirst_T3_const_bool]; rfl
  · rw [show ![dxForm, dyForm, dyForm] = fun j ↦ planeBasisForm (![false, true, true] j)
      from funext fun j ↦ by fin_cases j <;> simp, eval_contractFirst_T3_const_bool]; rfl
  · rw [show ![dyForm, dyForm, dyForm] = fun j ↦ planeBasisForm (![true, true, true] j)
      from funext fun j ↦ by fin_cases j <;> simp, eval_contractFirst_T3_const_bool]; rfl

/-- **Equation** (`ReebCosy.tex`, lines 1177–1188): for `T₁ = planeSymmTensor1 A₁
B₁ C₁` and constant `T₃` with coefficients `(a₃, b₃, c₃, d₃, f₃)`, `R_{T₁} = i_{dV} T₃` holds iff
the six first-order PDEs relating `(A₁, B₁, C₁)` and `(a₃, b₃, c₃, d₃, f₃)` hold. -/
theorem foulingObstruction_planeSymmTensor1_eq_contractFirst_planeSymmTensor3_iff
    (V A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯) (a₃ b₃ c₃ d₃ f₃ : ℝ) :
    foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) =
        contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
          (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃)
            (constFun f₃)) ↔
      partialX A₁ = a₃ • partialX V + b₃ • partialY V ∧
        (2 : ℝ) • partialX B₁ - partialY A₁ = b₃ • partialX V + c₃ • partialY V ∧
        partialY A₁ = b₃ • partialX V + c₃ • partialY V ∧
        (2 : ℝ) • partialY B₁ - partialX C₁ = c₃ • partialX V + d₃ • partialY V ∧
        partialX C₁ = c₃ • partialX V + d₃ • partialY V ∧
        partialY C₁ = d₃ • partialX V + f₃ • partialY V := by
  let L := foulingObstruction euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁)
  let R := contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction V))
    (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃) (constFun f₃))
  have hL := evalForms_foulingObstruction_planeSymmTensor1 A₁ B₁ C₁
  have hR := evalForms_contractFirst_planeSymmTensor3_const V a₃ b₃ c₃ d₃ f₃
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ plane_ext_evalForms fun b ↦ ?_⟩
  · have hdy0 : evalForms L ![dyForm, dxForm, dxForm] = evalForms R ![dyForm, dxForm, dxForm] :=
      congrArg (fun S ↦ evalForms S ![dyForm, dxForm, dxForm]) heq
    have hRdy0 : evalForms R ![dyForm, dxForm, dxForm] = b₃ • partialX V + c₃ • partialY V := by
      have hsym :
          evalForms R ![dyForm, dxForm, dxForm] = evalForms R ![dxForm, dxForm, dyForm] := by
        have hsw := (isSymmetric_iff_evalForms R).mp
          ((isSymmetric_planeSymmTensor3 _ _ _ _ _).contractFirst _)
          ⟨![2, 0, 1], ![1, 2, 0], fun i ↦ by fin_cases i <;> rfl,
            fun i ↦ by fin_cases i <;> rfl⟩ ![dxForm, dxForm, dyForm]
        simpa [show ![dxForm, dxForm, dyForm] ∘ ![2, 0, 1] = ![dyForm, dxForm, dxForm] from
          funext fun i ↦ by fin_cases i <;> rfl] using hsw
      exact hsym.trans hR.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hL.1, hR.1] using congrArg (fun S ↦ evalForms S ![dxForm, dxForm, dxForm]) heq
    · rw [← hL.2.2.1, hdy0, hRdy0]
    · simpa [hL.2.1, hR.2.1] using congrArg (fun S ↦ evalForms S ![dxForm, dxForm, dyForm]) heq
    · simpa [hL.2.2.2.2.2.1, hR.2.2.2.2.1] using
        congrArg (fun S ↦ evalForms S ![dxForm, dyForm, dyForm]) heq
    · simpa [hL.2.2.2.2.1, hR.2.2.2.1] using
        congrArg (fun S ↦ evalForms S ![dyForm, dyForm, dxForm]) heq
    · simpa [hL.2.2.2.2.2.2.2, hR.2.2.2.2.2] using
        congrArg (fun S ↦ evalForms S ![dyForm, dyForm, dyForm]) heq
  · have hb : (fun j : Fin 3 ↦ planeBasisForm (b j)) =
        ![planeBasisForm (b 0), planeBasisForm (b 1), planeBasisForm (b 2)] :=
      funext fun j ↦ by fin_cases j <;> rfl
    rw [eval_contractFirst_T3_const_bool]
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;>
      (rw [hb, hb0, hb1, hb2]; simp only [planeBasisForm_false, planeBasisForm_true])
    · exact (hL.1).trans h1
    · exact (hL.2.1).trans h3
    · exact (hL.2.2.2.1).trans h3
    · exact (hL.2.2.2.2.2.1).trans h4
    · exact (hL.2.2.1).trans h2
    · exact (hL.2.2.2.2.2.2.1).trans h5
    · exact (hL.2.2.2.2.1).trans h5
    · exact (hL.2.2.2.2.2.2.2).trans h6

/-- Compatibility relations `\partial_y A₁ = \partial_x B₁` and `\partial_x C₁ = \partial_y B₁`
implied by Eq. (5.18) (`ReebCosy.tex`, line 1191). -/
theorem partialY_partialX_compat_of_T1T3 {V A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯} {b₃ c₃ d₃ : ℝ}
    (h2 : (2 : ℝ) • partialX B₁ - partialY A₁ = b₃ • partialX V + c₃ • partialY V)
    (h3 : partialY A₁ = b₃ • partialX V + c₃ • partialY V)
    (h4 : (2 : ℝ) • partialY B₁ - partialX C₁ = c₃ • partialX V + d₃ • partialY V)
    (h5 : partialX C₁ = c₃ • partialX V + d₃ • partialY V) :
    partialY A₁ = partialX B₁ ∧ partialX C₁ = partialY B₁ := by
  refine ⟨?_, ?_⟩ <;> ext q
  · have hq2 := congrArg (· q) h2; have hq3 := congrArg (· q) h3
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hq2 hq3; linarith
  · have hq4 := congrArg (· q) h4; have hq5 := congrArg (· q) h5
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hq4 hq5; linarith

/-- Momentum coordinates `(p_x, p_y)` of `Ψ_{T₃}` for `T₃ = planeSymmTensor3 A₃ B₃ C₃ D₃ F₃`. -/
theorem plane_deg3_tensor_bundleMap_px_py (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I₂, E²; ℝ⟯)
    (α : CotangentBundle I₂ E²) :
    px (bundleMapOfTensor euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃) α) =
        (6⁻¹ : ℝ) * (A₃ α.proj * px α ^ 3 + 3 * B₃ α.proj * px α ^ 2 * py α +
          3 * C₃ α.proj * px α * py α ^ 2 + D₃ α.proj * py α ^ 3) ∧
      py (bundleMapOfTensor euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃) α) =
        (6⁻¹ : ℝ) * (B₃ α.proj * px α ^ 3 + 3 * C₃ α.proj * px α ^ 2 * py α +
          3 * D₃ α.proj * px α * py α ^ 2 + F₃ α.proj * py α ^ 3) := by
  have hc0 : (fun m : Fin 4 ↦ ![A₃, B₃, C₃, D₃, F₃] ⟨m.val, by omega⟩) = ![A₃, B₃, C₃, D₃] :=
    funext fun m ↦ by fin_cases m <;> rfl
  have hc1 : (fun m : Fin 4 ↦ ![A₃, B₃, C₃, D₃, F₃] ⟨m.val + 1, by omega⟩) = ![B₃, C₃, D₃, F₃] :=
    funext fun m ↦ by fin_cases m <;> rfl
  refine ⟨?_, ?_⟩
  · rw [px_bundleMapOfTensor_apply, bundleMapOfTensor_fiberMap_apply, planeSymmTensor3_def,
      euclideanMetric2_vecX, planeSymmTensor_snoc_dx, hc0, planeSymmTensor_repeat3]
    norm_num [Nat.factorial]
  · rw [py_bundleMapOfTensor_apply, bundleMapOfTensor_fiberMap_apply, planeSymmTensor3_def,
      euclideanMetric2_vecY, planeSymmTensor_snoc_dy, hc1, planeSymmTensor_repeat3]
    norm_num [Nat.factorial]

/-- Coordinate formula for `Ψ_{T₀} + Ψ_{T₁} + Ψ_{T₂} + Ψ_{T₃}` on `T* E^2`. -/
theorem plane_deg3_bundleMap_apply
    (A₀ B₀ A₁ B₁ C₁ A₂ B₂ C₂ D₂ A₃ B₃ C₃ D₃ F₃ : C^∞⟮I₂, E²; ℝ⟯)
    (α : CotangentBundle I₂ E²) :
    let Ψ := bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
      bundleMapOfTensor euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) +
      bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂) +
      bundleMapOfTensor euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃)
    (Ψ α).proj = α.proj ∧
      px (Ψ α) = A₀ α.proj + (A₁ α.proj * px α + B₁ α.proj * py α) +
        (2⁻¹ : ℝ) * (A₂ α.proj * px α ^ 2 + 2 * B₂ α.proj * px α * py α +
          C₂ α.proj * py α ^ 2) +
        (6⁻¹ : ℝ) * (A₃ α.proj * px α ^ 3 + 3 * B₃ α.proj * px α ^ 2 * py α +
          3 * C₃ α.proj * px α * py α ^ 2 + D₃ α.proj * py α ^ 3) ∧
      py (Ψ α) = B₀ α.proj + (B₁ α.proj * px α + C₁ α.proj * py α) +
        (2⁻¹ : ℝ) * (B₂ α.proj * px α ^ 2 + 2 * C₂ α.proj * px α * py α +
          D₂ α.proj * py α ^ 2) +
        (6⁻¹ : ℝ) * (B₃ α.proj * px α ^ 3 + 3 * C₃ α.proj * px α ^ 2 * py α +
          3 * D₃ α.proj * px α * py α ^ 2 + F₃ α.proj * py α ^ 3) := by
  intro Ψ
  have h0 := plane_deg0_bundleMap_px_py A₀ B₀ α
  have h1 := plane_deg1_tensor_bundleMap_px_py A₁ B₁ C₁ α
  have h2 := plane_deg2_tensor_bundleMap_px_py A₂ B₂ C₂ D₂ α
  have h3 := plane_deg3_tensor_bundleMap_px_py A₃ B₃ C₃ D₃ F₃ α
  simp only [px_bundleMapOfTensor_apply, py_bundleMapOfTensor_apply] at h0 h1 h2 h3
  refine ⟨BundleMapOverId.proj_apply Ψ α, ?_, ?_⟩
  · rw [px_bundleMapOverId_apply]; dsimp [Ψ]
    simp only [BundleMapOverId.add_fiberMap, add_apply, h0.1, h1.1, h2.1, h3.1]
  · rw [py_bundleMapOverId_apply]; dsimp [Ψ]
    simp only [BundleMapOverId.add_fiberMap, add_apply, h0.2, h1.2, h2.2, h3.2]

/-- Degree-3 polynomial fouling-map characterization on `E^2` (`ReebCosy.tex`, lines
1126–1200). -/
theorem isFoulingMap_plane_deg3_iff
    (V A₀ B₀ A₁ B₁ C₁ A₂ B₂ C₂ D₂ A₃ B₃ C₃ D₃ F₃ : C^∞⟮I₂, E²; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian euclideanMetric2 V)
        (bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
          bundleMapOfTensor euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) +
          bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂) +
          bundleMapOfTensor euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃)) ↔
      partialX B₀ - partialY A₀ = 0 ∧
        (C₁ - A₁) * partialX (partialY V) +
          B₁ * (partialX (partialX V) - partialY (partialY V)) = 0 ∧
        (∃ a₂ b₂ c₂ d₂ : ℝ, A₂ = constFun a₂ ∧ B₂ = constFun b₂ ∧
          C₂ = constFun c₂ ∧ D₂ = constFun d₂ ∧
          (a₂ • partialX V + b₂ • partialY V = 0) ∧
          (b₂ • partialX V + c₂ • partialY V = 0) ∧
          (c₂ • partialX V + d₂ • partialY V = 0)) ∧
        (∃ a₃ b₃ c₃ d₃ f₃ : ℝ, A₃ = constFun a₃ ∧ B₃ = constFun b₃ ∧
          C₃ = constFun c₃ ∧ D₃ = constFun d₃ ∧ F₃ = constFun f₃ ∧
          partialX A₁ = a₃ • partialX V + b₃ • partialY V ∧
          (2 : ℝ) • partialX B₁ - partialY A₁ = b₃ • partialX V + c₃ • partialY V ∧
          partialY A₁ = b₃ • partialX V + c₃ • partialY V ∧
          (2 : ℝ) • partialY B₁ - partialX C₁ = c₃ • partialX V + d₃ • partialY V ∧
          partialX C₁ = c₃ • partialX V + d₃ • partialY V ∧
          partialY C₁ = d₃ • partialX V + f₃ • partialY V) := by
  let T : (k : ℕ) → 𝒯E² (k + 1)
    | 0 => ofVectorField (A₀ • vecX + B₀ • vecY)
    | 1 => planeSymmTensor1 A₁ B₁ C₁
    | 2 => planeSymmTensor2 A₂ B₂ C₂ D₂
    | 3 => planeSymmTensor3 A₃ B₃ C₃ D₃ F₃
    | _ + 4 => 0
  have hT : ∀ k ≤ 3, (T k).IsSymmetric := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact isSymmetric_of_le_one le_rfl _
    · exact isSymmetric_planeSymmTensor1 _ _ _
    · exact isSymmetric_planeSymmTensor2 _ _ _ _
    · exact isSymmetric_planeSymmTensor3 _ _ _ _ _
  have hsum : ∑ k ∈ Finset.range (3 + 1), bundleMapOfTensor euclideanMetric2 (T k) =
      bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
        bundleMapOfTensor euclideanMetric2 (planeSymmTensor1 A₁ B₁ C₁) +
        bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂) +
        bundleMapOfTensor euclideanMetric2 (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [← hsum, isFoulingMap_poly_iff euclideanMetric2 (by omega : 1 ≤ 3) T hT V]
  constructor
  · rintro ⟨hrec, ⟨hR3, hR2⟩, hcl⟩
    have h02 := (foulingObstruction_zero_eq_contractFirst_iff euclideanMetric2 (T 0)
      (hT 2 (by omega)) V).mp (hrec 0 (by omega))
    have h0 := (foulingObstruction_plane_ofVectorField_eq_zero_iff A₀ B₀).mp h02.1
    obtain ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl⟩ :=
      (foulingObstruction_planeSymmTensor2_eq_zero_iff A₂ B₂ C₂ D₂).mp hR2
    obtain ⟨a₃, b₃, c₃, d₃, f₃, rfl, rfl, rfl, rfl, rfl⟩ :=
      (foulingObstruction_planeSymmTensor3_eq_zero_iff A₃ B₃ C₃ D₃ F₃).mp hR3
    have hsys2 := (contractFirst_planeSymmTensor2_const_eq_zero_iff V a₂ b₂ c₂ d₂).mp h02.2
    have hsys13 :=
      (foulingObstruction_planeSymmTensor1_eq_contractFirst_planeSymmTensor3_iff
        V A₁ B₁ C₁ a₃ b₃ c₃ d₃ f₃).mp (hrec 1 (by omega))
    have hcompat := partialY_partialX_compat_of_T1T3 hsys13.2.1 hsys13.2.2.1
      hsys13.2.2.2.1 hsys13.2.2.2.2.1
    have hdVT1 := (isClosed_flat_contractFirst_planeSymmTensor1_of_compat_iff
      hcompat.1 hcompat.2).mp hcl
    exact ⟨h0, hdVT1, ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl, hsys2⟩,
      ⟨a₃, b₃, c₃, d₃, f₃, rfl, rfl, rfl, rfl, rfl, hsys13⟩⟩
  · rintro ⟨h0, hdVT1, ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl, hsys2⟩,
      ⟨a₃, b₃, c₃, d₃, f₃, rfl, rfl, rfl, rfl, rfl, hsys13⟩⟩
    have hcompat := partialY_partialX_compat_of_T1T3 hsys13.2.1 hsys13.2.2.1
      hsys13.2.2.2.1 hsys13.2.2.2.2.1
    refine ⟨fun k hk ↦ ?_, ⟨?_, ?_⟩, ?_⟩
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact (foulingObstruction_zero_eq_contractFirst_iff euclideanMetric2 (T 0)
          (hT 2 (by omega)) V).mpr
          ⟨(foulingObstruction_plane_ofVectorField_eq_zero_iff A₀ B₀).mpr h0,
            (contractFirst_planeSymmTensor2_const_eq_zero_iff V a₂ b₂ c₂ d₂).mpr hsys2⟩
      · exact (foulingObstruction_planeSymmTensor1_eq_contractFirst_planeSymmTensor3_iff
          V A₁ B₁ C₁ a₃ b₃ c₃ d₃ f₃).mpr hsys13
    · exact (foulingObstruction_planeSymmTensor3_eq_zero_iff _ _ _ _ _).mpr
        ⟨a₃, b₃, c₃, d₃, f₃, rfl, rfl, rfl, rfl, rfl⟩
    · exact (foulingObstruction_planeSymmTensor2_eq_zero_iff _ _ _ _).mpr
        ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl⟩
    · exact (isClosed_flat_contractFirst_planeSymmTensor1_of_compat_iff hcompat.1 hcompat.2).mpr
        hdVT1

end PlaneSystems

end Papers.arxiv_2607_17407
