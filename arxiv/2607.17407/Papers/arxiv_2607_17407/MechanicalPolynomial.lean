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

public import Papers.arxiv_2607_17407.MechanicalHigherDegree

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Characterization of Homogeneous and Polynomial Fouling Maps

This module formalizes Theorem 4.9, Corollary 4.10, Remark 4.11, Theorem 4.12, Remark 4.13, and
Corollary 4.14 of `ReebCosy.tex` (`arXiv:2607.17407v2`, Sections 4.2–4.3):

1. **Homogeneous characterization (Theorem 4.9, lines 797–805)**:
   - For `k ≥ 2`, `Ψ_{T_k}` is a fouling map for `H = K + V ∘ π_Q` iff `R_{T_k} = 0` and
     `i_{dV} T_k = 0`.
   - For `k = 1`, `Ψ_{T_1}` is a fouling map for `H = K + V ∘ π_Q` iff `R_{T_1} = 0` and
     `d(♭(i_{dV} T_1)) = 0`.
2. **Kinetic energy specialization (Corollary 4.10, lines 850–853; Remark 4.11,
   lines 855–859)**:
   - For `k ≥ 1`, `Ψ_{T_k}` is a fouling map for the kinetic energy `K` iff `R_{T_k} = 0`.
   - When `R_{T_k} = 0`, `\mathrm{Tr}(L^l_{Ψ_{T_k}})` is an `l(k - 1)`-homogeneous first integral
     of `X_K` for every `l : ℕ`, inducing a hierarchy of Killing tensors on `(Q, g)`.
3. **Polynomial characterization (Theorem 4.12, lines 872–884)**:
   - `Ψ_T = ∑_{k ≤ s} Ψ_{T_k}` (`1 ≤ s`) is a fouling map for `H = K + V ∘ π_Q` iff
     `R_{T_k} = i_{dV} T_{k + 2}` (`k + 2 ≤ s`), `R_{T_s} = R_{T_{s - 1}} = 0`, and
     `d(♭(i_{dV} T_1)) = 0`.
4. **Remark 4.13 (lines 920–934) and Corollary 4.14 (lines 936–943)**:
   - Parity splitting of `R_{T_0} = i_{dV} T_2` (Remark 4.13(a)).
   - Additivity of `L_Ψ` and multinomial expansion of `L^l_{Ψ_T}` and `\mathrm{Tr}(L^l_{Ψ_T})`
     for polynomial maps `Ψ_T = ∑_{k ≤ s} Ψ_{T_k}` (Remark 4.13(b)).
   - Three-way equivalence (`List.TFAE`) for polynomial fouling maps of the kinetic energy `K`
     (Corollary 4.14).

## Main declarations

- `Papers.arxiv_2607_17407.isFoulingMap_bundleMapOfTensor_of_two_le`
- `Papers.arxiv_2607_17407.isFoulingMap_bundleMapOfTensor_one`
- `Papers.arxiv_2607_17407.isFoulingMap_bundleMapOfTensor_kineticEnergy_iff`
- `Papers.arxiv_2607_17407.isFirstIntegral_trace_foulingOperator_pow_kineticEnergy`
- `Papers.arxiv_2607_17407.trace_foulingOperator_pow_bundleMapOfTensor_cotangentScale`
- `Papers.arxiv_2607_17407.isFoulingMap_poly_zero_iff`
- `Papers.arxiv_2607_17407.isFoulingMap_poly_iff`
- `Papers.arxiv_2607_17407.foulingObstruction_zero_eq_contractFirst_iff`
- `Papers.arxiv_2607_17407.foulingOperator_sum`,
  `Papers.arxiv_2607_17407.traceCotangentEnd_foulingOperator_sum`,
  `Papers.arxiv_2607_17407.traceCotangentEnd_pow_foulingOperator_sum`
- `Papers.arxiv_2607_17407.isFoulingMap_poly_kineticEnergy_iff`,
  `Papers.arxiv_2607_17407.isFoulingMap_poly_kineticEnergy_iff_forall_isFoulingMap`,
  `Papers.arxiv_2607_17407.isFoulingMap_poly_kineticEnergy_tfae`

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): Section 4.2
  (lines 797–859) and Section 4.3 (lines 861–943).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero)
open ContravariantTensor (ext_evalForms isSymmetric_iff_evalForms isSymmetric_of_le_one)
open ContMDiffSection (evalLinearMap_surjective evalLinearMap_apply)
open scoped ContDiff Manifold Topology

/-! ### Local helpers for polynomial fouling characterizations -/

section Helpers

private abbrev cotI {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)

private abbrev mkCot {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] (q : Q)
    (p : TangentSpace I q →L[ℝ] ℝ) : CotangentBundle I Q :=
  TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) q p

private abbrev d₀ {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    (f : C^∞⟮I, Q; ℝ⟯) : SmoothForm I Q ℝ 1 := mextDerivₗ I 0 (SmoothForm.ofFunction f)

private theorem vec2 {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private theorem int_sum {EM HM M F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold JM ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {ι : Type*}
    (s : Finset ι) (Φ : ι → SmoothForm JM M F (k + 1))
    (X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯) :
    (∑ i ∈ s, Φ i).interior X = ∑ i ∈ s, (Φ i).interior X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => simp [hi, ih]

private theorem sf_sum {EM HM M F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold JM ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {ι : Type*}
    (s : Finset ι) (Φ : ι → SmoothForm JM M F k) (x : M) (v : Fin k → TangentSpace JM x) :
    (∑ i ∈ s, Φ i).1 x v = ∑ i ∈ s, (Φ i).1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, ih, Finset.sum_insert hi]

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

local notation "𝔛Q" => Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯
local notation "Ω¹Q" => SmoothForm I Q ℝ 1
local notation "𝒯" => ContravariantTensor I Q
local notation "Met" => Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)
local notation "cF" => contractFirst
local notation "eF" => evalForms
local notation "d1E" => degreeOneEquiv
local notation "eVF" => evalVectorField
local notation "bF" => flatVectorField
local notation "ω_" => pulledBackSymplecticForm

private theorem d₀_zero : d₀ (0 : C^∞⟮I, Q; ℝ⟯) = 0 := by
  apply degreeOneEquiv.injective; ext q v; rw [degreeOneEquiv_mextDeriv_ofFunction, map_zero,
    mvfderiv_apply_eq_mfderiv_apply]; change mfderiv _ _ (fun _ : Q ↦ (0 : ℝ)) q v = 0
  rw [mfderiv_const]; rfl

@[simp] private theorem cF_zero_r {k : ℕ} (θ : Ω¹Q) : cF θ (0 : 𝒯 (k + 1)) = 0 := by
  ext q ξ; simp

@[simp] private theorem cF_zero_l {k : ℕ} (T : 𝒯 (k + 1)) : cF (0 : Ω¹Q) T = 0 := by
  ext q ξ; rw [contractFirst_apply, map_zero, ContravariantTensor.zero_apply]
  exact (T q).map_coord_zero 0 rfl

@[simp] private theorem cF_neg_r {k : ℕ} (θ : Ω¹Q) (T : 𝒯 (k + 1)) : cF θ (-T) = -cF θ T := by
  ext q ξ; simp

@[simp] private theorem cF_sub_r {k : ℕ} (θ : Ω¹Q) (S T : 𝒯 (k + 1)) :
    cF θ (S - T) = cF θ S - cF θ T := by ext q ξ; simp

variable [FiniteDimensional ℝ E] [T2Space Q]

local notation "sh" => sharpOneForm
local notation "Ψ_" => bundleMapOfTensor
local notation "H_" => mechanicalHamiltonian
local notation "R_" => foulingObstruction
local notation "Rv" => vectorObstruction
local notation "lT" => lieDerivTensor
private abbrev Xb (f : C^∞⟮I, Q; ℝ⟯) := hamiltonianSection (basicFunction f)
private abbrev Xl (Y : 𝔛Q) := hamiltonianSection (linearFunction Y)
private abbrev Ωmech (g : Met) {k : ℕ} (T : 𝒯 (k + 1)) (V : C^∞⟮I, Q; ℝ⟯) :=
  mextDerivₗ (cotI I) 1 ((ω_ (Ψ_ g T)).interior (hamiltonianSection (H_ g V)))
private abbrev brV (Y Z : 𝔛Q) : 𝔛Q :=
  ⟨mlieBracket I Y Z, VectorField.contMDiff_mlieBracket Y.contMDiff Z.contMDiff⟩

private theorem ex_mvf_eq (q₀ : Q) (ξ : TangentSpace I q₀ →L[ℝ] ℝ) :
    ∃ f : C^∞⟮I, Q; ℝ⟯, mvfderiv I f q₀ = ξ := by
  let ρ : SmoothBumpFunction I q₀ := Classical.arbitrary _
  let ξE : E →L[ℝ] ℝ := ξ; let g : Q → ℝ := fun q ↦ ξE (extChartAt I q₀ q - extChartAt I q₀ q₀)
  let f : C^∞⟮I, Q; ℝ⟯ := ⟨fun q ↦ ρ q • g q, ρ.contMDiff_smul
    (ξE.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.sub contMDiffOn_const))⟩
  have hfg : (f : Q → ℝ) =ᶠ[𝓝 q₀] g := by
    filter_upwards [ρ.eventuallyEq_one] with q hq
    have hq1 : ρ q = 1 := hq; change ρ q • g q = g q; rw [hq1, one_smul]
  have hext : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I q₀) q₀ (ContinuousLinearMap.id ℝ E) := by
    have hd := ((contMDiffAt_extChartAt' (I := I) (n := ∞)
      (mem_chart_source H q₀)).mdifferentiableAt (by simp)).hasMFDerivAt
    rwa [TauCeti.mfderiv_extChartAt_eq_id] at hd
  have hg : HasMFDerivAt I 𝓘(ℝ, ℝ) g q₀ (ξE.comp (ContinuousLinearMap.id ℝ E - 0)) :=
    ξE.hasFDerivAt.hasMFDerivAt.comp q₀ (hext.sub (hasMFDerivAt_const (extChartAt I q₀ q₀) q₀))
  refine ⟨f, ?_⟩; ext u
  rw [hfg.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply, hg.mfderiv]
  let uE : E := u; change ξE ((ContinuousLinearMap.id ℝ E - 0) uE) = ξE uE
  rw [sub_zero]; rfl

private theorem closed_of_d (θ : Ω¹Q)
    (h : ∀ Y Z : 𝔛Q, ∀ q : Q, (mextDerivₗ I 1 θ).1 q ![Y q, Z q] = 0) : θ.IsClosed := by
  rw [isClosed_iff_mextDerivₗ_eq_zero]; ext q v
  obtain ⟨Y, hY⟩ := evalLinearMap_surjective (I := I) (F := E) (V := TangentSpace I) ∞ q (v 0)
  obtain ⟨Z, hZ⟩ := evalLinearMap_surjective (I := I) (F := E) (V := TangentSpace I) ∞ q (v 1)
  rw [evalLinearMap_apply] at hY hZ; rw [vec2 v, ← hY, ← hZ]; exact h Y Z q

end Helpers

/-!
### Sections 4.2 & 4.3: Theorem 4.9, Corollary 4.10, Remark 4.11, Theorem 4.12, Remark 4.13,
and Corollary 4.14
-/

section CharacterizationAndPolynomial

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Q]
  [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]

local notation "𝔛Q" => Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯
local notation "Ω¹Q" => SmoothForm I Q ℝ 1
local notation "𝒯" => ContravariantTensor I Q
local notation "Met" => Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)
local notation "cF" => contractFirst
local notation "eF" => evalForms
local notation "d1E" => degreeOneEquiv
local notation "eVF" => evalVectorField
local notation "bF" => flatVectorField
local notation "ω_" => pulledBackSymplecticForm
local notation "sh" => sharpOneForm
local notation "Ψ_" => bundleMapOfTensor
local notation "H_" => mechanicalHamiltonian
local notation "R_" => foulingObstruction
local notation "Rv" => vectorObstruction
local notation "lT" => lieDerivTensor

omit [I.Boundaryless] in
private theorem lieDerivTensor_neg_right {k : ℕ} (Y : 𝔛Q) (T : 𝒯 k) :
    lT Y (-T) = -lT Y T := by rw [← neg_one_smul ℝ T, lieDerivTensor_smul_right, neg_one_smul]

omit [I.Boundaryless] in
private theorem Rv_sh (g : Met) (T₀ : 𝒯 1) : Rv g (sh g (flatTensorOne g T₀)) = -R_ g T₀ := by
  have h := congrArg Neg.neg (foulingObstruction_ofVectorField g (sh g (flatTensorOne g T₀)))
  rw [ofVectorField_sharpOneForm_flatTensorOne, neg_neg] at h; exact h.symm

omit [I.Boundaryless] in
private theorem eq_zero_cf_d_cf_flat (g : Met) {r : ℕ} (S : 𝒯 (r + 2))
    (h : ∀ (f : C^∞⟮I, Q; ℝ⟯) (Y : 𝔛Q), cF (d₀ f) (cF (bF g Y) S) = 0) : S = 0 := by
  ext q ξ; obtain ⟨Y, hY⟩ := evalLinearMap_surjective (I := I) (F := E) (V := TangentSpace I) ∞ q
    ((g q).inverse (ξ 0)); rw [evalLinearMap_apply] at hY
  obtain ⟨f, hf⟩ := ex_mvf_eq (I := I) q (ξ 1)
  have h0 := congrArg (fun T : 𝒯 r ↦ T q (Fin.tail (Fin.tail ξ))) (h f Y)
  rw [contractFirst_apply, contractFirst_apply, degreeOneEquiv_flatVectorField, hY,
    (g.isInvertible q).self_apply_inverse, degreeOneEquiv_mextDeriv_ofFunction, hf,
    ContravariantTensor.zero_apply, zero_apply] at h0
  rwa [show Fin.cons (ξ 0) (Fin.cons (ξ 1) (Fin.tail (Fin.tail ξ))) = ξ from by
    ext i; cases i using Fin.cases with | zero => rfl | succ j => cases j using Fin.cases <;> rfl]
    at h0

/-- **Theorem 4.9(1)** (line 800): for `k = m + 2 ≥ 2` and symmetric
`T : 𝒯 (m + 3)`, `Ψ_T` is a fouling map for `H = K + V ∘ π_Q` iff `R_T = 0` and `i_{dV} T = 0`. -/
theorem isFoulingMap_bundleMapOfTensor_of_two_le
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {m : ℕ}
    {T : 𝒯 (m + 3)} (hT : T.IsSymmetric) (V : C^∞⟮I, Q; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian g V) (bundleMapOfTensor g T) ↔
      foulingObstruction g T = 0 ∧
        contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V)) T = 0 := by
  rw [isFoulingMap_iff_eval_basic_linear]
  refine ⟨fun ⟨_, hbl, _⟩ ↦ ?_, fun ⟨hR, hV⟩ ↦ ⟨fun f h α ↦
    mextDeriv_interior_bundleMapOfTensor_basic_basic g hT V f h α, fun f Y α ↦ ?_, fun Y Z α ↦ ?_⟩⟩
  · have hA (f : C^∞⟮I, Q; ℝ⟯) (Y : 𝔛Q) :
        cF (d₀ f) (cF (bF g Y) (R_ g T)) = 0 ∧ cF (d₀ V) (cF (d₀ f) (cF (bF g Y) T)) = 0 := by
      let A := cF (d₀ f) (cF (bF g Y) (R_ g T))
      let B := cF (d₀ V) (cF (d₀ f) (cF (bF g Y) T))
      have hAB (α : CotangentBundle I Q) : hom A α = 0 ∧ hom B α = 0 := by
        have h1 : hom A α - hom B α = 0 := by
          simpa only [mextDeriv_interior_bundleMapOfTensor_basic_linear_of_two_le g hT V f Y α]
            using hbl f Y α
        have h2 : hom A (cotangentScale 2 α) - hom B (cotangentScale 2 α) = 0 := by
          simpa only [mextDeriv_interior_bundleMapOfTensor_basic_linear_of_two_le g hT V f Y
            (cotangentScale 2 α)] using hbl f Y (cotangentScale 2 α)
        rw [hom_cotangentScale, hom_cotangentScale] at h2
        have h4' : 4 * hom A α - hom B α = 0 := (mul_eq_zero.mp (by
          calc (2 : ℝ) ^ m * (4 * hom A α - hom B α)
              = (2 : ℝ) ^ (m + 2) * hom A α - (2 : ℝ) ^ m * hom B α := by ring
            _ = 0 := h2)).resolve_left (pow_ne_zero m (by norm_num))
        exact ⟨by linarith, by linarith⟩
      exact ⟨(hom_eq_zero_iff_of_isSymmetric ((hT.contractFirst_foulingObstruction g
          (bF g Y)).contractFirst (d₀ f))).mp (by ext α; exact (hAB α).1),
        (hom_eq_zero_iff_of_isSymmetric
          (((hT.contractFirst _).contractFirst _).contractFirst _)).mp
          (by ext α; exact (hAB α).2)⟩
    refine ⟨eq_zero_cf_d_cf_flat g _ fun f Y ↦ (hA f Y).1,
      eq_zero_cf_d_cf_flat g (cF (d₀ V) T) fun f Y ↦ ?_⟩
    rw [contractFirst_contractFirst_comm hT (bF g Y) (d₀ V),
      contractFirst_contractFirst_comm (hT.contractFirst _) (d₀ f) (d₀ V)]
    exact (hA f Y).2
  · rw [mextDeriv_interior_bundleMapOfTensor_basic_linear_of_two_le g hT V f Y α, hR,
      contractFirst_contractFirst_comm (hT.contractFirst _) (d₀ V) (d₀ f),
      contractFirst_contractFirst_comm hT (d₀ V) (bF g Y), hV]; simp
  · have hU (U : 𝔛Q) : cF (d₀ V) (cF (bF g U) T) = 0 := by
      rw [contractFirst_contractFirst_comm hT (d₀ V) (bF g U), hV]; simp
    rw [mextDeriv_interior_bundleMapOfTensor_linear_linear g hT V Y Z α, hR, hU Z, hU Y, hU _]
    simp

omit [I.Boundaryless] in
private theorem eval_d_fT₁ (g : Met) {T₁ : 𝒯 2} (hT₁ : T₁.IsSymmetric) (V : C^∞⟮I, Q; ℝ⟯)
    (Y Z : 𝔛Q) (α : CotangentBundle I Q) :
    hom (lT Y (cF (d₀ V) (cF (bF g Z) T₁)) - lT Z (cF (d₀ V) (cF (bF g Y) T₁)) -
        cF (d₀ V) (cF (bF g (brV Y Z)) T₁)) α =
      (mextDerivₗ I 1 (flatTensorOne g (cF (d₀ V) T₁))).1 α.proj ![Y α.proj, Z α.proj] := by
  let S₁ := cF (d₀ V) T₁
  have hcf (U : 𝔛Q) : cF (d₀ V) (cF (bF g U) T₁) = cF (bF g U) S₁ :=
    contractFirst_contractFirst_comm hT₁ (d₀ V) (bF g U)
  have hev (A : 𝒯 0) : hom A α = eF A ![] α.proj := by
    rw [hom_apply, evalForms_apply]; norm_num [Nat.factorial]; congr 1; ext i; exact Fin.elim0 i
  have h0 (U : 𝔛Q) : eF (cF (bF g U) S₁) ![] = eF S₁ ![bF g U] := by
    rw [evalForms_contractFirst, show Fin.cons (bF g U) ![] = ![bF g U] from funext fun i ↦ by
      fin_cases i; rfl]
  have hL (W U : 𝔛Q) : eF (lT W (cF (bF g U) S₁)) ![] α.proj =
      mvfderiv I (eF S₁ ![bF g U]) α.proj (W α.proj) := by
    rw [evalForms_lieDerivTensor, Fintype.sum_empty, sub_zero, evalVectorField_apply,
      degreeOneEquiv_mextDeriv_ofFunction, h0]
  rw [hom_sub, hom_sub, ContMDiffMap.coe_sub, ContMDiffMap.coe_sub, Pi.sub_apply, Pi.sub_apply,
    hcf Z, hcf Y, hcf _, hev, hev, hev, hL Y Z, hL Z Y, h0, mextDeriv_flatTensorOne_eval]

/-- **Theorem 4.9(2)** (line 802): for `k = 1` and symmetric `T₁ : 𝒯 2`,
`Ψ_{T₁}` is a fouling map for `H = K + V ∘ π_Q` iff `R_{T₁} = 0` and `d(♭(i_{dV} T₁)) = 0`. -/
theorem isFoulingMap_bundleMapOfTensor_one
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {T₁ : 𝒯 2}
    (hT₁ : T₁.IsSymmetric) (V : C^∞⟮I, Q; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian g V) (bundleMapOfTensor g T₁) ↔
      foulingObstruction g T₁ = 0 ∧
        (flatTensorOne g
          (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V)) T₁)).IsClosed := by
  rw [isFoulingMap_iff_eval_basic_linear]
  refine ⟨fun ⟨_, hbl, hll⟩ ↦ ?_, fun ⟨hR, hcl⟩ ↦ ⟨fun f h α ↦
    mextDeriv_interior_bundleMapOfTensor_basic_basic g hT₁ V f h α,
    fun f Y α ↦ by rw [mextDeriv_interior_bundleMapOfTensor_basic_linear_one g hT₁, hR]; simp,
    fun Y Z α ↦ by rw [mextDeriv_interior_bundleMapOfTensor_linear_linear g hT₁, hR,
      eval_d_fT₁ g hT₁, (isClosed_iff_mextDerivₗ_eq_zero _).mp hcl]; simp⟩⟩
  have hR : R_ g T₁ = 0 := eq_zero_cf_d_cf_flat g (R_ g T₁) fun f Y ↦
    (hom_eq_zero_iff_of_isSymmetric ((hT₁.contractFirst_foulingObstruction g
      (bF g Y)).contractFirst (d₀ f))).mp <| by
      ext α; rw [ContMDiffMap.coe_zero, Pi.zero_apply,
        ← mextDeriv_interior_bundleMapOfTensor_basic_linear_one g hT₁ V f Y α]; exact hbl f Y α
  refine ⟨hR, closed_of_d _ fun Y Z q ↦ ?_⟩
  have h0 := hll Y Z (mkCot q 0)
  rw [mextDeriv_interior_bundleMapOfTensor_linear_linear g hT₁, hR, eval_d_fT₁ g hT₁] at h0
  simpa using h0

/-- **Corollary 4.10** (lines 850–853): for any `k : ℕ` and symmetric
`T : 𝒯 (k + 1)`, `Ψ_T` is a fouling map for the kinetic energy `K` iff `R_T = 0`. -/
theorem isFoulingMap_bundleMapOfTensor_kineticEnergy_iff
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    {T : 𝒯 (k + 1)} (hT : T.IsSymmetric) :
    IsFoulingMap (kineticEnergy g) (bundleMapOfTensor g T) ↔ foulingObstruction g T = 0 := by
  rw [← mechanicalHamiltonian_zero_potential g]
  have hd0 : mextDerivₗ I 0 (SmoothForm.ofFunction (0 : C^∞⟮I, Q; ℝ⟯)) = 0 := d₀_zero
  match k with
  | 0 =>
    nth_rw 1 [← ofVectorField_sharpOneForm_flatTensorOne g T]
    rw [isFoulingMap_ofVectorField_iff, Rv_sh, neg_eq_zero]
  | 1 =>
    rw [isFoulingMap_bundleMapOfTensor_one g hT 0, hd0, cF_zero_l, flatTensorOne_zero]
    simp [isClosed_iff_mextDerivₗ_eq_zero]
  | m + 2 =>
    rw [isFoulingMap_bundleMapOfTensor_of_two_le g hT 0, hd0, cF_zero_l]
    simp

/-- **Remark 4.11** (`ReebCosy.tex`, lines 855–859): if `T : 𝒯 (k + 1)` is symmetric with
`R_T = 0`, then `\mathrm{Tr}(L^l_{Ψ_T})` is a first integral of the geodesic Hamiltonian vector
field `X_K` for every `l : ℕ`. -/
theorem isFirstIntegral_trace_foulingOperator_pow_kineticEnergy
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    {T : 𝒯 (k + 1)} (hT : T.IsSymmetric) (hR : foulingObstruction g T = 0)
    (l : ℕ) (α : CotangentBundle I Q) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (traceCotangentEnd (cotangentEndPow (foulingOperator (bundleMapOfTensor g T)) l)) α
      (hamiltonianSection (kineticEnergy g) α) = 0 :=
  isFirstIntegral_trace_foulingOperator_pow
    ((isFoulingMap_bundleMapOfTensor_kineticEnergy_iff g hT).mpr hR) l α

omit [I.Boundaryless] in
private theorem verticalFiberDeriv_bundleMapOfTensor_cotangentScale
    (g : Met) {k : ℕ} (hk : 1 ≤ k) (T : 𝒯 (k + 1)) (c : ℝ) (α : CotangentBundle I Q) :
    (verticalFiberDeriv (bundleMapOfTensor g T) (cotangentScale c α) :
        (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) =
      (c ^ (k - 1)) • (verticalFiberDeriv (bundleMapOfTensor g T) α :
        (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let F := E →L[ℝ] ℝ
  let Tα : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 2) ↦ F) ℝ := T α.proj
  let gα : E →L[ℝ] F := g α.proj
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ F) F :=
    (((m + 1).factorial : ℝ)⁻¹) •
      ((ContinuousLinearMap.compL ℝ E F ℝ).flip gα).compContinuousMultilinearMap Tα.curryRight
  let diag : F →L[ℝ] (Fin (m + 1) → F) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ F
  have hfun (q : Q) (hq : q = α.proj) :
      (fun p : F ↦ ((bundleMapOfTensor g T).fiberMap (mkCot q p) : F)) =
        fun p : F ↦ M (diag p) := by
    subst hq; funext p; ext v
    rw [bundleMapOfTensor_fiberMap_apply]
    simp only [M, diag, Tα, gα, smul_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply]
    rfl
  have hfd (p₀ : F) :
      fderiv ℝ (fun p : F ↦ M (diag p)) p₀ = (M.linearDeriv (diag p₀)).comp diag :=
    ((M.hasFDerivAt (diag p₀)).comp p₀ diag.hasFDerivAt).fderiv
  rw [verticalFiberDeriv_def, verticalFiberDeriv_def,
    hfun (cotangentScale c α).proj (cotangentScale_proj c α), hfun α.proj rfl,
    cotangentScale_snd]
  let p₀ : F := α.2
  change fderiv ℝ (fun p : F ↦ M (diag p)) (c • p₀) =
    (c ^ (m + 1 - 1)) • fderiv ℝ (fun p : F ↦ M (diag p)) p₀
  rw [hfd, hfd, Nat.add_sub_cancel]
  ext δp v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousMultilinearMap.linearDeriv_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hupd : Function.update (diag (c • p₀)) i (diag δp i) =
      fun j : Fin (m + 1) ↦
        (if j = i then (1 : ℝ) else c) • Function.update (diag p₀) i (diag δp i) j := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [diag, hji]
  have hprod : (∏ j : Fin (m + 1), if j = i then (1 : ℝ) else c) = c ^ m := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, one_mul]
    rw [Finset.prod_congr rfl (g := fun _ ↦ c) fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [hupd, M.map_smul_univ, hprod]; rfl

private theorem linearEquiv_conj_pow {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (A : V →ₗ[ℝ] V) (n : ℕ) :
    e.conj (A ^ n) = (e.conj A) ^ n := by
  induction n with
  | zero => ext w; simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change e.conj (A.comp (A ^ n)) = (e.conj A).comp ((e.conj A) ^ n)
    rw [LinearEquiv.conj_comp, ih]

omit [I.Boundaryless] in
/-- **Remark 4.11 & Eq. (4.24)** (`ReebCosy.tex`, lines 838–846, 855–859): for `1 ≤ k`,
`T : 𝒯 (k + 1)`, and `l : ℕ`, the trace `\mathrm{Tr}(L^l_{Ψ_T})` is fiberwise homogeneous of
degree `l * (k - 1)` on `T*Q`. -/
theorem trace_foulingOperator_pow_bundleMapOfTensor_cotangentScale
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    (hk : 1 ≤ k) (T : 𝒯 (k + 1)) (l : ℕ) (c : ℝ) (α : CotangentBundle I Q) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (bundleMapOfTensor g T)) l)
        (cotangentScale c α) =
      c ^ (l * (k - 1)) *
        traceCotangentEnd (cotangentEndPow (foulingOperator (bundleMapOfTensor g T)) l) α := by
  rw [trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow,
    trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow]
  let F := E →L[ℝ] ℝ
  let ψ₁ : (TangentSpace I (cotangentScale c α).proj →L[ℝ] ℝ) ≃ₗ[ℝ] F :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let ψ₂ : (TangentSpace I α.proj →L[ℝ] ℝ) ≃ₗ[ℝ] F :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have htr₁ : LinearMap.trace ℝ (TangentSpace I (cotangentScale c α).proj →L[ℝ] ℝ)
        ((verticalFiberDeriv (bundleMapOfTensor g T) (cotangentScale c α)).toLinearMap ^ l) =
      LinearMap.trace ℝ F
        ((ψ₁.conj (verticalFiberDeriv (bundleMapOfTensor g T) (cotangentScale c α)).toLinearMap) ^
          l) := by
    rw [← LinearMap.trace_conj' _ ψ₁, linearEquiv_conj_pow ψ₁]
  have htr₂ : LinearMap.trace ℝ (TangentSpace I α.proj →L[ℝ] ℝ)
        ((verticalFiberDeriv (bundleMapOfTensor g T) α).toLinearMap ^ l) =
      LinearMap.trace ℝ F
        ((ψ₂.conj (verticalFiberDeriv (bundleMapOfTensor g T) α).toLinearMap) ^ l) := by
    rw [← LinearMap.trace_conj' _ ψ₂, linearEquiv_conj_pow ψ₂]
  have hv := verticalFiberDeriv_bundleMapOfTensor_cotangentScale g hk T c α
  have hlin :
      ψ₁.conj (verticalFiberDeriv (bundleMapOfTensor g T) (cotangentScale c α)).toLinearMap =
        (c ^ (k - 1)) • ψ₂.conj (verticalFiberDeriv (bundleMapOfTensor g T) α).toLinearMap := by
    ext p v; exact congrArg (· p v) hv
  rw [htr₁, htr₂, hlin, smul_pow, map_smul, smul_eq_mul, ← pow_mul, mul_comm (k - 1) l]; ring

/-- **Theorem 4.12 (`s = 0` base case)** (lines 872–884). -/
theorem isFoulingMap_poly_zero_iff
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T : (k : ℕ) → 𝒯 (k + 1)) (V : C^∞⟮I, Q; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian g V)
        (∑ k ∈ Finset.range 1, bundleMapOfTensor g (T k)) ↔
      foulingObstruction g (T 0) = 0 := by
  rw [Finset.sum_range_one]; nth_rw 1 [← ofVectorField_sharpOneForm_flatTensorOne g (T 0)]
  rw [isFoulingMap_ofVectorField_iff, Rv_sh, neg_eq_zero]

private def polyBLTensor (g : Met) (T : (k : ℕ) → 𝒯 (k + 1)) (V f : C^∞⟮I, Q; ℝ⟯) (Y : 𝔛Q)
    (s' r : ℕ) : 𝒯 r :=
  if r < s' then cF (d₀ f) (cF (bF g Y) (R_ g (T r) - cF (d₀ V) (T (r + 2))))
  else cF (d₀ f) (cF (bF g Y) (R_ g (T r)))

omit [I.Boundaryless] in
private theorem polyBLTensor_isSymmetric (g : Met) {s' : ℕ} (T : (k : ℕ) → 𝒯 (k + 1))
    (hT : ∀ k ≤ s' + 1, (T k).IsSymmetric) (V f : C^∞⟮I, Q; ℝ⟯) (Y : 𝔛Q) (r : ℕ)
    (hr : r ≤ s' + 1) : (polyBLTensor g T V f Y s' r).IsSymmetric := by
  rcases r with _ | m
  · exact isSymmetric_of_le_one (Nat.zero_le 1) (polyBLTensor g T V f Y s' 0)
  · dsimp [polyBLTensor]; split_ifs with hlt
    · rw [cF_sub_r]; exact (((hT (m + 1) hr).contractFirst_foulingObstruction g _).sub
        (((hT (m + 3) (by omega)).contractFirst (d₀ V)).contractFirst _)).contractFirst _
    · exact ((hT (m + 1) hr).contractFirst_foulingObstruction g _).contractFirst _

private theorem poly_bl_sum (g : Met) {s' : ℕ} (T : (k : ℕ) → 𝒯 (k + 1))
    (hT : ∀ k ≤ s' + 1, (T k).IsSymmetric) (V f : C^∞⟮I, Q; ℝ⟯) (Y : 𝔛Q) (α : CotangentBundle I Q) :
    ∑ k ∈ Finset.range (s' + 2), (Ωmech g (T k) V).1 α ![Xb f α, Xl Y α] =
      ∑ k ∈ Finset.range (s' + 2), hom (polyBLTensor g T V f Y s' k) α := by
  let Ω (k : ℕ) := (Ωmech g (T k) V).1 α ![Xb f α, Xl Y α]
  let CF (r : ℕ) (U : 𝒯 (r + 2)) := hom (cF (d₀ f) (cF (bF g Y) U)) α
  have h0 : Ω 0 = CF 0 (R_ g (T 0)) := by
    dsimp [Ω, CF]; nth_rw 1 [← ofVectorField_sharpOneForm_flatTensorOne g (T 0)]
    rw [mextDeriv_interior_ofVectorField_basic_linear_eq_hom, Rv_sh, cF_neg_r, cF_neg_r, hom_neg,
      ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg]
  have h1 : Ω 1 = CF 1 (R_ g (T 1)) :=
    mextDeriv_interior_bundleMapOfTensor_basic_linear_one g (hT 1 (by omega)) V f Y α
  have hge (m : ℕ) (hm : m < s') : Ω (m + 2) = CF (m + 2) (R_ g (T (m + 2))) -
      CF m (cF (d₀ V) (T (m + 2))) := by
    dsimp [Ω, CF]
    rw [mextDeriv_interior_bundleMapOfTensor_basic_linear_of_two_le g (hT (m + 2) (by omega)),
      contractFirst_contractFirst_comm ((hT (m + 2) (by omega)).contractFirst _) (d₀ V) (d₀ f),
      contractFirst_contractFirst_comm (hT (m + 2) (by omega)) (d₀ V) _]
  have hsum1 : ∑ k ∈ Finset.range (s' + 2), Ω k = (∑ k ∈ Finset.range (s' + 2), CF k (R_ g (T k)))
      - ∑ m ∈ Finset.range s', CF m (cF (d₀ V) (T (m + 2))) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', h0, h1, Finset.sum_congr rfl fun m hm ↦
      hge m (Finset.mem_range.mp hm), Finset.sum_sub_distrib, Finset.sum_range_succ'
      (f := fun k ↦ CF k (R_ g (T k))), Finset.sum_range_succ' (f := fun k ↦
      CF (k + 1) (R_ g (T (k + 1))))]; ring
  have hfront : ∑ k ∈ Finset.range s', hom (polyBLTensor g T V f Y s' k) α =
      (∑ k ∈ Finset.range s', CF k (R_ g (T k))) -
      ∑ m ∈ Finset.range s', CF m (cF (d₀ V) (T (m + 2))) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [polyBLTensor, CF, Finset.mem_range.mp hk, cF_neg_r, sub_eq_add_neg]
  rw [hsum1, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ (f := fun k ↦ hom (polyBLTensor g T V f Y s' k) α),
    Finset.sum_range_succ (f := fun k ↦ hom (polyBLTensor g T V f Y s' k) α)]
  simp only [polyBLTensor, show ¬ (s' + 1 < s') by omega, show ¬ (s' < s') by omega, ↓reduceIte]
    at *; dsimp [CF] at *; rw [hfront]; ring

private theorem poly_ll_sum (g : Met) {s' : ℕ} (T : (k : ℕ) → 𝒯 (k + 1))
    (hT : ∀ k ≤ s' + 1, (T k).IsSymmetric) (V : C^∞⟮I, Q; ℝ⟯) (Y Z : 𝔛Q)
    (α : CotangentBundle I Q) (hrec : ∀ k, k + 2 ≤ s' + 1 → R_ g (T k) = cF (d₀ V) (T (k + 2)))
    (hs1 : R_ g (T (s' + 1)) = 0) (hs0 : R_ g (T s') = 0) :
    ∑ k ∈ Finset.range (s' + 2), (Ωmech g (T k) V).1 α ![Xl Y α, Xl Z α] =
      (mextDerivₗ I 1 (flatTensorOne g (cF (d₀ V) (T 1)))).1 α.proj ![Y α.proj, Z α.proj] := by
  let br {r : ℕ} (W : 𝔛Q → 𝒯 r) : 𝒯 r := lT Y (W Z) - lT Z (W Y) - W (brV Y Z)
  let P (k : ℕ) := hom (br fun U ↦ cF (bF g U) (R_ g (T k))) α
  let Qp (k : ℕ) := hom (br fun U ↦ cF (d₀ V) (cF (bF g U) (T (k + 1)))) α
  have hterm (k : ℕ) (hk : k ≤ s' + 1) :
      (Ωmech g (T k) V).1 α ![Xl Y α, Xl Z α] = -P k + (if k = 0 then 0 else Qp (k - 1)) := by
    rcases k with _ | m
    · simp only [↓reduceIte, add_zero]
      nth_rw 1 [← ofVectorField_sharpOneForm_flatTensorOne g (T 0)]
      rw [mextDeriv_interior_ofVectorField_linear_linear, Rv_sh]
      simp only [P, br, cF_neg_r, lieDerivTensor_neg_right, sub_eq_add_neg, hom_add, hom_neg,
        ContMDiffMap.coe_add, ContMDiffMap.coe_neg, Pi.add_apply, Pi.neg_apply]; ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact mextDeriv_interior_bundleMapOfTensor_linear_linear g (hT (m + 1) hk) V Y Z α
  have hsum : ∑ k ∈ Finset.range (s' + 2), (Ωmech g (T k) V).1 α ![Xl Y α, Xl Z α] =
      -(∑ k ∈ Finset.range (s' + 2), P k) + ∑ m ∈ Finset.range (s' + 1), Qp m := by
    rw [Finset.sum_congr rfl fun k hk ↦ hterm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_range_succ' (f := fun k ↦ if k = 0 then 0 else Qp (k - 1)) (s' + 1)]; simp
  have hPQ (m : ℕ) (hm : m < s') : P m = Qp (m + 1) := by
    have hcf (U : 𝔛Q) : cF (bF g U) (R_ g (T m)) = cF (d₀ V) (cF (bF g U) (T (m + 2))) := by
      rw [hrec m (by omega), contractFirst_contractFirst_comm (hT (m + 2) (by omega)) _ (d₀ V)]
    dsimp [P, Qp, br]; simp_rw [hcf]
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, show P s' = 0 by simp [P, br, hs0],
    show P (s' + 1) = 0 by simp [P, br, hs1], add_zero, add_zero, Finset.sum_range_succ' Qp s',
    Finset.sum_congr rfl fun m hm ↦ hPQ m (Finset.mem_range.mp hm),
    ← eval_d_fT₁ g (hT 1 (by omega)) V Y Z α]; ring

/-- **Theorem 4.12** (lines 872–884): for `1 ≤ s` and symmetric tensors
`T_k ∈ 𝒯(k + 1)` (`k ≤ s`), `Ψ_poly = ∑_{k ≤ s} Ψ_{T_k}` is a fouling map for `H = K + V ∘ π_Q`
iff `R_{T_k} = i_{dV} T_{k + 2}` (`k + 2 ≤ s`), `R_{T_s} = R_{T_{s - 1}} = 0`, and
`d(♭(i_{dV} T₁)) = 0`. -/
theorem isFoulingMap_poly_iff
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {s : ℕ} (hs : 1 ≤ s)
    (T : (k : ℕ) → 𝒯 (k + 1)) (hT : ∀ k ≤ s, (T k).IsSymmetric) (V : C^∞⟮I, Q; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian g V)
        (∑ k ∈ Finset.range (s + 1), bundleMapOfTensor g (T k)) ↔
      (∀ k, k + 2 ≤ s →
        foulingObstruction g (T k) =
          contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V)) (T (k + 2))) ∧
      (foulingObstruction g (T s) = 0 ∧ foulingObstruction g (T (s - 1)) = 0) ∧
      (flatTensorOne g
        (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V)) (T 1))).IsClosed := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
  let H := H_ g V; let X₀ := sh g (flatTensorOne g (T 0))
  have hT₀ : ofVectorField X₀ = T 0 := ofVectorField_sharpOneForm_flatTensorOne g (T 0)
  have hΩ_sum (W₁ W₂ : Cₛ^∞⟮cotI I; E × (E →L[ℝ] ℝ),
      (TangentSpace (cotI I) : CotangentBundle I Q → Type _)⟯) (α : CotangentBundle I Q) :
      (mextDerivₗ (cotI I) 1 ((ω_ (∑ k ∈ Finset.range (s' + 2), Ψ_ g (T k))).interior
          (hamiltonianSection H))).1 α ![W₁ α, W₂ α] =
        ∑ k ∈ Finset.range (s' + 2), (Ωmech g (T k) V).1 α ![W₁ α, W₂ α] := by
    rw [pulledBackSymplecticForm_sum, int_sum, map_sum, sf_sum]
  have hbb (f h : C^∞⟮I, Q; ℝ⟯) (α : CotangentBundle I Q) :
      ∑ k ∈ Finset.range (s' + 2), (Ωmech g (T k) V).1 α ![Xb f α, Xb h α] = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rcases k with _ | m
      · nth_rw 1 [← hT₀]; exact mextDeriv_interior_ofVectorField_basic_basic g X₀ V f h α
      · exact mextDeriv_interior_bundleMapOfTensor_basic_basic g
          (hT (m + 1) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) V f h α
  have hbl_iff : (∀ (f : C^∞⟮I, Q; ℝ⟯) (Y : 𝔛Q) (α : CotangentBundle I Q),
        ∑ k ∈ Finset.range (s' + 2), (Ωmech g (T k) V).1 α ![Xb f α, Xl Y α] = 0) ↔
      (∀ k, k + 2 ≤ s' + 1 → R_ g (T k) = cF (d₀ V) (T (k + 2))) ∧
      (R_ g (T (s' + 1)) = 0 ∧ R_ g (T s') = 0) := by
    refine ⟨fun h ↦ ?_, fun ⟨hrec, hs1, hs0⟩ f Y α ↦ ?_⟩
    · have hC (f : C^∞⟮I, Q; ℝ⟯) (Y : 𝔛Q) (k : ℕ) (hk : k ≤ s' + 1) :
          polyBLTensor g T V f Y s' k = 0 :=
        (sum_hom_eq_zero_iff_of_isSymmetric (polyBLTensor g T V f Y s')
          (polyBLTensor_isSymmetric g T hT V f Y)).mp (fun α ↦ by
            have h' := h f Y α; rwa [poly_bl_sum g T hT] at h') k hk
      refine ⟨fun k hk ↦ sub_eq_zero.mp (eq_zero_cf_d_cf_flat g _ fun f Y ↦ by
          simpa [polyBLTensor, show k < s' by omega] using hC f Y k (by omega)),
        eq_zero_cf_d_cf_flat g _ fun f Y ↦ by
          simpa [polyBLTensor, show ¬ s' + 1 < s' by omega] using hC f Y (s' + 1) le_rfl,
        eq_zero_cf_d_cf_flat g _ fun f Y ↦ by
          simpa [polyBLTensor, show ¬ s' < s' by omega] using hC f Y s' (by omega)⟩
    · rw [poly_bl_sum g T hT]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ s' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [polyBLTensor]; split_ifs with hlt
      · rw [hrec k (by omega), sub_self]; simp
      · rcases (by omega : k = s' ∨ k = s' + 1) with rfl | rfl
        · rw [hs0]; simp
        · rw [hs1]; simp
  change IsFoulingMap H (∑ k ∈ Finset.range (s' + 2), Ψ_ g (T k)) ↔ _
  rw [isFoulingMap_iff_eval_basic_linear]; simp_rw [hΩ_sum]
  refine ⟨fun ⟨_, hbl, hll⟩ ↦ ?_, fun ⟨hrec, ⟨hs1, hs0⟩, hcl⟩ ↦ ⟨hbb, hbl_iff.mpr ⟨hrec, hs1, hs0⟩,
    fun Y Z α ↦ by rw [poly_ll_sum g T hT V Y Z α hrec hs1 hs0,
      (isClosed_iff_mextDerivₗ_eq_zero _).mp hcl]; rfl⟩⟩
  obtain ⟨hrec, hs1, hs0⟩ := hbl_iff.mp hbl
  refine ⟨hrec, ⟨hs1, hs0⟩, closed_of_d _ fun Y Z q ↦ ?_⟩
  rw [← poly_ll_sum g T hT V Y Z (mkCot q 0) hrec hs1 hs0]; exact hll Y Z (mkCot q 0)

omit [I.Boundaryless] in
/-- **Remark 4.13(a)** (`ReebCosy.tex`, lines 922–923): for `T₀ ∈ 𝒯 1` and symmetric `T₂ ∈ 𝒯 3`,
`R_{T₀} = i_{dV} T₂` iff `R_{T₀} = 0` and `i_{dV} T₂ = 0`, because `R_{T₀}` is skew-symmetric
while `i_{dV} T₂` is symmetric. -/
theorem foulingObstruction_zero_eq_contractFirst_iff
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : 𝒯 1) {T₂ : 𝒯 3} (hT₂ : T₂.IsSymmetric) (V : C^∞⟮I, Q; ℝ⟯) :
    foulingObstruction g T₀ =
        contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V)) T₂ ↔
      foulingObstruction g T₀ = 0 ∧
        contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V)) T₂ = 0 := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ h1.trans h2.symm⟩
  let X₀ := sh g (flatTensorOne g T₀)
  have hT₀ : ofVectorField X₀ = T₀ := ofVectorField_sharpOneForm_flatTensorOne g T₀
  have hskew (α β : Ω¹Q) : eF (R_ g T₀) ![α, β] = -eF (R_ g T₀) ![β, α] := by
    rw [← hT₀, foulingObstruction_ofVectorField, evalForms_neg, evalForms_neg,
      vectorObstruction_antisymm g X₀ α β, neg_neg]
  have hsym (α β : Ω¹Q) : eF (cF (d₀ V) T₂) ![α, β] = eF (cF (d₀ V) T₂) ![β, α] := by
    have hsw :=
      (isSymmetric_iff_evalForms _).mp (hT₂.contractFirst (d₀ V)) (Equiv.swap 0 1) ![β, α]
    rwa [show (![β, α] ∘ Equiv.swap (0 : Fin 2) 1) = ![α, β] from
      funext fun i ↦ by fin_cases i <;> rfl] at hsw
  have h0 : cF (d₀ V) T₂ = 0 := by
    rw [ext_evalForms]; intro γ; ext q
    have h1 := congrArg (fun S ↦ eF S ![γ 0, γ 1] q) heq
    have h2 := congrArg (· q) (hskew (γ 0) (γ 1))
    have h3 := congrArg (fun S ↦ eF S ![γ 1, γ 0] q) heq
    have h4 := congrArg (· q) (hsym (γ 1) (γ 0))
    rw [vec2 γ, evalForms_zero, ContMDiffMap.coe_zero, Pi.zero_apply]
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at h2; linarith
  exact ⟨heq.trans h0, h0⟩

omit [I.Boundaryless] [T2Space Q] in
/-- **Remark 4.13(b)** (`ReebCosy.tex`, line 926): the induced `(1, 1)`-tensor field `L_Ψ` is
additive in finite fiberwise sums of bundle maps over the identity. -/
theorem foulingOperator_sum {ι : Type*} (s : Finset ι) (Ψ : ι → BundleMapOverId I Q)
    (α : CotangentBundle I Q) :
    foulingOperator (∑ i ∈ s, Ψ i) α = ∑ i ∈ s, foulingOperator (Ψ i) α := by
  ext η v
  simp only [foulingOperator_apply, ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_apply,
    pulledBackSymplecticForm_sum, sum_apply, SmoothBundleForm.eval₂_apply]
  exact sf_sum s (fun i ↦ (pulledBackSymplecticForm (Ψ i) :
      SmoothForm (cotI I) (CotangentBundle I Q) ℝ 2)) α
    ![((CotangentBundle.symplecticForm I Q).flat α).inverse η, v]

omit [I.Boundaryless] [T2Space Q] in
/-- **Remark 4.13(b)** (`ReebCosy.tex`, line 932): the trace `\mathrm{Tr}(L_Ψ)` is additive in
finite fiberwise sums of bundle maps over the identity. -/
theorem traceCotangentEnd_foulingOperator_sum {ι : Type*} (s : Finset ι)
    (Ψ : ι → BundleMapOverId I Q) (α : CotangentBundle I Q) :
    traceCotangentEnd (foulingOperator (∑ i ∈ s, Ψ i)) α =
      ∑ i ∈ s, traceCotangentEnd (foulingOperator (Ψ i)) α := by
  rw [traceCotangentEnd_def, foulingOperator_sum]
  have hsum : (∑ i ∈ s, foulingOperator (Ψ i) α).toLinearMap =
      ∑ i ∈ s, (foulingOperator (Ψ i) α).toLinearMap := by
    ext η v; simp [LinearMap.sum_apply]
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (traceCotangentEnd_def _ _).symm

private theorem sum_pow_eq_sum_piFinset_list_prod {R ι : Type*} [Semiring R] (s : Finset ι)
    (a : ι → R) :
    ∀ l : ℕ, (∑ i ∈ s, a i) ^ l =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin l ↦ s), (List.ofFn fun j : Fin l ↦ a (f j)).prod
  | 0 => by
    rw [pow_zero]
    have hpi : Fintype.piFinset (fun _ : Fin 0 ↦ s) = {Fin.elim0} := by
      ext f
      simp [funext_iff]
    rw [hpi, Finset.sum_singleton]
    rfl
  | l + 1 => by
    rw [pow_succ', sum_pow_eq_sum_piFinset_list_prod s a l, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro ⟨i, g⟩ hp
      rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      rw [Fintype.mem_piFinset]
      intro j
      refine Fin.cases hp.1 (fun k ↦ hp.2 k) j
    · intro ⟨i₁, g₁⟩ _ ⟨i₂, g₂⟩ _ h
      have hi : i₁ = i₂ := by simpa using congrFun h 0
      have hg : g₁ = g₂ := funext fun k ↦ by simpa using congrFun h k.succ
      exact Prod.ext hi hg
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨(f 0, fun k ↦ f k.succ), ?_, ?_⟩
      · rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨hf 0, fun k ↦ hf k.succ⟩
      · exact Fin.cons_self_tail f
    · intro ⟨i, g⟩ _
      rw [List.ofFn_succ, List.prod_cons]
      rfl

omit [I.Boundaryless] [T2Space Q] in
/-- **Remark 4.13(b)** (`ReebCosy.tex`, lines 928–930): multinomial expansion of the trace
`\mathrm{Tr}(L^l_{\sum_i Ψ_i})` into a sum of traces of `l`-fold operator compositions. -/
theorem traceCotangentEnd_pow_foulingOperator_sum {ι : Type*} (s : Finset ι)
    (Ψ : ι → BundleMapOverId I Q) (l : ℕ) (α : CotangentBundle I Q) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (∑ i ∈ s, Ψ i)) l) α =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin l ↦ s),
        LinearMap.trace ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α →L[ℝ] ℝ)
          (List.prod (List.ofFn fun j : Fin l ↦ (foulingOperator (Ψ (f j)) α).toLinearMap)) := by
  have hpow (T : CotangentEndField (cotI I) (CotangentBundle I Q)) :
      ∀ m : ℕ, (cotangentEndPow T m α).toLinearMap = (T α).toLinearMap ^ m := fun m ↦ by
    induction m with
    | zero => ext η v; rw [cotangentEndPow_zero, cotangentEndId_apply]; rfl
    | succ m ih =>
      ext η v
      rw [cotangentEndPow_succ, CotangentEndField.comp_apply, pow_succ']
      change T α ((cotangentEndPow T m α).toLinearMap η) v = T α (((T α).toLinearMap ^ m) η) v
      rw [ih]
  have hsum : (foulingOperator (∑ i ∈ s, Ψ i) α).toLinearMap =
      ∑ i ∈ s, (foulingOperator (Ψ i) α).toLinearMap := by
    rw [foulingOperator_sum]
    ext η v
    simp [LinearMap.sum_apply]
  rw [traceCotangentEnd_def, hpow, hsum, sum_pow_eq_sum_piFinset_list_prod, map_sum]

/-- **Corollary 4.14 (`(i) ↔ (ii)`)** (`ReebCosy.tex`, lines 936–943): when `V = 0`
(geodesic/kinetic energy Hamiltonian `K`), `Ψ_poly = ∑_{k ≤ s} Ψ_{T_k}` is a fouling map for `K`
iff `R_{T_k} = 0` for all `k ≤ s`. -/
theorem isFoulingMap_poly_kineticEnergy_iff
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {s : ℕ}
    (T : (k : ℕ) → 𝒯 (k + 1)) (hT : ∀ k ≤ s, (T k).IsSymmetric) :
    IsFoulingMap (kineticEnergy g)
        (∑ k ∈ Finset.range (s + 1), bundleMapOfTensor g (T k)) ↔
      ∀ k ≤ s, foulingObstruction g (T k) = 0 := by
  rw [← mechanicalHamiltonian_zero_potential g]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [isFoulingMap_poly_zero_iff]
    exact ⟨fun h k hk ↦ by rw [Nat.le_zero.mp hk]; exact h, fun h ↦ h 0 le_rfl⟩
  · rw [isFoulingMap_poly_iff g hs T hT 0]
    have hV0 (r : ℕ) : cF (d₀ (0 : C^∞⟮I, Q; ℝ⟯)) (T r) = 0 := by rw [d₀_zero, cF_zero_l]
    have hcl0 : (flatTensorOne g (0 : 𝒯 1)).IsClosed := by
      rw [flatTensorOne_zero, isClosed_iff_mextDerivₗ_eq_zero, map_zero]
    simp_rw [show ∀ r, cF (mextDerivₗ I 0 (SmoothForm.ofFunction (0 : C^∞⟮I, Q; ℝ⟯)))
      (T r) = 0 from hV0]; simp only [hcl0, and_true]
    refine ⟨fun ⟨hrec, hs0, hs1⟩ k hk ↦ ?_,
      fun h ↦ ⟨fun k hk ↦ h k (by omega), h s le_rfl, h (s - 1) (Nat.sub_le s 1)⟩⟩
    rcases (by omega : k + 2 ≤ s ∨ k = s - 1 ∨ k = s) with hlt | rfl | rfl
    · exact hrec k hlt
    · exact hs1
    · exact hs0

/-- **Corollary 4.14 (`(i) ↔ (iii)`)** (`ReebCosy.tex`, lines 936–943): for the kinetic energy
`K`, a polynomial bundle map `Ψ_T = ∑_{k ≤ s} Ψ_{T_k}` is a fouling map for `K` iff every
homogeneous component `Ψ_{T_k}` (`k ≤ s`) is a fouling map for `K`. -/
theorem isFoulingMap_poly_kineticEnergy_iff_forall_isFoulingMap
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {s : ℕ}
    (T : (k : ℕ) → 𝒯 (k + 1)) (hT : ∀ k ≤ s, (T k).IsSymmetric) :
    IsFoulingMap (kineticEnergy g)
        (∑ k ∈ Finset.range (s + 1), bundleMapOfTensor g (T k)) ↔
      ∀ k ≤ s, IsFoulingMap (kineticEnergy g) (bundleMapOfTensor g (T k)) := by
  rw [isFoulingMap_poly_kineticEnergy_iff g T hT]
  exact forall₂_congr fun k hk ↦
    (isFoulingMap_bundleMapOfTensor_kineticEnergy_iff g (hT k hk)).symm

/-- **Corollary 4.14** (`ReebCosy.tex`, lines 936–943): for the kinetic energy `K` and symmetric
tensors `T_k ∈ 𝒯(k + 1)` (`k ≤ s`), the following are equivalent:
1. `Ψ_T = ∑_{k ≤ s} Ψ_{T_k}` is a fouling map for `K`;
2. `R_{T_k} = 0` for every `k ≤ s`;
3. `Ψ_{T_k}` is a fouling map for `K` for every `k ≤ s`. -/
theorem isFoulingMap_poly_kineticEnergy_tfae
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {s : ℕ}
    (T : (k : ℕ) → 𝒯 (k + 1)) (hT : ∀ k ≤ s, (T k).IsSymmetric) :
    List.TFAE
      [IsFoulingMap (kineticEnergy g) (∑ k ∈ Finset.range (s + 1), bundleMapOfTensor g (T k)),
       ∀ k ≤ s, foulingObstruction g (T k) = 0,
       ∀ k ≤ s, IsFoulingMap (kineticEnergy g) (bundleMapOfTensor g (T k))] := by
  tfae_have 1 ↔ 2 := isFoulingMap_poly_kineticEnergy_iff g T hT
  tfae_have 1 ↔ 3 := isFoulingMap_poly_kineticEnergy_iff_forall_isFoulingMap g T hT
  tfae_finish

omit [I.Boundaryless] in
/-- Evaluation of a polynomial fouling map `Ψ_T = ∑_{k ≤ s} Ψ_{T_k}` on a tangent vector `v`
(`ReebCosy.tex`, line 868). -/
theorem bundleMapOfTensor_poly_fiberMap_apply
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (s : ℕ)
    (T : (k : ℕ) → 𝒯 (k + 1)) (α : CotangentBundle I Q) (v : TangentSpace I α.proj) :
    (∑ k ∈ Finset.range (s + 1), bundleMapOfTensor g (T k)).fiberMap α v =
      ∑ k ∈ Finset.range (s + 1),
        ((k.factorial : ℝ)⁻¹) * T k α.proj (Fin.snoc (fun _ : Fin k ↦ α.2) (g α.proj v)) := by
  rw [BundleMapOverId.sum_fiberMap, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bundleMapOfTensor_fiberMap_apply]

end CharacterizationAndPolynomial

end Papers.arxiv_2607_17407
