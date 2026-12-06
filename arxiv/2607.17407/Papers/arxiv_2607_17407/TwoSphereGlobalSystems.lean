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

public import Papers.arxiv_2607_17407.TwoSphereGlobal

/-!
# Global Two-Sphere Degree 0–3 Polynomial Fouling Classifications

This module lifts the Section 6 local spherical-coordinate degree `0–3` classifications
(`ReebCosy.tex`, lines 1298–1435, `arXiv:2607.17407v2`) globally to `(S², gS2Global)`:

- `isFoulingMap_S2_global_deg0_iff`: degree-0 characterization `Ψ_{T₀}` is fouling iff
  `d(♭ T₀) = 0`.
- `foulingObstruction_S2_global_two_eq_zero_iff`, `isFoulingMap_S2_global_deg1_iff`,
  `pulledBackSymplecticForm_S2_global_deg1`: global degree-1 classification `T₁ = a₁ • g*` and
  `Ψ* ω = a₁ ω`.
- `foulingObstruction_S2_global_three_eq_zero_iff`, `isFoulingMap_S2_global_deg2_iff`: global
  degree-2 obstruction vanishing (`R_{T₂} = 0 ↔ T₂ = 0`).
- `globalSphereT3`, `foulingObstruction_S2_global_four_eq_zero_iff`,
  `isFoulingMap_S2_global_deg3_iff`: global degree-3 obstruction characterization
  `T₃ = (3 a₃) • Sym(g* ⊗ g*)` and polynomial fouling criterion.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Metric Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv evalVectorField_apply isClosed_mextDerivₗ)
open ContravariantTensor (isSymmetric_of_le_one)
open Geometry.Sphere
open scoped ContDiff Manifold Topology

section GlobalSphereSystems

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "𝔛S2G" =>
  Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2), (TangentSpace (𝓡 2) : S2 → Type _)⟯
local notation "Ω¹S2G" => SmoothForm (𝓡 2) S2 ℝ 1
local notation "𝒯S2G" => ContravariantTensor (𝓡 2) S2

private theorem contractFirst_zero_right {k : ℕ} (θ : Ω¹S2G) :
    contractFirst θ (0 : 𝒯S2G (k + 1)) = 0 := by
  ext q ξ; simp [contractFirst_apply]

private theorem foulingObstruction_zero_tensor {k : ℕ} :
    foulingObstruction gS2Global (0 : 𝒯S2G (k + 1)) = 0 := by
  rw [ContravariantTensor.ext_evalForms]; intro α; simp

/-- **Global degree-0 fouling characterization on `(S², gS2Global)`**:
`Ψ_{T₀}` is a fouling map for `H = K + V ∘ π` iff `R_{T₀} = 0`, iff `d(♭ T₀) = 0`. -/
theorem isFoulingMap_S2_global_deg0_iff (V : C^∞⟮𝓡 2, S2; ℝ⟯) (T₀ : 𝔛S2G) :
    IsFoulingMap (mechanicalHamiltonian gS2Global V)
        (bundleMapOfTensor gS2Global (ofVectorField T₀)) ↔
      (flatVectorField gS2Global T₀).IsClosed := by
  let Tseq : (k : ℕ) → 𝒯S2G (k + 1) := fun | 0 => ofVectorField T₀ | _ + 1 => 0
  have h1 := isFoulingMap_poly_zero_iff gS2Global Tseq V
  rw [Finset.sum_range_one] at h1
  change IsFoulingMap (mechanicalHamiltonian gS2Global V)
      (bundleMapOfTensor gS2Global (ofVectorField T₀)) ↔
    foulingObstruction gS2Global (ofVectorField T₀) = 0 at h1
  rw [h1, foulingObstruction_ofVectorField, neg_eq_zero,
    vectorObstruction_eq_zero_iff_isClosed_flat]

private theorem dualMetric_basis_bool (q : uS2) (x y : Bool) :
    dualMetric gS2 q (degreeOneEquiv (sphereBasisForm x) q)
      (degreeOneEquiv (sphereBasisForm y) q) =
    if x = y then (if x then (Real.sin q.1.1 ^ 2)⁻¹ else 1) else 0 := by
  cases x <;> cases y <;>
    simp [dualMetric_S2_apply]

/-- **Global degree-1 obstruction vanishing on `(S², gS2Global)`** (`ReebCosy.tex`, line 1314):
for any global symmetric `(2, 0)`-tensor `T₁` on `S²`, `R_{T₁} = 0 ↔ ∃ a₁ : ℝ, T₁ = a₁ • g*`. -/
theorem foulingObstruction_S2_global_two_eq_zero_iff {T₁ : 𝒯S2G 2} (hT₁ : T₁.IsSymmetric) :
    foulingObstruction gS2Global T₁ = 0 ↔ ∃ a₁ : ℝ, T₁ = a₁ • dualMetricTensor gS2Global := by
  have hsym : (pullbackTensorS2 T₁).IsSymmetric := (isSymmetric_pullbackTensorS2_iff T₁).mpr hT₁
  obtain ⟨⟨A₁, B₁, C₁⟩, hpb, huniq⟩ := exists_unique_sphereSymmTensor1 hsym
  rw [← pullbackTensorS2_eq_zero_iff, pullbackTensorS2_foulingObstruction, hpb,
    foulingObstruction_sphereSymmTensor1_eq_zero_iff]
  constructor
  · rintro ⟨a₁, rfl, rfl, rfl⟩
    refine ⟨a₁, pullbackTensorS2_injective ?_⟩
    rw [hpb, pullbackTensorS2_smul, pullbackTensorS2_dualMetricTensor]
    rw [eq_sphereSymmTensor_of_isSymmetric ((isSymmetric_dualMetricTensor gS2).smul a₁),
      sphereSymmTensor1_def]
    congr 1; ext m q
    fin_cases m <;>
      simp [evalForms_apply]
  · rintro ⟨a₁, rfl⟩
    refine ⟨a₁, ?_⟩
    have hpb' : pullbackTensorS2 (a₁ • dualMetricTensor gS2Global) =
        sphereSymmTensor1 (constSphere a₁) 0 (a₁ • invSinSq) := by
      rw [pullbackTensorS2_smul, pullbackTensorS2_dualMetricTensor,
        eq_sphereSymmTensor_of_isSymmetric ((isSymmetric_dualMetricTensor gS2).smul a₁),
        sphereSymmTensor1_def]
      congr 1; ext m q
      fin_cases m <;>
        simp [evalForms_apply]
    have hu := huniq (constSphere a₁, 0, a₁ • invSinSq) hpb'
    exact ⟨congrArg Prod.fst hu |>.symm, congrArg (fun p ↦ p.2.1) hu |>.symm,
      congrArg (fun p ↦ p.2.2) hu |>.symm⟩

private theorem flatTensorOne_contractFirst_dualMetricTensor (θ : Ω¹S2G) (a₁ : ℝ) :
    flatTensorOne gS2Global (contractFirst θ (a₁ • dualMetricTensor gS2Global)) = a₁ • θ := by
  apply SmoothForm.degreeOneEquiv.injective; ext x v
  have h1 (α β : TangentSpace (𝓡 2) x →L[ℝ] ℝ) :
      Fin.cons (α := fun _ ↦ TangentSpace (𝓡 2) x →L[ℝ] ℝ) α ![β] 1 = β := by
    simp only [← Fin.succ_zero_eq_one, Fin.cons_succ, Matrix.cons_val_zero]
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, flatTensorOne_apply, contractFirst_smul_right,
    ContravariantTensor.smul_apply, smul_apply, smul_eq_mul, contractFirst_apply,
    dualMetricTensor_apply, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, smul_apply,
    smul_eq_mul, Fin.cons_zero, h1, dualMetric_symm, dualMetric_def,
    (gS2Global.isInvertible x).inverse_apply_self]

/-- **Automatic closedness of `♭(i_{dV}(a₁ g*))`** on `S²` (`ReebCosy.tex`, line 1317). -/
theorem isClosed_flat_contractFirst_dualMetricTensor (V : C^∞⟮𝓡 2, S2; ℝ⟯) (a₁ : ℝ) :
    (flatTensorOne gS2Global
      (contractFirst (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction V))
        (a₁ • dualMetricTensor gS2Global))).IsClosed := by
  rw [flatTensorOne_contractFirst_dualMetricTensor
    (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction V)) a₁]
  exact (isClosed_mextDerivₗ (SmoothForm.ofFunction V)).smul a₁

/-- **Global degree-1 fouling characterization on `(S², gS2Global)`** (`ReebCosy.tex`,
line 1321): `Ψ_{T₀} + Ψ_{T₁}` is a fouling map for `H = K + V ∘ π` iff `d(♭ T₀) = 0` and
`∃ a₁ : ℝ, T₁ = a₁ • g*`. -/
theorem isFoulingMap_S2_global_deg1_iff (V : C^∞⟮𝓡 2, S2; ℝ⟯) (T₀ : 𝔛S2G)
    {T₁ : 𝒯S2G 2} (hT₁ : T₁.IsSymmetric) :
    IsFoulingMap (mechanicalHamiltonian gS2Global V)
        (bundleMapOfTensor gS2Global (ofVectorField T₀) +
          bundleMapOfTensor gS2Global T₁) ↔
      (flatVectorField gS2Global T₀).IsClosed ∧
        ∃ a₁ : ℝ, T₁ = a₁ • dualMetricTensor gS2Global := by
  let Tseq : (k : ℕ) → 𝒯S2G (k + 1) := fun
    | 0 => ofVectorField T₀
    | 1 => T₁
    | _ + 2 => 0
  have hTseq : ∀ k ≤ 1, (Tseq k).IsSymmetric := fun k hk ↦ by
    interval_cases k
    · exact isSymmetric_of_le_one (by decide) _
    · exact hT₁
  have hpoly := isFoulingMap_poly_iff gS2Global (s := 1) le_rfl Tseq hTseq V
  have hsum : ∑ k ∈ Finset.range 2, bundleMapOfTensor gS2Global (Tseq k) =
      bundleMapOfTensor gS2Global (ofVectorField T₀) +
        bundleMapOfTensor gS2Global T₁ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum] at hpoly
  rw [hpoly]
  constructor
  · rintro ⟨_, ⟨hR1, hR0⟩, _⟩
    refine ⟨?_, (foulingObstruction_S2_global_two_eq_zero_iff hT₁).mp hR1⟩
    change foulingObstruction gS2Global (ofVectorField T₀) = 0 at hR0
    rwa [foulingObstruction_ofVectorField, neg_eq_zero,
      vectorObstruction_eq_zero_iff_isClosed_flat] at hR0
  · rintro ⟨hclosed, ⟨a₁, rfl⟩⟩
    refine ⟨fun k hk ↦ by omega, ⟨?_, ?_⟩,
      isClosed_flat_contractFirst_dualMetricTensor V a₁⟩
    · exact (foulingObstruction_S2_global_two_eq_zero_iff
        ((isSymmetric_dualMetricTensor gS2Global).smul a₁)).mpr ⟨a₁, rfl⟩
    · change foulingObstruction gS2Global (ofVectorField T₀) = 0
      rw [foulingObstruction_ofVectorField, neg_eq_zero,
        vectorObstruction_eq_zero_iff_isClosed_flat]
      exact hclosed

/-- **Global degree-1 pullback symplectic identity** (`ReebCosy.tex`, line 1325):
`(Ψ_{T₀} + Ψ_{a₁ g*})^* ω = a₁ ω` on `T* S²` whenever `d(♭ T₀) = 0`. -/
theorem pulledBackSymplecticForm_S2_global_deg1 {T₀ : 𝔛S2G} (a₁ : ℝ)
    (h0 : (flatVectorField gS2Global T₀).IsClosed) :
    pulledBackSymplecticForm
        (bundleMapOfTensor gS2Global (ofVectorField T₀) +
          bundleMapOfTensor gS2Global (a₁ • dualMetricTensor gS2Global)) =
      a₁ • CotangentBundle.symplecticForm (𝓡 2) S2 := by
  have hω₀ := (isClosed_flat_pulledBackSymplecticForm_eq_zero gS2Global h0).1
  rw [pulledBackSymplecticForm_add, hω₀, zero_add, bundleMapOfTensor_smul,
    bundleMapOfTensor_dualMetricTensor, pulledBackSymplecticForm_smul,
    pulledBackSymplecticForm_idMap]

/-- **Global degree-2 obstruction vanishing on `(S², gS2Global)`** (`ReebCosy.tex`, line 1363):
any global symmetric `(3, 0)`-tensor `T₂` on `S²` with `R_{T₂} = 0` vanishes identically. -/
theorem foulingObstruction_S2_global_three_eq_zero_iff {T₂ : 𝒯S2G 3} (hT₂ : T₂.IsSymmetric) :
    foulingObstruction gS2Global T₂ = 0 ↔ T₂ = 0 := by
  have hsym : (pullbackTensorS2 T₂).IsSymmetric := (isSymmetric_pullbackTensorS2_iff T₂).mpr hT₂
  rw [← pullbackTensorS2_eq_zero_iff, pullbackTensorS2_foulingObstruction,
    foulingObstruction_S2_three_eq_zero_iff hsym, pullbackTensorS2_eq_zero_iff]

/-- **Global degree-2 fouling characterization on `(S², gS2Global)`** (`ReebCosy.tex`,
line 1363): `Ψ_{T₀} + Ψ_{T₁} + Ψ_{T₂}` is a fouling map for `H = K + V ∘ π` iff
`d(♭ T₀) = 0`, `∃ a₁ : ℝ, T₁ = a₁ • g*`, and `T₂ = 0`. -/
theorem isFoulingMap_S2_global_deg2_iff (V : C^∞⟮𝓡 2, S2; ℝ⟯) (T₀ : 𝔛S2G)
    {T₁ : 𝒯S2G 2} {T₂ : 𝒯S2G 3} (hT₁ : T₁.IsSymmetric) (hT₂ : T₂.IsSymmetric) :
    IsFoulingMap (mechanicalHamiltonian gS2Global V)
        (bundleMapOfTensor gS2Global (ofVectorField T₀) +
          bundleMapOfTensor gS2Global T₁ +
          bundleMapOfTensor gS2Global T₂) ↔
      (flatVectorField gS2Global T₀).IsClosed ∧
        (∃ a₁ : ℝ, T₁ = a₁ • dualMetricTensor gS2Global) ∧ T₂ = 0 := by
  let Tseq : (k : ℕ) → 𝒯S2G (k + 1) := fun
    | 0 => ofVectorField T₀
    | 1 => T₁
    | 2 => T₂
    | _ + 3 => 0
  have hTseq : ∀ k ≤ 2, (Tseq k).IsSymmetric := fun k hk ↦ by
    interval_cases k
    · exact isSymmetric_of_le_one (by decide) _
    · exact hT₁
    · exact hT₂
  have hpoly := isFoulingMap_poly_iff gS2Global (s := 2) (by decide) Tseq hTseq V
  have hsum : ∑ k ∈ Finset.range 3, bundleMapOfTensor gS2Global (Tseq k) =
      bundleMapOfTensor gS2Global (ofVectorField T₀) +
        bundleMapOfTensor gS2Global T₁ +
        bundleMapOfTensor gS2Global T₂ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum] at hpoly
  rw [hpoly]
  constructor
  · rintro ⟨hrec, ⟨hR2, hR1⟩, _⟩
    have hT₂_zero : T₂ = 0 := (foulingObstruction_S2_global_three_eq_zero_iff hT₂).mp hR2
    have ha₁ := (foulingObstruction_S2_global_two_eq_zero_iff hT₁).mp hR1
    have hR0 : foulingObstruction gS2Global (ofVectorField T₀) = 0 := by
      have h0 := hrec 0 (by decide)
      simpa [Tseq, hT₂_zero, contractFirst_zero_right] using h0
    refine ⟨?_, ha₁, hT₂_zero⟩
    rwa [foulingObstruction_ofVectorField, neg_eq_zero,
      vectorObstruction_eq_zero_iff_isClosed_flat] at hR0
  · rintro ⟨hclosed, ⟨a₁, rfl⟩, rfl⟩
    refine ⟨fun k hk ↦ ?_, ⟨?_, ?_⟩, isClosed_flat_contractFirst_dualMetricTensor V a₁⟩
    · have hk0 : k = 0 := by omega
      subst hk0
      change foulingObstruction gS2Global (ofVectorField T₀) =
        contractFirst (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction V)) 0
      rw [contractFirst_zero_right, foulingObstruction_ofVectorField, neg_eq_zero,
        vectorObstruction_eq_zero_iff_isClosed_flat]
      exact hclosed
    · exact foulingObstruction_zero_tensor
    · exact (foulingObstruction_S2_global_two_eq_zero_iff
        ((isSymmetric_dualMetricTensor gS2Global).smul a₁)).mpr ⟨a₁, rfl⟩

/-- Canonical global degree-3 symmetric `(4, 0)`-tensor solution `globalSphereT3 a₃ =
(3 a₃) • Sym(g* ⊗ g*)` on `(S², gS2Global)` (Eq. (6.12), `ReebCosy.tex`,
lines 1408–1414). -/
def globalSphereT3 (a₃ : ℝ) : 𝒯S2G 4 :=
  (3 * a₃) • symmetrize (tensorProdTwo (dualMetricTensor gS2Global) (dualMetricTensor gS2Global))

theorem isSymmetric_globalSphereT3 (a₃ : ℝ) : (globalSphereT3 a₃).IsSymmetric :=
  (isSymmetric_symmetrize _).smul (3 * a₃)

private def mkPerm4Half (same : Bool) (b₀ b₁ : Bool) : Equiv.Perm (Fin 4) where
  toFun := ![if same then (if b₀ then 0 else 1) else (if b₀ then 2 else 3),
    if same then (if b₀ then 1 else 0) else (if b₀ then 3 else 2),
    if same then (if b₁ then 2 else 3) else (if b₁ then 0 else 1),
    if same then (if b₁ then 3 else 2) else (if b₁ then 1 else 0)]
  invFun := ![if same then (if b₀ then 0 else 1) else (if b₁ then 2 else 3),
    if same then (if b₀ then 1 else 0) else (if b₁ then 3 else 2),
    if same then (if b₁ then 2 else 3) else (if b₀ then 0 else 1),
    if same then (if b₁ then 3 else 2) else (if b₀ then 1 else 0)]
  left_inv i := by cases same <;> cases b₀ <;> cases b₁ <;> fin_cases i <;> rfl
  right_inv i := by cases same <;> cases b₀ <;> cases b₁ <;> fin_cases i <;> rfl

private theorem card_perm_four_split_half :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      decide ((σ 0).val < 2) = decide ((σ 1).val < 2)).card = 8 := by
  have heq : Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
        decide ((σ 0).val < 2) = decide ((σ 1).val < 2)) =
      Finset.image (fun p : Bool × Bool × Bool ↦ mkPerm4Half p.1 p.2.1 p.2.2) Finset.univ := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have hne (i j : Fin 4) (hij : i ≠ j) : (σ i).val ≠ (σ j).val :=
        fun h ↦ hij (σ.injective (Fin.ext h))
      have hv01 := hne 0 1 (by decide)
      have hv23 := hne 2 3 (by decide)
      have hv02 := hne 0 2 (by decide)
      have hv03 := hne 0 3 (by decide)
      have hv12 := hne 1 2 (by decide)
      have hv13 := hne 1 3 (by decide)
      by_cases hs : (σ 0).val < 2
      · have hs1 : (σ 1).val < 2 := by simpa [hs] using h.symm
        have hs2 : ¬((σ 2).val < 2) := by omega
        have hs3 : ¬((σ 3).val < 2) := by omega
        refine ⟨(true, decide ((σ 0).val = 0), decide ((σ 2).val = 2)), ?_⟩
        ext i
        by_cases h0 : (σ 0).val = 0 <;> by_cases h2 : (σ 2).val = 2 <;>
          simp only [h0, h2, decide_true, decide_false]
        all_goals
          match i with
          | 0 | 1 | 2 | 3 => dsimp [mkPerm4Half]; omega
      · have hs1 : ¬((σ 1).val < 2) := by simpa [hs] using h.symm
        have hs2 : (σ 2).val < 2 := by omega
        have hs3 : (σ 3).val < 2 := by omega
        refine ⟨(false, decide ((σ 0).val = 2), decide ((σ 2).val = 0)), ?_⟩
        ext i
        by_cases h0 : (σ 0).val = 2 <;> by_cases h2 : (σ 2).val = 0 <;>
          simp only [h0, h2, decide_true, decide_false]
        all_goals
          match i with
          | 0 | 1 | 2 | 3 => dsimp [mkPerm4Half]; omega
    · rintro ⟨⟨same, b₀, b₁⟩, rfl⟩
      cases same <;> cases b₀ <;> cases b₁ <;> rfl
  rw [heq, Finset.card_image_of_injective _ (fun ⟨s₁, a₁, b₁⟩ ⟨s₂, a₂, b₂⟩ h ↦ by
    have h0 := congrArg (fun τ : Equiv.Perm (Fin 4) ↦ τ 0) h
    have h2 := congrArg (fun τ : Equiv.Perm (Fin 4) ↦ τ 2) h
    cases s₁ <;> cases s₂ <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      simp_all [mkPerm4Half])]
  simp

@[simp] theorem pullbackTensorS2_globalSphereT3 (a₃ : ℝ) :
    pullbackTensorS2 (globalSphereT3 a₃) = sphereT3 a₃ := by
  rw [globalSphereT3, pullbackTensorS2_smul, pullbackTensorS2_symmetrize,
    pullbackTensorS2_tensorProdTwo, pullbackTensorS2_dualMetricTensor]
  have hsym : ((3 * a₃) • symmetrize (tensorProdTwo (dualMetricTensor gS2)
      (dualMetricTensor gS2))).IsSymmetric := (isSymmetric_symmetrize _).smul _
  rw [eq_sphereSymmTensor_of_isSymmetric hsym, sphereT3_def, sphereSymmTensor3_def]
  congr 1; ext m q
  have hdm (x y : Bool) :
      dualMetric gS2 q (degreeOneEquiv (sphereBasisForm x) q)
        (degreeOneEquiv (sphereBasisForm y) q) =
      if x = y then (if x then (Real.sin q.1.1 ^ 2)⁻¹ else 1) else 0 :=
    dualMetric_basis_bool q x y
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, constSphere_apply,
      evalForms_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, evalForms_apply]
    have hconst : (fun j : Fin 4 ↦ degreeOneEquiv (sphereBasisForm (decide (j.val < 0))) q) =
        fun _ ↦ degreeOneEquiv dθ q := funext fun _ ↦ by simp [sphereBasisForm_false]
    rw [hconst, symmetrize_apply_const]
    have h0 : tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2) q
        (fun _ ↦ degreeOneEquiv dθ q) = 1 := by
      have he := evalForms_tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2)
        (fun _ ↦ dθ)
      have heq := congrFun (congrArg DFunLike.coe he) q
      simp only [evalForms_apply, ContMDiffMap.coe_mul, Pi.mul_apply, dualMetricTensor_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      have hθ := hdm false false
      simp only [sphereBasisForm_false, ↓reduceIte, Bool.false_eq_true] at hθ
      rw [heq, hθ, mul_one]
    rw [h0, mul_one]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      ContMDiffMap.coe_zero, Pi.zero_apply, evalForms_smul, ContMDiffMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, evalForms_apply, symmetrize_apply]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have he := evalForms_tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2)
      (fun i ↦ sphereBasisForm (decide ((σ i).val < 1)))
    have heq := congrFun (congrArg DFunLike.coe he) q
    simp only [evalForms_apply, ContMDiffMap.coe_mul, Pi.mul_apply, dualMetricTensor_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hdm] at heq
    change (tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2) q
        (fun i ↦ degreeOneEquiv (sphereBasisForm (decide ((σ i).val < 1))) q)) = 0
    rw [heq]
    have hne : decide ((σ 0).val < 1) ≠ decide ((σ 1).val < 1) ∨
        decide ((σ 2).val < 1) ≠ decide ((σ 3).val < 1) := by
      obtain ⟨k, hk⟩ := σ.surjective 0
      have hval : ∀ i : Fin 4, i ≠ k → ¬((σ i).val < 1) := fun i hi hlt ↦
        hi (σ.injective (hk.symm ▸ Fin.ext (by omega)))
      have hkv : decide ((σ k).val < 1) = true := decide_eq_true (by rw [hk]; decide)
      match k with
      | 0 => exact Or.inl (by rw [hkv, decide_eq_false (hval 1 (by decide))]; decide)
      | 1 => exact Or.inl (by rw [decide_eq_false (hval 0 (by decide)), hkv]; decide)
      | 2 => exact Or.inr (by rw [hkv, decide_eq_false (hval 3 (by decide))]; decide)
      | 3 => exact Or.inr (by rw [decide_eq_false (hval 2 (by decide)), hkv]; decide)
    rcases hne with h01 | h23
    · simp only [h01, ↓reduceIte, zero_mul]
    · simp only [h23, ↓reduceIte, mul_zero]
  · have hrhs : (![constSphere (3 * a₃), 0, a₃ • invSinSq, 0, (3 * a₃) • invSinSqSq]
        ⟨2, by decide⟩) q = a₃ * (Real.sin q.1.1 ^ 2)⁻¹ := by
      simp [invSinSq_apply]
    rw [hrhs]
    simp only [evalForms_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      evalForms_apply, symmetrize_apply]
    have hcount : ∑ σ : Equiv.Perm (Fin 4),
        tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2) q
          (fun i ↦ degreeOneEquiv (sphereBasisForm (decide ((σ i).val < 2))) q) =
        8 * (Real.sin q.1.1 ^ 2)⁻¹ := by
      have hterm (σ : Equiv.Perm (Fin 4)) :
          tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2) q
            (fun i ↦ degreeOneEquiv (sphereBasisForm (decide ((σ i).val < 2))) q) =
          (if decide ((σ 0).val < 2) = decide ((σ 1).val < 2) then (1 : ℝ) else 0) *
            (Real.sin q.1.1 ^ 2)⁻¹ := by
        have he := evalForms_tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2)
          (fun i ↦ sphereBasisForm (decide ((σ i).val < 2)))
        have heq := congrFun (congrArg DFunLike.coe he) q
        simp only [evalForms_apply, ContMDiffMap.coe_mul, Pi.mul_apply, dualMetricTensor_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hdm] at heq
        change _ = (if decide ((σ 0).val < 2) = decide ((σ 1).val < 2) then (1 : ℝ) else 0) *
          (Real.sin q.1.1 ^ 2)⁻¹
        rw [heq]
        by_cases h01 : decide ((σ 0).val < 2) = decide ((σ 1).val < 2)
        · have hcard : (∑ i : Fin 4, if (σ i).val < 2 then (1 : ℕ) else 0) = 2 := by
            have heqf : (Finset.univ.filter fun j : Fin 4 ↦ (σ j).val < 2) =
                (Finset.univ.filter fun j : Fin 4 ↦ j.val < 2).map σ.symm.toEmbedding := by
              ext j; simp
            rw [← Finset.card_filter, heqf, Finset.card_map]; decide
          rw [Fin.sum_univ_four] at hcard
          cases hb0 : decide ((σ 0).val < 2)
          · have hb1 : decide ((σ 1).val < 2) = false := hb0 ▸ h01.symm
            have h0f : ¬((σ 0).val < 2) := of_decide_eq_false hb0
            have h1f : ¬((σ 1).val < 2) := of_decide_eq_false hb1
            have h23 : (σ 2).val < 2 ∧ (σ 3).val < 2 := by
              simp only [h0f, h1f, ↓reduceIte, zero_add] at hcard
              split_ifs at hcard <;> omega
            have hb2 : decide ((σ 2).val < 2) = true := decide_eq_true h23.1
            have hb3 : decide ((σ 3).val < 2) = true := decide_eq_true h23.2
            rw [hb1, hb2, hb3]
            simp
          · have hb1 : decide ((σ 1).val < 2) = true := hb0 ▸ h01.symm
            have h0t : (σ 0).val < 2 := of_decide_eq_true hb0
            have h1t : (σ 1).val < 2 := of_decide_eq_true hb1
            have h23 : ¬((σ 2).val < 2) ∧ ¬((σ 3).val < 2) := by
              simp only [h0t, h1t, ↓reduceIte] at hcard
              split_ifs at hcard <;> omega
            have hb2 : decide ((σ 2).val < 2) = false := decide_eq_false h23.1
            have hb3 : decide ((σ 3).val < 2) = false := decide_eq_false h23.2
            rw [hb1, hb2, hb3]
            simp
        · simp only [h01, ↓reduceIte, zero_mul]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      have hnat := congrArg (Nat.cast (R := ℝ)) card_perm_four_split_half
      rw [Finset.card_filter, Nat.cast_sum] at hnat
      simpa only [apply_ite (Nat.cast (R := ℝ)), Nat.cast_one, Nat.cast_zero,
        Nat.cast_ofNat] using hnat
    change 3 * a₃ * ((↑(Nat.factorial 4))⁻¹ *
        ∑ σ : Equiv.Perm (Fin 4), tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2) q
          (fun i ↦ degreeOneEquiv (sphereBasisForm (decide ((σ i).val < 2))) q)) =
      a₃ * (Real.sin q.1.1 ^ 2)⁻¹
    rw [hcount]
    norm_num [Nat.factorial]; ring
  · have hrhs : (![constSphere (3 * a₃), 0, a₃ • invSinSq, 0, (3 * a₃) • invSinSqSq]
        ⟨3, by decide⟩) q = 0 := by
      simp
    rw [hrhs]
    simp only [evalForms_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      evalForms_apply, symmetrize_apply]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have he := evalForms_tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2)
      (fun i ↦ sphereBasisForm (decide ((σ i).val < 3)))
    have heq := congrFun (congrArg DFunLike.coe he) q
    simp only [evalForms_apply, ContMDiffMap.coe_mul, Pi.mul_apply, dualMetricTensor_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hdm] at heq
    change (tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2) q
        (fun i ↦ degreeOneEquiv (sphereBasisForm (decide ((σ i).val < 3))) q)) = 0
    rw [heq]
    have hne : decide ((σ 0).val < 3) ≠ decide ((σ 1).val < 3) ∨
        decide ((σ 2).val < 3) ≠ decide ((σ 3).val < 3) := by
      obtain ⟨k, hk⟩ := σ.surjective 3
      have hval : ∀ i : Fin 4, i ≠ k → (σ i).val < 3 := fun i hi ↦
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ i).2)
          (fun h3 ↦ hi (σ.injective (hk.symm ▸ Fin.ext h3)))
      have hkv : decide ((σ k).val < 3) = false := decide_eq_false (by rw [hk]; decide)
      match k with
      | 0 => exact Or.inl (by rw [hkv, decide_eq_true (hval 1 (by decide))]; decide)
      | 1 => exact Or.inl (by rw [decide_eq_true (hval 0 (by decide)), hkv]; decide)
      | 2 => exact Or.inr (by rw [hkv, decide_eq_true (hval 3 (by decide))]; decide)
      | 3 => exact Or.inr (by rw [decide_eq_true (hval 2 (by decide)), hkv]; decide)
    rcases hne with h01 | h23
    · simp only [h01, ↓reduceIte, zero_mul]
    · simp only [h23, ↓reduceIte, mul_zero]
  · have hrhs : (![constSphere (3 * a₃), 0, a₃ • invSinSq, 0, (3 * a₃) • invSinSqSq]
        ⟨4, by decide⟩) q = (3 * a₃) * (Real.sin q.1.1 ^ 4)⁻¹ := by
      simp [invSinSqSq_apply]
    rw [hrhs]
    simp only [evalForms_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, evalForms_apply]
    have hconst : (fun j : Fin 4 ↦ degreeOneEquiv (sphereBasisForm (decide (j.val < 4))) q) =
        fun _ ↦ degreeOneEquiv dφ q := funext fun j ↦ by simp [sphereBasisForm_true]
    rw [hconst, symmetrize_apply_const]
    have h0 : tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2) q
        (fun _ ↦ degreeOneEquiv dφ q) = (Real.sin q.1.1 ^ 2)⁻¹ * (Real.sin q.1.1 ^ 2)⁻¹ := by
      have he := evalForms_tensorProdTwo (dualMetricTensor gS2) (dualMetricTensor gS2)
        (fun _ ↦ dφ)
      have heq := congrFun (congrArg DFunLike.coe he) q
      simp only [evalForms_apply, ContMDiffMap.coe_mul, Pi.mul_apply, dualMetricTensor_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      have hφ := hdm true true
      simp only [sphereBasisForm_true, ↓reduceIte] at hφ
      rw [heq, hφ]
    rw [h0, show Real.sin q.1.1 ^ 4 = Real.sin q.1.1 ^ 2 * Real.sin q.1.1 ^ 2 from by ring,
      mul_inv]

/-- **Global degree-3 obstruction characterization on `(S², gS2Global)`** (Eq. (6.12),
`ReebCosy.tex`, line 1408): for any global symmetric `(4, 0)`-tensor `T₃` on `S²`,
`R_{T₃} = 0 ↔ ∃ a₃ : ℝ, T₃ = globalSphereT3 a₃`. -/
theorem foulingObstruction_S2_global_four_eq_zero_iff {T₃ : 𝒯S2G 4} (hT₃ : T₃.IsSymmetric) :
    foulingObstruction gS2Global T₃ = 0 ↔ ∃ a₃ : ℝ, T₃ = globalSphereT3 a₃ := by
  have hsym : (pullbackTensorS2 T₃).IsSymmetric := (isSymmetric_pullbackTensorS2_iff T₃).mpr hT₃
  rw [← pullbackTensorS2_eq_zero_iff, pullbackTensorS2_foulingObstruction,
    foulingObstruction_S2_four_eq_zero_iff hsym]
  constructor
  · rintro ⟨a₃, ha₃⟩
    refine ⟨a₃, pullbackTensorS2_injective ?_⟩
    rw [ha₃, pullbackTensorS2_globalSphereT3]
  · rintro ⟨a₃, rfl⟩
    exact ⟨a₃, pullbackTensorS2_globalSphereT3 a₃⟩

/-- **Global degree-3 polynomial fouling characterization on `(S², gS2Global)`** (`ReebCosy.tex`,
line 1434): `Ψ_{T₀} + Ψ_{T₁} + Ψ_{T₂} + Ψ_{T₃}` is a fouling map for `H = K + V ∘ π` iff
`d(♭ T₀) = 0`, `T₂ = 0`, `∃ a₃ : ℝ, T₃ = globalSphereT3 a₃ ∧ R_{T₁} = i_{dV}(globalSphereT3 a₃)`,
and `d(♭(i_{dV} T₁)) = 0`. -/
theorem isFoulingMap_S2_global_deg3_iff (V : C^∞⟮𝓡 2, S2; ℝ⟯) (T₀ : 𝔛S2G)
    {T₁ : 𝒯S2G 2} {T₂ : 𝒯S2G 3} {T₃ : 𝒯S2G 4}
    (hT₁ : T₁.IsSymmetric) (hT₂ : T₂.IsSymmetric) (hT₃ : T₃.IsSymmetric) :
    IsFoulingMap (mechanicalHamiltonian gS2Global V)
        (bundleMapOfTensor gS2Global (ofVectorField T₀) +
          bundleMapOfTensor gS2Global T₁ +
          bundleMapOfTensor gS2Global T₂ +
          bundleMapOfTensor gS2Global T₃) ↔
      (flatVectorField gS2Global T₀).IsClosed ∧
        T₂ = 0 ∧
        (∃ a₃ : ℝ, T₃ = globalSphereT3 a₃ ∧
          foulingObstruction gS2Global T₁ =
            contractFirst (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction V))
              (globalSphereT3 a₃)) ∧
        (flatTensorOne gS2Global
          (contractFirst (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction V)) T₁)).IsClosed := by
  let Tseq : (k : ℕ) → 𝒯S2G (k + 1) := fun
    | 0 => ofVectorField T₀
    | 1 => T₁
    | 2 => T₂
    | 3 => T₃
    | _ + 4 => 0
  have hTseq : ∀ k ≤ 3, (Tseq k).IsSymmetric := fun k hk ↦ by
    interval_cases k
    · exact isSymmetric_of_le_one (by decide) _
    · exact hT₁
    · exact hT₂
    · exact hT₃
  have hpoly := isFoulingMap_poly_iff gS2Global (s := 3) (by decide) Tseq hTseq V
  have hsum : ∑ k ∈ Finset.range 4, bundleMapOfTensor gS2Global (Tseq k) =
      bundleMapOfTensor gS2Global (ofVectorField T₀) +
        bundleMapOfTensor gS2Global T₁ +
        bundleMapOfTensor gS2Global T₂ +
        bundleMapOfTensor gS2Global T₃ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  rw [hsum] at hpoly
  rw [hpoly]
  constructor
  · rintro ⟨hrec, ⟨hR3, hR2⟩, hcl⟩
    have hT₂_zero : T₂ = 0 := (foulingObstruction_S2_global_three_eq_zero_iff hT₂).mp hR2
    obtain ⟨a₃, ha₃⟩ := (foulingObstruction_S2_global_four_eq_zero_iff hT₃).mp hR3
    have hR0 : foulingObstruction gS2Global (ofVectorField T₀) = 0 := by
      have h0 := hrec 0 (by decide)
      simpa [Tseq, hT₂_zero, contractFirst_zero_right] using h0
    have hR1 : foulingObstruction gS2Global T₁ =
        contractFirst (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction V)) (globalSphereT3 a₃) := by
      have h1 := hrec 1 (by decide)
      simpa [Tseq, ha₃] using h1
    refine ⟨?_, hT₂_zero, ⟨a₃, ha₃, hR1⟩, hcl⟩
    rwa [foulingObstruction_ofVectorField, neg_eq_zero,
      vectorObstruction_eq_zero_iff_isClosed_flat] at hR0
  · rintro ⟨hclosed, rfl, ⟨a₃, rfl, hR1⟩, hcl⟩
    refine ⟨fun k hk ↦ ?_, ⟨?_, ?_⟩, hcl⟩
    · have hk1 : k ≤ 1 := by omega
      interval_cases k
      · change foulingObstruction gS2Global (ofVectorField T₀) =
          contractFirst (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction V)) 0
        rw [contractFirst_zero_right, foulingObstruction_ofVectorField, neg_eq_zero,
          vectorObstruction_eq_zero_iff_isClosed_flat]
        exact hclosed
      · simpa [Tseq] using hR1
    · exact (foulingObstruction_S2_global_four_eq_zero_iff
        (isSymmetric_globalSphereT3 a₃)).mpr ⟨a₃, rfl⟩
    · exact foulingObstruction_zero_tensor

end GlobalSphereSystems

end Papers.arxiv_2607_17407
