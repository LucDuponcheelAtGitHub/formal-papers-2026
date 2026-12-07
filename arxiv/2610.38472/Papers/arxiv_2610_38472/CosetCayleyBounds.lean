module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_38472.SpectralGraphBounds

/-!
# Coset-Difference Matrix Spectrum and Cayley Clique–Coclique Bounds

This module formalizes the subgroup coset-difference spectral bound and the Cayley clique–coclique
bound used in Sections 4.2–4.3 of `arXiv:2610.38472v3`:

1. **Coset-difference weights**: for nested subgroups `H ≤ T` of a finite group
   `G`, `cosetDiffWeight T H` takes value `|H|⁻¹` on `T \ H` and `0` elsewhere; `groupDiffMatrix
   (cosetDiffWeight T H)` has column/row sum `|T| / |H| - 1` and real spectrum `{|T| / |H| - 1, 0,
   -1}` (contained in `[-1, +∞)`).
2. **Cayley clique–coclique bound**: in any Cayley graph `SimpleGraph.mulCayley D`
   on a finite group `G`, an independent set `S` and a clique `C` satisfy `|S| * |C| ≤ |G|`.

## Main declarations

* `Papers.arxiv_2610_38472.cosetDiffWeight`
* `Papers.arxiv_2610_38472.isSymmGroupWeight_cosetDiffWeight`
* `Papers.arxiv_2610_38472.sum_cosetDiffWeight`
* `Papers.arxiv_2610_38472.spectrum_real_groupDiffMatrix_cosetDiffWeight_subset`
* `Papers.arxiv_2610_38472.spectrum_real_groupDiffMatrix_cosetDiffWeight_subset_Ici`
* `Papers.arxiv_2610_38472.spectrum_real_groupDiffMatrix_cosetDiffWeight`
* `Papers.arxiv_2610_38472.card_mul_card_le_of_isIndepSet_of_isClique_mulCayley`
* `Papers.arxiv_2610_38472.ncard_mul_ncard_le_of_isIndepSet_of_isClique_mulCayley`

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 4.2: `cosetDiffWeight`, `sum_cosetDiffWeight`,
  `spectrum_real_groupDiffMatrix_cosetDiffWeight_subset`,
  `spectrum_real_groupDiffMatrix_cosetDiffWeight`.
* Section 4.3: `card_mul_card_le_of_isIndepSet_of_isClique_mulCayley`,
  `ncard_mul_ncard_le_of_isIndepSet_of_isClique_mulCayley`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_38472

open scoped Finset Matrix

/-! ### 1. Coset-Difference Matrix and Its Spectrum -/

section CosetDiffWeight

variable {G : Type*} [Group G]

/-- Normalized coset-difference weight on a group `G` equal to `(Nat.card H : ℝ)⁻¹` on `T \ H` and
`0` elsewhere, for subgroups `T, H : Subgroup G`. -/
noncomputable def cosetDiffWeight (T H : Subgroup G) : G → ℝ :=
  fun g ↦ @ite _ (g ∈ (T : Set G) ∧ g ∉ (H : Set G)) (Classical.propDecidable _)
    (Nat.card H : ℝ)⁻¹ 0

/-- Definitional expansion of `cosetDiffWeight`. -/
theorem cosetDiffWeight_def (T H : Subgroup G) :
    cosetDiffWeight T H =
      fun g ↦ @ite _ (g ∈ (T : Set G) ∧ g ∉ (H : Set G)) (Classical.propDecidable _)
        (Nat.card H : ℝ)⁻¹ 0 := by
  funext g; rw [cosetDiffWeight.eq_def]

/-- Evaluation of `cosetDiffWeight T H` on `T \ H`. -/
theorem cosetDiffWeight_apply_of_mem {T H : Subgroup G} {g : G} (hT : g ∈ T) (hH : g ∉ H) :
    cosetDiffWeight T H g = (Nat.card H : ℝ)⁻¹ := by
  rw [cosetDiffWeight_def]
  exact ite_eq_left ⟨hT, hH⟩

/-- Evaluation of `cosetDiffWeight T H` outside `T`. -/
theorem cosetDiffWeight_apply_of_not_mem_left {T H : Subgroup G} {g : G} (hT : g ∉ T) :
    cosetDiffWeight T H g = 0 := by
  rw [cosetDiffWeight_def]
  exact ite_eq_right fun h ↦ hT h.1

/-- Evaluation of `cosetDiffWeight T H` on `H`. -/
theorem cosetDiffWeight_apply_of_mem_right {T H : Subgroup G} {g : G} (hH : g ∈ H) :
    cosetDiffWeight T H g = 0 := by
  rw [cosetDiffWeight_def]
  exact ite_eq_right fun h ↦ h.2 hH

/-- `cosetDiffWeight T H` vanishes at `1`. -/
@[simp, grind =]
theorem cosetDiffWeight_one (T H : Subgroup G) : cosetDiffWeight T H 1 = 0 :=
  cosetDiffWeight_apply_of_mem_right H.one_mem

/-- `cosetDiffWeight T H` is symmetric under group inversion. -/
theorem isSymmGroupWeight_cosetDiffWeight (T H : Subgroup G) :
    IsSymmGroupWeight (cosetDiffWeight T H) := by
  rw [isSymmGroupWeight_iff]
  intro g
  by_cases hT : g ∈ T
  · by_cases hH : g ∈ H
    · rw [cosetDiffWeight_apply_of_mem_right (inv_mem hH), cosetDiffWeight_apply_of_mem_right hH]
    · rw [cosetDiffWeight_apply_of_mem (inv_mem hT) (fun h ↦ hH (inv_mem_iff.mp h)),
        cosetDiffWeight_apply_of_mem hT hH]
  · rw [cosetDiffWeight_apply_of_not_mem_left (fun h ↦ hT (inv_mem_iff.mp h)),
      cosetDiffWeight_apply_of_not_mem_left hT]

/-- Every element in the support of `cosetDiffWeight T H` belongs to `T` and not to `H`. -/
theorem mem_and_not_mem_of_cosetDiffWeight_ne_zero {T H : Subgroup G} {g : G}
    (hg : cosetDiffWeight T H g ≠ 0) : g ∈ T ∧ g ∉ H := by
  by_contra h
  push Not at h
  by_cases hT : g ∈ T
  · exact hg (cosetDiffWeight_apply_of_mem_right (h hT))
  · exact hg (cosetDiffWeight_apply_of_not_mem_left hT)

private lemma card_dvd_of_le_subgroup {T H : Subgroup G} (hHT : H ≤ T) :
    Nat.card H ∣ Nat.card T := by
  have hmul := Subgroup.relIndex_mul_card H T
  rw [inf_of_le_left hHT] at hmul
  exact ⟨H.relIndex T, by rw [mul_comm, hmul]⟩

private noncomputable def subgrpProj (K : Subgroup G) : Matrix G G ℝ :=
  (Nat.card K : ℝ)⁻¹ • groupDiffMatrix
    (fun g : G ↦ @ite _ (g ∈ K) (Classical.propDecidable _) (1 : ℝ) 0)

private lemma subgrpProj_apply (K : Subgroup G) (x y : G) :
    subgrpProj K x y =
      @ite _ (x * y⁻¹ ∈ K) (Classical.propDecidable _) (Nat.card K : ℝ)⁻¹ 0 := by
  simp only [subgrpProj, Matrix.smul_apply, groupDiffMatrix_apply, smul_eq_mul]
  by_cases h : x * y⁻¹ ∈ K
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private lemma subgrpProj_isSymm (K : Subgroup G) : (subgrpProj K).IsSymm := by
  refine Matrix.IsSymm.ext fun x y ↦ ?_
  rw [subgrpProj_apply, subgrpProj_apply]
  have hiff : y * x⁻¹ ∈ K ↔ x * y⁻¹ ∈ K := by
    rw [show y * x⁻¹ = (x * y⁻¹)⁻¹ by group, inv_mem_iff]
  by_cases h : x * y⁻¹ ∈ K
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private lemma groupDiffMatrix_cosetDiffWeight_eq [Finite G] {T H : Subgroup G} (hHT : H ≤ T) :
    groupDiffMatrix (cosetDiffWeight T H) =
      ((Nat.card T / Nat.card H : ℕ) : ℝ) • subgrpProj T - subgrpProj H := by
  have hdvd : Nat.card H ∣ Nat.card T := card_dvd_of_le_subgroup hHT
  have hH_ne : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hT_ne : (Nat.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hratio : ((Nat.card T / Nat.card H : ℕ) : ℝ) * (Nat.card T : ℝ)⁻¹ =
      (Nat.card H : ℝ)⁻¹ := by
    have hmul : ((Nat.card T / Nat.card H : ℕ) : ℝ) * (Nat.card H : ℝ) = (Nat.card T : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    field_simp [hH_ne, hT_ne]
    linarith
  ext x y
  rw [groupDiffMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    subgrpProj_apply, subgrpProj_apply]
  by_cases hT : x * y⁻¹ ∈ T
  · by_cases hH : x * y⁻¹ ∈ H
    · rw [cosetDiffWeight_apply_of_mem_right hH, ite_eq_left hT, ite_eq_left hH, hratio, sub_self]
    · rw [cosetDiffWeight_apply_of_mem hT hH, ite_eq_left hT, ite_eq_right hH, hratio, sub_zero]
  · have hH : x * y⁻¹ ∉ H := fun h ↦ hT (hHT h)
    rw [cosetDiffWeight_apply_of_not_mem_left hT, ite_eq_right hT, ite_eq_right hH, mul_zero,
      sub_zero]

end CosetDiffWeight

section CosetDiffFintype

variable {G : Type*} [Group G] [Fintype G]

private lemma card_filter_mem_subgroup (K : Subgroup G) [DecidablePred (· ∈ K)] :
    (Finset.univ.filter (· ∈ K)).card = Nat.card K := by
  rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]

private lemma card_rightCoset_filter (K : Subgroup G) [DecidablePred (· ∈ K)] (z : G) :
    (Finset.univ.filter (fun y : G ↦ y * z⁻¹ ∈ K)).card = Nat.card K := by
  rw [← card_filter_mem_subgroup K]
  refine Finset.card_bij (fun y _ ↦ y * z⁻¹) (fun y hy ↦ ?_) (fun a _ b _ hab ↦ ?_)
    (fun k hk ↦ ⟨k * z, ?_, by group⟩)
  · simpa using hy
  · exact mul_right_cancel hab
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [mul_assoc] using hk

private lemma subgrpProj_mul_of_le {T H : Subgroup G} (hHT : H ≤ T) :
    subgrpProj T * subgrpProj H = subgrpProj T := by
  classical
  have hH_ne : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  ext x z
  rw [Matrix.mul_apply, subgrpProj_apply]
  by_cases hxz : x * z⁻¹ ∈ T
  · rw [ite_eq_left hxz]
    have hsum : (∑ y : G, subgrpProj T x y * subgrpProj H y z) =
        ∑ y : G, if y * z⁻¹ ∈ H then (Nat.card T : ℝ)⁻¹ * (Nat.card H : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [subgrpProj_apply, subgrpProj_apply]
      by_cases hyz : y * z⁻¹ ∈ H
      · have hxy : x * y⁻¹ ∈ T := by
          have h1 : (x * z⁻¹) * (y * z⁻¹)⁻¹ ∈ T := mul_mem hxz (inv_mem (hHT hyz))
          simpa [mul_assoc] using h1
        simp [hyz, hxy]
      · simp [hyz]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, card_rightCoset_filter H z, nsmul_eq_mul]
    field_simp [hH_ne]
  · rw [ite_eq_right hxz]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [subgrpProj_apply, subgrpProj_apply]
    by_cases hyz : y * z⁻¹ ∈ H
    · have hxy : x * y⁻¹ ∉ T := fun hxy ↦ hxz (by
        have h1 : (x * y⁻¹) * (y * z⁻¹) ∈ T := mul_mem hxy (hHT hyz)
        simpa [mul_assoc] using h1)
      simp [hyz, hxy]
    · simp [hyz]

private lemma subgrpProj_mul_of_ge {T H : Subgroup G} (hHT : H ≤ T) :
    subgrpProj H * subgrpProj T = subgrpProj T := by
  have h := congrArg Matrix.transpose (subgrpProj_mul_of_le hHT)
  rwa [Matrix.transpose_mul, (subgrpProj_isSymm H).eq, (subgrpProj_isSymm T).eq] at h

private lemma subgrpProj_sq (K : Subgroup G) : subgrpProj K * subgrpProj K = subgrpProj K :=
  subgrpProj_mul_of_le (le_refl K)

/-- For nested subgroups `H ≤ T` of a finite group `G`, the group sum of
`cosetDiffWeight T H` equals `((Nat.card T / Nat.card H : ℕ) : ℝ) - 1`. -/
theorem sum_cosetDiffWeight {T H : Subgroup G} (hHT : H ≤ T) :
    (∑ g : G, cosetDiffWeight T H g) = ((Nat.card T / Nat.card H : ℕ) : ℝ) - 1 := by
  classical
  have hrew : (∑ g : G, cosetDiffWeight T H g) =
      ∑ g : G, if g ∈ (Finset.univ.filter (· ∈ T)) \ (Finset.univ.filter (· ∈ H))
        then (Nat.card H : ℝ)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hT : g ∈ T <;> by_cases hH : g ∈ H
    · simp [hT, hH, cosetDiffWeight_apply_of_mem_right hH]
    · simp [hT, hH, cosetDiffWeight_apply_of_mem hT hH]
    · simp [hT, hH, cosetDiffWeight_apply_of_not_mem_left hT]
    · simp [hT, hH, cosetDiffWeight_apply_of_not_mem_left hT]
  rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hsub : Finset.univ.filter (· ∈ H) ⊆ Finset.univ.filter (· ∈ T) := fun g hg ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hHT hg
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_filter_mem_subgroup T,
    card_filter_mem_subgroup H]
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hdvd : Nat.card H ∣ Nat.card T := card_dvd_of_le_subgroup hHT
  have hle : Nat.card H ≤ Nat.card T := Nat.le_of_dvd Nat.card_pos hdvd
  have hH_ne : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH_pos.ne'
  have hT_eq : (Nat.card T : ℝ) =
      ((Nat.card T / Nat.card H : ℕ) : ℝ) * (Nat.card H : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  rw [Nat.cast_sub hle, hT_eq]
  field_simp [hH_ne]

private lemma subgrpProj_mulVec_cosetIndicator {K H : Subgroup G} (hHK : H ≤ K)
    [DecidablePred (· ∈ H)] (a : G) :
    subgrpProj K *ᵥ (fun x : G ↦ if x * a⁻¹ ∈ H then (1 : ℝ) else 0) =
      fun x : G ↦ @ite _ (x * a⁻¹ ∈ K) (Classical.propDecidable _)
        ((Nat.card H : ℝ) * (Nat.card K : ℝ)⁻¹) 0 := by
  ext x
  simp only [Matrix.mulVec, dotProduct]
  by_cases hxa : x * a⁻¹ ∈ K
  · rw [ite_eq_left hxa]
    have hcongr : (∑ y : G, subgrpProj K x y * (if y * a⁻¹ ∈ H then 1 else 0)) =
        ∑ y : G, if y * a⁻¹ ∈ H then (Nat.card K : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [subgrpProj_apply]
      by_cases hy : y * a⁻¹ ∈ H
      · have hxy : x * y⁻¹ ∈ K := by
          have h1 : (x * a⁻¹) * (y * a⁻¹)⁻¹ ∈ K := mul_mem hxa (inv_mem (hHK hy))
          simpa [mul_assoc] using h1
        simp [hy, hxy]
      · simp [hy]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, card_rightCoset_filter H a, nsmul_eq_mul]
  · rw [ite_eq_right hxa]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [subgrpProj_apply]
    by_cases hy : y * a⁻¹ ∈ H
    · have hxy : x * y⁻¹ ∉ K := fun hxy ↦ hxa (by
        have h1 : (x * y⁻¹) * (y * a⁻¹) ∈ K := mul_mem hxy (hHK hy)
        simpa [mul_assoc] using h1)
      simp [hy, hxy]
    · simp [hy]

end CosetDiffFintype

section CosetDiffSpectrum

private lemma mem_spectrum_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {μ : ℝ} {u : n → ℝ} (hu : u ≠ 0) (heig : A *ᵥ u = μ • u) :
    μ ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff]
  rintro ⟨U, hU⟩
  have hzero : (algebraMap ℝ (Matrix n n ℝ) μ - A) *ᵥ u = 0 := by
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, heig, sub_self]
  have hu0 : u = 0 := by
    calc
      u = (1 : Matrix n n ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (↑U⁻¹ * (↑U : Matrix n n ℝ)) *ᵥ u := by simp
      _ = ↑U⁻¹ *ᵥ ((algebraMap ℝ (Matrix n n ℝ) μ - A) *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, hU]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  exact hu hu0

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- For nested subgroups `H ≤ T` of a finite group `G`, every real eigenvalue of
`groupDiffMatrix (cosetDiffWeight T H)` belongs to
`{((Nat.card T / Nat.card H : ℕ) : ℝ) - 1, 0, -1}`. -/
theorem spectrum_real_groupDiffMatrix_cosetDiffWeight_subset {T H : Subgroup G} (hHT : H ≤ T) :
    spectrum ℝ (groupDiffMatrix (cosetDiffWeight T H)) ⊆
      {((Nat.card T / Nat.card H : ℕ) : ℝ) - 1, 0, -1} := by
  let W := groupDiffMatrix (cosetDiffWeight T H)
  let k : ℝ := ((Nat.card T / Nat.card H : ℕ) : ℝ)
  have hW_symm : W.IsSymm :=
    isSymm_groupDiffMatrix_iff.mpr (isSymmGroupWeight_cosetDiffWeight T H)
  intro μ hμ
  rw [hW_symm.isHermitian.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨j, rfl⟩ := hμ
  set μ := hW_symm.isHermitian.eigenvalues j
  let u : G → ℝ := ⇑(hW_symm.isHermitian.eigenvectorBasis j)
  have hu_ne : u ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (hW_symm.isHermitian.eigenvectorBasis.orthonormal.ne_zero j)
  have heig : W *ᵥ u = μ • u := hW_symm.isHermitian.mulVec_eigenvectorBasis j
  have hW_eq : W = k • subgrpProj T - subgrpProj H := groupDiffMatrix_cosetDiffWeight_eq hHT
  let u₁ : G → ℝ := subgrpProj T *ᵥ u
  let u₂ : G → ℝ := (subgrpProj H - subgrpProj T) *ᵥ u
  let u₃ : G → ℝ := u - subgrpProj H *ᵥ u
  have hsum_u : u₁ + u₂ + u₃ = u := by
    simp only [u₁, u₂, u₃, Matrix.sub_mulVec]
    abel
  have hne_piece : u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ u₃ ≠ 0 := by
    by_contra! hall
    exact hu_ne (by rw [← hsum_u, hall.1, hall.2.1, hall.2.2, add_zero, add_zero])
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hne_piece with hu₁ | hu₂ | hu₃
  · left
    have hPT : subgrpProj T *ᵥ (W *ᵥ u) = (k - 1) • u₁ := by
      rw [hW_eq, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_smul, subgrpProj_sq T,
        subgrpProj_mul_of_le hHT, Matrix.sub_mulVec, Matrix.smul_mulVec]
      ext x; simp only [u₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heig, Matrix.mulVec_smul] at hPT
    exact smul_left_injective ℝ hu₁ hPT
  · right; right
    have hPH : (subgrpProj H - subgrpProj T) *ᵥ (W *ᵥ u) = (-1 : ℝ) • u₂ := by
      rw [hW_eq, Matrix.mulVec_mulVec]
      have hmul : (subgrpProj H - subgrpProj T) * (k • subgrpProj T - subgrpProj H) =
          -(subgrpProj H - subgrpProj T) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, subgrpProj_mul_of_ge hHT,
          subgrpProj_sq H, subgrpProj_sq T, subgrpProj_mul_of_le hHT]
        ext x y; simp
      rw [hmul, Matrix.neg_mulVec]
      ext x; simp [u₂]
    rw [heig, Matrix.mulVec_smul] at hPH
    exact smul_left_injective ℝ hu₂ hPH
  · right; left
    have hP0 : (1 - subgrpProj H) *ᵥ (W *ᵥ u) = (0 : ℝ) • u₃ := by
      rw [hW_eq, Matrix.mulVec_mulVec]
      have hmul : (1 - subgrpProj H) * (k • subgrpProj T - subgrpProj H) = 0 := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_smul,
          subgrpProj_mul_of_ge hHT, subgrpProj_sq H, sub_self, smul_zero]
      rw [hmul, Matrix.zero_mulVec, zero_smul]
    rw [heig, Matrix.mulVec_smul] at hP0
    have hu₃_eq : (1 - subgrpProj H) *ᵥ u = u₃ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hu₃_eq] at hP0
    exact smul_left_injective ℝ hu₃ hP0

/-- For nested subgroups `H ≤ T` of a finite group `G`, the real spectrum of
`groupDiffMatrix (cosetDiffWeight T H)` is contained in `[-1, +∞)`. -/
theorem spectrum_real_groupDiffMatrix_cosetDiffWeight_subset_Ici {T H : Subgroup G}
    (hHT : H ≤ T) :
    spectrum ℝ (groupDiffMatrix (cosetDiffWeight T H)) ⊆ Set.Ici (-1) := by
  intro μ hμ
  rcases spectrum_real_groupDiffMatrix_cosetDiffWeight_subset hHT hμ with rfl | rfl | rfl
  · simp only [Set.mem_Ici]
    have h0 : (0 : ℝ) ≤ ((Nat.card T / Nat.card H : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · simp
  · simp

/-- When `H ≤ T` with `1 < Nat.card T / Nat.card H` and `1 < Nat.card H`, the real spectrum of
`groupDiffMatrix (cosetDiffWeight T H)` is exactly
`{((Nat.card T / Nat.card H : ℕ) : ℝ) - 1, 0, -1}`. -/
theorem spectrum_real_groupDiffMatrix_cosetDiffWeight {T H : Subgroup G} (hHT : H ≤ T)
    (hTH : 1 < Nat.card T / Nat.card H) (hH : 1 < Nat.card H) :
    spectrum ℝ (groupDiffMatrix (cosetDiffWeight T H)) =
      {((Nat.card T / Nat.card H : ℕ) : ℝ) - 1, 0, -1} := by
  classical
  refine Set.Subset.antisymm (spectrum_real_groupDiffMatrix_cosetDiffWeight_subset hHT) ?_
  let W := groupDiffMatrix (cosetDiffWeight T H)
  let k : ℝ := ((Nat.card T / Nat.card H : ℕ) : ℝ)
  intro μ hμ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl | rfl
  · refine mem_spectrum_of_mulVec_eq_smul (u := fun _ : G ↦ (1 : ℝ))
      (fun h ↦ one_ne_zero (congr_fun h 1)) ?_
    ext x
    change (∑ y : G, W x y * 1) = (k - 1) * 1
    simp only [W, k, mul_one]
    exact (sum_groupDiffMatrix_right _ x).trans (sum_cosetDiffWeight hHT)
  · have hH_nt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hH
    obtain ⟨⟨h₀, hh₀⟩, hne1⟩ := exists_ne (1 : H)
    have hh₀_ne : h₀ ≠ 1 := fun h ↦ hne1 (Subtype.ext h)
    let u₀ : G → ℝ := Pi.single 1 1 - Pi.single h₀ 1
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by
      have h1 := congr_fun h 1
      simp [u₀, Pi.single_eq_of_ne hh₀_ne.symm] at h1
    refine mem_spectrum_of_mulVec_eq_smul hu₀_ne ?_
    ext x
    dsimp only [W, u₀]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.col_apply,
      groupDiffMatrix_apply, Pi.sub_apply, zero_smul, Pi.zero_apply, inv_one, mul_one,
      sub_eq_zero]
    have hiffT : x * h₀⁻¹ ∈ T ↔ x ∈ T := T.mul_mem_cancel_right (inv_mem (hHT hh₀))
    have hiffH : x * h₀⁻¹ ∈ H ↔ x ∈ H := H.mul_mem_cancel_right (inv_mem hh₀)
    by_cases hxT : x ∈ T
    · by_cases hxH : x ∈ H
      · rw [cosetDiffWeight_apply_of_mem_right hxH,
          cosetDiffWeight_apply_of_mem_right (hiffH.mpr hxH)]
      · rw [cosetDiffWeight_apply_of_mem hxT hxH,
          cosetDiffWeight_apply_of_mem (hiffT.mpr hxT) (mt hiffH.mp hxH)]
    · rw [cosetDiffWeight_apply_of_not_mem_left hxT,
        cosetDiffWeight_apply_of_not_mem_left (mt hiffT.mp hxT)]
  · have hcard_lt : Nat.card H < Nat.card T := by
      have hdvd := card_dvd_of_le_subgroup hHT
      have hpos : 0 < Nat.card H := Nat.card_pos
      calc
        Nat.card H = 1 * Nat.card H := (one_mul _).symm
        _ < (Nat.card T / Nat.card H) * Nat.card H := Nat.mul_lt_mul_of_pos_right hTH hpos
        _ = Nat.card T := Nat.div_mul_cancel hdvd
    have hex_t : ∃ t₀ : G, t₀ ∈ T ∧ t₀ ∉ H := by
      by_contra! hall
      have hle : Nat.card T ≤ Nat.card H := by
        rw [← card_filter_mem_subgroup T, ← card_filter_mem_subgroup H]
        exact Finset.card_le_card fun g hg ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          exact hall g hg
      exact hcard_lt.not_ge hle
    obtain ⟨t₀, ht₀T, ht₀H⟩ := hex_t
    let indC : G → G → ℝ := fun a x ↦ if x * a⁻¹ ∈ H then 1 else 0
    let u₁ : G → ℝ := indC 1 - indC t₀
    have hu₁_ne : u₁ ≠ 0 := fun h ↦ by
      have h1 := congr_fun h 1
      have hnot : t₀⁻¹ ∉ H := fun ht ↦ ht₀H (inv_mem_iff.mp ht)
      simp [u₁, indC, H.one_mem, hnot] at h1
    have hPT_u₁ : subgrpProj T *ᵥ u₁ = 0 := by
      rw [Matrix.mulVec_sub, subgrpProj_mulVec_cosetIndicator hHT 1,
        subgrpProj_mulVec_cosetIndicator hHT t₀]
      ext x
      have hxt : x * t₀⁻¹ ∈ T ↔ x ∈ T := T.mul_mem_cancel_right (inv_mem ht₀T)
      by_cases hx : x ∈ T
      · simp [hx, hxt.mpr hx]
      · simp [hx, mt hxt.mp hx]
    have hPH_u₁ : subgrpProj H *ᵥ u₁ = u₁ := by
      have hH_ne : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hH_ind : ∀ a : G, subgrpProj H *ᵥ indC a = indC a := fun a ↦ by
        rw [subgrpProj_mulVec_cosetIndicator (le_refl H) a, mul_inv_cancel₀ hH_ne]
      rw [Matrix.mulVec_sub, hH_ind 1, hH_ind t₀]
    refine mem_spectrum_of_mulVec_eq_smul hu₁_ne ?_
    rw [groupDiffMatrix_cosetDiffWeight_eq hHT, Matrix.sub_mulVec, Matrix.smul_mulVec, hPT_u₁,
      hPH_u₁, smul_zero, zero_sub, neg_one_smul]

end CosetDiffSpectrum

/-! ### 2. Cayley Clique–Coclique Bound -/

section CayleyCliqueCoclique

variable {G : Type*} [Group G] [Fintype G]

/-- **Cayley clique–coclique bound (`Finset` form)**: in any Cayley graph `SimpleGraph.mulCayley D`
on a finite group `G`, if `S` is an independent set and `C` is a clique, then
`S.card * C.card ≤ Fintype.card G`. -/
theorem card_mul_card_le_of_isIndepSet_of_isClique_mulCayley {D : Set G} {S C : Finset G}
    (hS : (SimpleGraph.mulCayley D).IsIndepSet (S : Set G))
    (hC : (SimpleGraph.mulCayley D).IsClique (C : Set G)) :
    S.card * C.card ≤ Fintype.card G := by
  have hinj : Function.Injective (fun p : ↥S × ↥C ↦ (p.1 : G) * (p.2 : G)⁻¹) := by
    rintro ⟨⟨s₁, hs₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨c₂, hc₂⟩⟩ heq
    dsimp only at heq
    by_cases hs : s₁ = s₂
    · subst hs
      have hc : c₁ = c₂ := inv_injective (mul_left_cancel heq)
      subst hc; rfl
    · have hc : c₁ ≠ c₂ := fun h ↦ hs (by rw [h] at heq; exact mul_right_cancel heq)
      have hadjC : (SimpleGraph.mulCayley D).Adj c₁ c₂ := hC hc₁ hc₂ hc
      obtain ⟨_, hmem⟩ := (SimpleGraph.mulCayley_adj D c₁ c₂).mp hadjC
      have hrel₂ : s₂⁻¹ * s₁ = c₂⁻¹ * c₁ := by
        calc
          s₂⁻¹ * s₁ = s₂⁻¹ * (s₁ * c₁⁻¹) * c₁ := by group
          _ = s₂⁻¹ * (s₂ * c₂⁻¹) * c₁ := by rw [heq]
          _ = c₂⁻¹ * c₁ := by group
      have hrel₁ : s₁⁻¹ * s₂ = c₁⁻¹ * c₂ := by
        calc
          s₁⁻¹ * s₂ = (s₂⁻¹ * s₁)⁻¹ := by group
          _ = (c₂⁻¹ * c₁)⁻¹ := by rw [hrel₂]
          _ = c₁⁻¹ * c₂ := by group
      have hadjS : (SimpleGraph.mulCayley D).Adj s₁ s₂ := by
        rw [SimpleGraph.mulCayley_adj, hrel₁, hrel₂]
        exact ⟨hs, hmem⟩
      exact (hS hs₁ hs₂ hs hadjS).elim
  have hle := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_prod, Fintype.card_coe] using hle

/-- **Cayley clique–coclique bound (`Set` form)**: in any Cayley graph `SimpleGraph.mulCayley D` on
a finite group `G`, if `S` is an independent set and `C` is a clique, then
`S.ncard * C.ncard ≤ Fintype.card G`. -/
theorem ncard_mul_ncard_le_of_isIndepSet_of_isClique_mulCayley {D : Set G} {S C : Set G}
    (hS : (SimpleGraph.mulCayley D).IsIndepSet S)
    (hC : (SimpleGraph.mulCayley D).IsClique C) :
    S.ncard * C.ncard ≤ Fintype.card G := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact card_mul_card_le_of_isIndepSet_of_isClique_mulCayley
    (by simpa using hS) (by simpa using hC)

end CayleyCliqueCoclique

end Papers.arxiv_2610_38472
