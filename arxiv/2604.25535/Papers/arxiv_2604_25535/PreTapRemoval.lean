module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.PreTapCavity

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Cavity Magnetization Removal Bounds (Lemma 7, Part 2)

Proof of **Lemma 7, Part 2**: single-spin cavity magnetization removal
bounds $\mathbb{E}[(m_{(A), l} - m_{(A \cup \{i\}), l})^2] \le C / K_n$ and
$\mathbb{E}[(m_l - m_{(i), l})^2] \le C / K_n$, together with joint continuity of
`interpCavityMag`.

## Main declarations

- `Papers.arxiv_2604_25535.continuous_interpCavityMag_pair`: joint continuity of
  `interpCavityMag` in $(W, \eta)$.
- `Papers.arxiv_2604_25535.lemma_preTAP_remove_cavity`, `lemma_preTAP_remove`: **Lemma 7,
  Part 2**.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Section 2.1 (`arxiv.tex`, lines 699--712): Lemma 7.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Continuity of `interpCavityMag` -/

theorem continuous_interpCavityMag_pair {n : ℕ} (u : ℝ) (A : Finset (Fin n))
    (h : ℝ) (i : Fin n) :
    Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      interpCavityMag u A p.1 h p.2 i := by
  simp_rw [interpCavityMag_def]
  split_ifs with hi
  · exact continuous_const
  · refine continuous_isingExpect_param (fun r s ↦ ?_) (fun r ↦ ?_) _
    · simp only [Matrix.smul_apply, zeroRowsCols_apply, smul_eq_mul]
      split_ifs
      · exact continuous_const
      · exact continuous_const.mul
          ((continuous_apply s).comp ((continuous_apply r).comp continuous_fst))
    · split_ifs
      · exact continuous_const
      · exact continuous_const.add
          (continuous_const.mul ((continuous_apply r).comp continuous_snd))

/-! ### Section 2A: Single-spin cavity magnetization removal (Lemma 7, Part 2) -/

private lemma abs_condMagGen_sub_le_two {n : ℕ} (A B : Finset (Fin n))
    (J₁ J₂ : Matrix (Fin n) (Fin n) ℝ) (b₁ b₂ : Fin n → ℝ) (i j : Fin n)
    (τ₁ τ₂ : Fin n → Bool) :
    |condMagGen A J₁ b₁ i τ₁ - condMagGen B J₂ b₂ j τ₂| ≤ 2 :=
  (abs_sub _ _).trans (by
    linarith [abs_condMagGen_le_one A J₁ b₁ i τ₁, abs_condMagGen_le_one B J₂ b₂ j τ₂])

private lemma condMagGen_insert_eq_conv {n : ℕ} {A : Finset (Fin n)}
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm) (b : Fin n → ℝ)
    {i l : Fin n} (hi : i ∉ A) (hl : l ∉ A) (hil : l ≠ i) (τ : Fin n → Bool) :
    let B := insert i A
    let α := (1 + condMagGen A J b i τ) / 2
    0 ≤ α ∧ α ≤ 1 ∧
      condMagGen A J b l τ =
        α * condMagGen B J b l (Function.update τ i true) +
          (1 - α) * condMagGen B J b l (Function.update τ i false) := by
  intro B α
  have hlB : l ∉ B := by simp [B, Finset.mem_insert, hil, hl]
  have hm := abs_condMagGen_le_one A J b i τ
  refine ⟨by dsimp [α]; linarith [(abs_le.mp hm).1],
    by dsimp [α]; linarith [(abs_le.mp hm).2], ?_⟩
  rw [condMagGen_of_notMem _ b hl τ, condMagGen_of_notMem _ b hlB,
    condMagGen_of_notMem _ b hlB, isingExpect_eq_fintype_sum, isingExpect_eq_fintype_sum,
    isingExpect_eq_fintype_sum]
  let e := splitComplIdxEquiv hi
  let c (s₀ : Bool) : ℝ :=
    Real.exp ((1 / 2 : ℝ) * J i i + condField A J b τ ⟨i, hi⟩ * isingSpin s₀)
  let part (s₀ : Bool) : ℝ := ∑ σ' : ComplIdx B → Bool,
    isingBoltzmannWeight 1 (submatrixCompl B J) (condField B J b (Function.update τ i s₀)) σ'
  let Zs (s₀ : Bool) : ℝ := c s₀ * part s₀
  let Ms (s₀ : Bool) : ℝ :=
    (∑ σ' : ComplIdx B → Bool,
      isingBoltzmannWeight 1 (submatrixCompl B J) (condField B J b (Function.update τ i s₀)) σ' *
        isingSpin (σ' ⟨l, hlB⟩)) / part s₀
  have hpart_pos : ∀ s₀ : Bool, 0 < part s₀ := fun s₀ ↦
    Finset.sum_pos (fun _ _ ↦ isingBoltzmannWeight_pos _ _ _ _) Finset.univ_nonempty
  have hZs_pos : ∀ s₀ : Bool, 0 < Zs s₀ := fun s₀ ↦ mul_pos (Real.exp_pos _) (hpart_pos s₀)
  have hsplit : ∀ g : (ComplIdx A → Bool) → ℝ,
      (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (submatrixCompl A J) (condField A J b τ) σ * g σ) =
      c true * (∑ σ' : ComplIdx B → Bool,
        isingBoltzmannWeight 1 (submatrixCompl B J)
          (condField B J b (Function.update τ i true)) σ' * g (e.symm (true, σ'))) +
      c false * (∑ σ' : ComplIdx B → Bool,
        isingBoltzmannWeight 1 (submatrixCompl B J)
          (condField B J b (Function.update τ i false)) σ' * g (e.symm (false, σ'))) := by
    intro g
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1 <;>
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ' _ ↦ ?_
        rw [boltzmannWeight_split_spin hJ b τ hi _ σ']; dsimp [c]; ring
  have hden : (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (submatrixCompl A J) (condField A J b τ) σ) =
      Zs true + Zs false := by simpa [Zs, part] using hsplit (fun _ ↦ 1)
  have hnum_i : (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (submatrixCompl A J) (condField A J b τ) σ *
          isingSpin (σ ⟨i, hi⟩)) = Zs true - Zs false := by
    rw [hsplit (fun σ ↦ isingSpin (σ ⟨i, hi⟩))]
    dsimp only [e]
    simp_rw [splitComplIdxEquiv_symm_same hi, isingSpin_true, isingSpin_false, mul_one, mul_neg,
      Finset.sum_neg_distrib]
    dsimp [Zs, part]; ring
  have hnum_Ms : ∀ s₀ : Bool,
      c s₀ * (∑ σ' : ComplIdx B → Bool,
        isingBoltzmannWeight 1 (submatrixCompl B J)
            (condField B J b (Function.update τ i s₀)) σ' *
          isingSpin (σ' ⟨l, hlB⟩)) = Zs s₀ * Ms s₀ := fun s₀ ↦ by
    dsimp [Zs, Ms]; rw [mul_assoc, mul_div_cancel₀ _ (hpart_pos s₀).ne']
  have hnum_l : (∑ σ : ComplIdx A → Bool,
        isingBoltzmannWeight 1 (submatrixCompl A J) (condField A J b τ) σ *
          isingSpin (σ ⟨l, hl⟩)) = Zs true * Ms true + Zs false * Ms false := by
    rw [hsplit (fun σ ↦ isingSpin (σ ⟨l, hl⟩))]
    dsimp only [e]; simp_rw [splitComplIdxEquiv_symm_ne hi hl hil]
    rw [hnum_Ms true, hnum_Ms false]
  have hmi : condMagGen A J b i τ = (Zs true - Zs false) / (Zs true + Zs false) := by
    rw [condMagGen_of_notMem _ b hi τ, isingExpect_eq_fintype_sum, hnum_i, hden]
  have hZne : Zs true + Zs false ≠ 0 := (add_pos (hZs_pos true) (hZs_pos false)).ne'
  rw [hnum_l, hden]
  change (Zs true * Ms true + Zs false * Ms false) / (Zs true + Zs false) =
    α * Ms true + (1 - α) * Ms false
  have hα_eq : α = Zs true / (Zs true + Zs false) := by
    dsimp [α]; rw [hmi]; field_simp [hZne]; ring
  rw [hα_eq]; field_simp [hZne]; ring

private lemma condMagGen_scale_zero_eq {n : ℕ} {A : Finset (Fin n)}
    (J : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    {i l : Fin n} (hi : i ∉ A) (hl : l ∉ A) (hil : l ≠ i)
    (hJA : ∀ r ∉ insert i A, ∀ a ∈ A, J r a = 0) (τ₀ : Fin n → Bool) (s₀ : Bool) :
    let B := insert i A
    condMagGen B (scaleRowOutside B i 0 J) b l (Function.update τ₀ i s₀) =
      condMagGen B (zeroRowsCols B J) b l τ₀ := by
  intro B
  have hiB : i ∈ B := Finset.mem_insert_self i A
  have hlB : l ∉ B := by simp [B, Finset.mem_insert, hil, hl]
  rw [condMagGen_of_notMem _ b hlB, condMagGen_of_notMem _ b hlB]
  have hJ : submatrixCompl B (scaleRowOutside B i 0 J) = submatrixCompl B (zeroRowsCols B J) := by
    rw [scaleRowOutside_submatrixCompl 0 J]
    ext r c; rw [submatrixCompl_apply, submatrixCompl_apply, zeroRowsCols_apply_of_notMem J r.2 c.2]
  have hb : condField B (scaleRowOutside B i 0 J) b (Function.update τ₀ i s₀) =
      condField B (zeroRowsCols B J) b τ₀ := by
    ext r
    simp only [condField_apply, B, Finset.sum_insert hi, Function.update_self]
    have h0i : scaleRowOutside B i 0 J r.1 i = 0 := by
      rw [(scaleRowOutside_apply_of_mem_of_notMem hiB r.2 0 J).1, zero_mul]
    have h0i' : zeroRowsCols B J r.1 i = 0 := by simp [zeroRowsCols_apply, B]
    have hA : ∑ a ∈ A, scaleRowOutside B i 0 J r.1 a * isingSpin (Function.update τ₀ i s₀ a) =
        ∑ a ∈ A, zeroRowsCols B J r.1 a * isingSpin (τ₀ a) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hai : a ≠ i := fun h ↦ hi (h ▸ ha)
      have hri : r.1 ≠ i := fun h ↦ r.2 (Finset.mem_insert.mpr (Or.inl h))
      rw [scaleRowOutside_apply_of_ne B hri hai, hJA r.1 r.2 a ha, zeroRowsCols_apply,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inr (Finset.mem_insert_of_mem ha))),
        zero_mul, zero_mul]
    dsimp only [B] at h0i h0i' hA ⊢; simp only [h0i, h0i', zero_mul, hA]
  rw [hJ, hb]

private lemma canonicalSKMatrix_zero_on_A {n : ℕ} {A : Finset (Fin n)} {c : ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : IsVarianceProfile S₀)
    (g : UpperTriIdx n → ℝ) (r : Fin n) {a : Fin n} (ha : a ∈ A) :
    canonicalSKMatrix 1 (c • zeroRowsCols A S₀) g r a = 0 := by
  rcases eq_or_ne r a with rfl | hne
  · simp
  · rw [canonicalSKMatrix_apply_ne 1 ((zeroRowsCols_isSymm A hS₀.isSymm).smul c) g hne]
    simp [zeroRowsCols_apply, ha]

private lemma interpCavityMag_eq_condMagGen {n : ℕ} {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    {A : Finset (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : IsVarianceProfile S₀)
    (g : UpperTriIdx n → ℝ) (h : ℝ) (η : Fin n → ℝ) {l : Fin n} (hl : l ∉ A)
    (τ₀ : Fin n → Bool) :
    let V₀ := (u * t) • zeroRowsCols A S₀
    let b₀ : Fin n → ℝ := fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r)
    interpCavityMag u A (canonicalSKMatrix t S₀ g) h η l =
      condMagGen A (canonicalSKMatrix 1 V₀ g) b₀ l τ₀ := by
  intro V₀ b₀
  rw [interpCavityMag_eq_reduced u _ h η hl, reducedGibbsMeasure_def,
    condMagGen_of_notMem _ b₀ hl τ₀, isingExpect_def]
  have hJ : reducedCoupling u A (canonicalSKMatrix t S₀ g) =
      submatrixCompl A (canonicalSKMatrix 1 V₀ g) := by
    ext r s
    rw [reducedCoupling_apply, submatrixCompl_apply]
    dsimp only [V₀]
    rw [← canonicalSKMatrix_smul_zeroRowsCols hu ht A hS₀ g, Matrix.smul_apply,
      zeroRowsCols_apply_of_notMem _ r.2 s.2, smul_eq_mul]
  have hb : reducedField u A h η = condField A (canonicalSKMatrix 1 V₀ g) b₀ τ₀ := by
    ext r; simp only [reducedField_apply, condField_apply, b₀, r.2, ↓reduceIte]
    have hsum : ∑ a ∈ A, canonicalSKMatrix 1 V₀ g r.1 a * isingSpin (τ₀ a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [canonicalSKMatrix_zero_on_A hS₀ g r.1 ha, zero_mul]
    rw [hsum, add_zero]
  rw [hJ, hb]

private lemma interpCavityMag_insert_eq_condMagGen_scale_zero {n : ℕ} {u t : ℝ}
    (hu : 0 ≤ u) (ht : 0 ≤ t) {A : Finset (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : IsVarianceProfile S₀) (g : UpperTriIdx n → ℝ) (h : ℝ) (η : Fin n → ℝ)
    {i l : Fin n} (hi : i ∉ A) (hl : l ∉ A) (hil : l ≠ i) (τ₀ : Fin n → Bool) (s₀ : Bool) :
    let B := insert i A
    let V₀ := (u * t) • zeroRowsCols A S₀
    let b₀ : Fin n → ℝ := fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else η r)
    interpCavityMag u B (canonicalSKMatrix t S₀ g) h η l =
      condMagGen B (scaleRowOutside B i 0 (canonicalSKMatrix 1 V₀ g)) b₀ l
        (Function.update τ₀ i s₀) := by
  intro B V₀ b₀
  have hlB : l ∉ B := by simp [B, Finset.mem_insert, hil, hl]
  rw [condMagGen_scale_zero_eq _ b₀ hi hl hil
      (fun r _ a ha ↦ canonicalSKMatrix_zero_on_A hS₀ g r ha) τ₀ s₀,
    interpCavityMag_eq_reduced u _ h η hlB, reducedGibbsMeasure_def,
    condMagGen_of_notMem _ b₀ hlB τ₀, isingExpect_def]
  have hJ : reducedCoupling u B (canonicalSKMatrix t S₀ g) =
      submatrixCompl B (zeroRowsCols B (canonicalSKMatrix 1 V₀ g)) := by
    ext r s
    have hrA : r.1 ∉ A := fun h ↦ r.2 (Finset.mem_insert_of_mem h)
    have hsA : s.1 ∉ A := fun h ↦ s.2 (Finset.mem_insert_of_mem h)
    rw [reducedCoupling_apply, submatrixCompl_apply, zeroRowsCols_apply_of_notMem _ r.2 s.2]
    dsimp only [V₀]
    rw [← canonicalSKMatrix_smul_zeroRowsCols hu ht A hS₀ g, Matrix.smul_apply,
      zeroRowsCols_apply_of_notMem _ hrA hsA, smul_eq_mul]
  have hb : reducedField u B h η =
      condField B (zeroRowsCols B (canonicalSKMatrix 1 V₀ g)) b₀ τ₀ := by
    ext r; have hrA : r.1 ∉ A := fun h ↦ r.2 (Finset.mem_insert_of_mem h)
    simp only [reducedField_apply, condField_apply, b₀, hrA, ↓reduceIte]
    have hsum : ∑ a ∈ B, zeroRowsCols B (canonicalSKMatrix 1 V₀ g) r.1 a * isingSpin (τ₀ a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [zeroRowsCols_apply, ha]
    rw [hsum, add_zero]
  rw [hJ, hb]

private lemma preTAP_remove_canonical_step {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) :
    let C_var := (6 * Cs * t + 1) / (2 - Real.exp (t * cRow S))
    let C_step := 6 * Cs * t + 2 * C_var
    ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      (A : Finset (Fin n)) {i l : Fin n} (_hi : i ∉ A) (_hl : l ∉ A) (_hil : l ≠ i)
      (b : Fin n → ℝ) (τ₀ : Fin n → Bool) (s₀ : Bool) (s : ℝ) (_hs : s ∈ Set.Icc (0 : ℝ) 1),
      ∫ g, (condMagGen (insert i A)
            (scaleRowOutside (insert i A) i s
              (canonicalSKMatrix 1 ((u * t) • zeroRowsCols A (S n)) g))
            b l (Function.update τ₀ i s₀) -
          condMagGen (insert i A)
            (scaleRowOutside (insert i A) i 0
              (canonicalSKMatrix 1 ((u * t) • zeroRowsCols A (S n)) g))
            b l (Function.update τ₀ i s₀)) ^ 2 ∂stdUpperGaussianMeasure n ≤
        C_step / K n := by
  intro C_var C_step n hn u hu A i l hi hl hil b τ₀ s₀ s_end hs_end
  let B := insert i A
  have hlB : l ∉ B := by simp [B, Finset.mem_insert, hil, hl]
  let V₀ := (u * t) • zeroRowsCols A (S n)
  let V := scaleRowOutside B i (s_end ^ 2) V₀
  have hS_vp := hK.isVarianceProfile hn
  have hV₀ : IsVarianceProfile V₀ :=
    isVarianceProfile_smul_zeroRowsCols (mul_nonneg hu.1 ht.nonneg) A hS_vp
  have hV : IsVarianceProfile V := isVarianceProfile_scaleRowOutside B i (sq_nonneg s_end) hV₀
  have hV₀_le := smul_zeroRowsCols_le hu ht.nonneg A hS_vp
  have hV_le : ∀ a c : Fin n, V a c ≤ t * S n a c := fun a c ↦
    (scaleRowOutside_le B i (pow_le_one₀ hs_end.1 hs_end.2) hV₀ a c).trans (hV₀_le a c)
  let J_s (x : ℝ) (g : UpperTriIdx n → ℝ) := scaleRowOutside B i x (canonicalSKMatrix 1 V g)
  let M (x : ℝ) (g : UpperTriIdx n → ℝ) : ℝ :=
    condMagGen B (J_s x g) b l (Function.update τ₀ i s₀)
  let ψ : ℝ → ℝ := fun x ↦ ∫ g, (M x g - M 0 g) ^ 2 ∂stdUpperGaussianMeasure n
  let I_k (k : ComplIdx B) (x : ℝ) (g : UpperTriIdx n → ℝ) : ℝ :=
    condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀) ^ 2 -
      2 * (M x g - M 0 g) *
        (condMagGen B (J_s x g) b k.1 (Function.update τ₀ i s₀) *
          condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀))
  let ψ' : ℝ → ℝ := fun x ↦
    ∑ k : ComplIdx B, 2 * x * V i k.1 * ∫ g, I_k k x g ∂stdUpperGaussianMeasure n
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hM_cont : Continuous fun p : ℝ × (UpperTriIdx n → ℝ) ↦ M p.1 p.2 :=
    continuous_condMagGen_param B (continuous_scaleRowOutside_pair B i V) hlB _
  have hM0_cont : Continuous (M 0) := hM_cont.comp (continuous_const.prodMk continuous_id)
  have hF_cont : Continuous fun p : ℝ × (UpperTriIdx n → ℝ) ↦ (M p.1 p.2 - M 0 p.2) ^ 2 :=
    (hM_cont.sub (hM0_cont.comp continuous_snd)).pow 2
  have hF_slice_cont : ∀ x : ℝ, Continuous fun g : UpperTriIdx n → ℝ ↦ (M x g - M 0 g) ^ 2 :=
    fun x ↦ hF_cont.comp (continuous_const.prodMk continuous_id)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    refine MeasureTheory.continuousOn_of_dominated
      (fun x _ ↦ (hF_slice_cont x).aestronglyMeasurable)
      (fun x _ ↦ Filter.Eventually.of_forall fun g ↦ ?_) (integrable_const (4 : ℝ))
      (Filter.Eventually.of_forall fun g ↦
        (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
    change |(M x g - M 0 g) ^ 2| ≤ 4; rw [abs_pow]
    calc |M x g - M 0 g| ^ 2 ≤ 2 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_condMagGen_sub_le_two _ _ _ _ _ _ _ _ _ _) 2
      _ = 4 := by norm_num
  have hcov_slice : ∀ (k : ComplIdx B) (x : ℝ),
      Continuous fun g ↦ condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀) :=
    fun k x ↦ continuous_condSpinCovGen_param B
      (continuous_scaleRowOutside_slice B i x V) k.2 hlB _
  have hmag_slice : ∀ (k : ComplIdx B) (x : ℝ),
      Continuous fun g ↦ condMagGen B (J_s x g) b k.1 (Function.update τ₀ i s₀) :=
    fun k x ↦ continuous_condMagGen_param B (continuous_scaleRowOutside_slice B i x V) k.2 _
  have hIk_cont : ∀ (k : ComplIdx B) (x : ℝ), Continuous (I_k k x) := fun k x ↦
    ((hcov_slice k x).pow 2).sub ((continuous_const.mul
      ((hM_cont.comp (continuous_const.prodMk continuous_id)).sub hM0_cont)).mul
      ((hmag_slice k x).mul (hcov_slice k x)))
  have hIk_bdd : ∀ (k : ComplIdx B) (x : ℝ) (g : UpperTriIdx n → ℝ), |I_k k x g| ≤ 12 := by
    intro k x g; simp only [I_k]
    have h1 := abs_condSpinCovGen_le_two (J_s x g) b k.2 hlB (Function.update τ₀ i s₀)
    have h2 := abs_condMagGen_sub_le_two B B (J_s x g) (J_s 0 g) b b l l
      (Function.update τ₀ i s₀) (Function.update τ₀ i s₀)
    have h3 := abs_condMagGen_le_one B (J_s x g) b k.1 (Function.update τ₀ i s₀)
    have hsq1 : condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀) ^ 2 ≤ 4 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (by norm_num)
    have hpr : |2 * (M x g - M 0 g) * (condMagGen B (J_s x g) b k.1 (Function.update τ₀ i s₀) *
        condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀))| ≤ 8 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
      have hmul2 : |condMagGen B (J_s x g) b k.1 (Function.update τ₀ i s₀)| *
            |condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀)| ≤ 2 :=
        (mul_le_mul h3 h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
      nlinarith [abs_nonneg (M x g - M 0 g)]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
  have hIk_int : ∀ (k : ComplIdx B) (x : ℝ), Integrable (I_k k x) (stdUpperGaussianMeasure n) :=
    fun k x ↦ Integrable.of_bound (hIk_cont k x).aestronglyMeasurable 12
      (Filter.Eventually.of_forall fun g ↦ by simpa [Real.norm_eq_abs] using hIk_bdd k x g)
  have hψ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' x) x := by
    intro x _
    let hki (k : ComplIdx B) : k.1 ≠ i := fun h ↦ k.2 (Finset.mem_insert.mpr (Or.inl h))
    let r_k (k : ComplIdx B) : UpperTriIdx n := upperIdxPair (hki k)
    let term (k : ComplIdx B) (z : ℝ) (g : UpperTriIdx n → ℝ) : ℝ :=
      2 * (M z g - M 0 g) * (isingSpin s₀ * canonicalSKMatrix 1 V g k.1 i *
        condSpinCovGen B (J_s z g) b k.1 l (Function.update τ₀ i s₀))
    let F_d (z : ℝ) (g : UpperTriIdx n → ℝ) : ℝ := ∑ k : ComplIdx B, term k z g
    have hterm_cont : ∀ (k : ComplIdx B) (z : ℝ), Continuous (term k z) := fun k z ↦
      (continuous_const.mul ((hM_cont.comp (continuous_const.prodMk continuous_id)).sub
        hM0_cont)).mul ((continuous_const.mul (continuous_canonicalSKMatrix_entry 1 V k.1 i)).mul
        (hcov_slice k z))
    let bound_k (k : ComplIdx B) (g : UpperTriIdx n → ℝ) : ℝ :=
      8 * Real.sqrt (V k.1 i) * |g (r_k k)|
    have hbk_int : ∀ k : ComplIdx B, Integrable (bound_k k) (stdUpperGaussianMeasure n) := by
      intro k; rw [stdUpperGaussianMeasure_def]
      exact (integrable_pi_gaussianReal_abs_coord (r_k k)).const_mul (8 * Real.sqrt (V k.1 i))
    have hterm_le : ∀ (k : ComplIdx B) (g : UpperTriIdx n → ℝ) (z : ℝ),
        |term k z g| ≤ bound_k k g := by
      intro k g z; simp only [term, bound_k]
      rw [canonicalSKMatrix_apply_ne 1 hV.isSymm g (hki k), one_mul]
      have h1 := abs_condMagGen_sub_le_two B B (J_s z g) (J_s 0 g) b b l l
        (Function.update τ₀ i s₀) (Function.update τ₀ i s₀)
      have h2 := abs_condSpinCovGen_le_two (J_s z g) b k.2 hlB (Function.update τ₀ i s₀)
      have hmul4 : |M z g - M 0 g| * |isingSpin s₀| *
            |condSpinCovGen B (J_s z g) b k.1 l (Function.update τ₀ i s₀)| ≤ 4 := by
        rw [abs_isingSpin, mul_one]
        nlinarith [abs_nonneg (M z g - M 0 g),
          abs_nonneg (condSpinCovGen B (J_s z g) b k.1 l (Function.update τ₀ i s₀))]
      calc |2 * (M z g - M 0 g) * (isingSpin s₀ * (Real.sqrt (V k.1 i) * g (r_k k)) *
              condSpinCovGen B (J_s z g) b k.1 l (Function.update τ₀ i s₀))|
          = 2 * Real.sqrt (V k.1 i) * |g (r_k k)| *
              (|M z g - M 0 g| * |isingSpin s₀| *
                |condSpinCovGen B (J_s z g) b k.1 l (Function.update τ₀ i s₀)|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
              abs_of_nonneg (Real.sqrt_nonneg _)]; ring
        _ ≤ 2 * Real.sqrt (V k.1 i) * |g (r_k k)| * 4 :=
            mul_le_mul_of_nonneg_left hmul4 (by positivity)
        _ = _ := by ring
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z g ↦ (M z g - M 0 g) ^ 2) (F' := F_d) (x₀ := x) (s := Set.univ)
      (bound := fun g ↦ ∑ k : ComplIdx B, bound_k k g) Filter.univ_mem
      (Filter.Eventually.of_forall fun z ↦ (hF_slice_cont z).aestronglyMeasurable)
      (integrable_sq_of_abs_le
        ((hM_cont.comp (continuous_const.prodMk continuous_id)).sub hM0_cont).measurable
        (by positivity) fun g ↦ abs_condMagGen_sub_le_two _ _ _ _ _ _ _ _ _ _)
      (continuous_sum_finset _ fun k _ ↦ hterm_cont k x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g z _ ↦ by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm_le k g z))
      (integrable_sum_finset _ fun k _ ↦ hbk_int k)
      (Filter.Eventually.of_forall fun g z _ ↦ by
        have hd1 : HasDerivAt (fun w ↦ M w g - M 0 g)
            (isingSpin s₀ * ∑ k : ComplIdx B, canonicalSKMatrix 1 V g k.1 i *
              condSpinCovGen B (J_s z g) b k.1 l (Function.update τ₀ i s₀)) z := by
          convert (hasDerivAt_condMagGen_scale hi hlB
            (canonicalSKMatrix 1 V g) b τ₀ s₀ z).sub (hasDerivAt_const z (M 0 g)) using 1
          ring
        convert hd1.pow 2 using 1
        simp only [F_d, term, M, B, J_s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring)).2
    convert hd_int using 1
    have hterm_int : ∀ k : ComplIdx B, Integrable (term k x) (stdUpperGaussianMeasure n) :=
      fun k ↦ (hbk_int k).mono' (hterm_cont k x).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hterm_le k g x)
    change ψ' x = ∫ g, (∑ k : ComplIdx B, term k x g) ∂stdUpperGaussianMeasure n
    rw [integral_sum_finset _ fun k _ ↦ hterm_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let G (g : UpperTriIdx n → ℝ) : ℝ :=
      (M x g - M 0 g) * condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀)
    have hG_cont : Continuous G :=
      ((hM_cont.comp (continuous_const.prodMk continuous_id)).sub hM0_cont).mul (hcov_slice k x)
    have hderiv_G : ∀ (g : UpperTriIdx n → ℝ) (y₀ : ℝ),
        HasDerivAt (fun y ↦ G (Function.update g (r_k k) y))
          ((x * isingSpin s₀ * Real.sqrt (V k.1 i)) * I_k k x (Function.update g (r_k k) y₀))
          y₀ := by
      intro g y₀
      have hpair := hasDerivAt_coord_condMagGen_and_cov_update hi hlB hV b τ₀ s₀ x k g y₀ (hki k)
      have hJA : ∀ (z : UpperTriIdx n → ℝ) (r : Fin n), r ∉ B → ∀ a ∈ A,
          canonicalSKMatrix 1 V z r a = 0 := by
        intro z r _ a ha
        rcases eq_or_ne r a with rfl | hne
        · simp
        · rw [canonicalSKMatrix_apply_ne 1 hV.isSymm z hne]
          simp [V, scaleRowOutside_apply, V₀, zeroRowsCols_apply, ha]
      have hM0_const : ∀ y : ℝ,
          M 0 (Function.update g (r_k k) y) = M 0 (Function.update g (r_k k) y₀) := by
        intro y; dsimp only [M, J_s]
        rw [condMagGen_scale_zero_eq _ b hi hl hil (hJA _) τ₀ s₀,
          condMagGen_scale_zero_eq _ b hi hl hil (hJA _) τ₀ s₀]
        congr 1; ext a c; simp only [zeroRowsCols_apply]
        split_ifs with hac
        · rfl
        · have haB : a ∉ B := fun h ↦ hac (Or.inl h)
          have hcB : c ∉ B := fun h ↦ hac (Or.inr h)
          rcases eq_or_ne a c with rfl | hne
          · simp
          · have hai : a ≠ i := fun h ↦ haB (Finset.mem_insert.mpr (Or.inl h))
            have hci : c ≠ i := fun h ↦ hcB (Finset.mem_insert.mpr (Or.inl h))
            have hne_pair : upperIdxPair hne ≠ r_k k := by
              rintro hp; rcases (upperIdxPair_eq_iff hne (hki k)).mp hp with ⟨_, h⟩ | ⟨h, _⟩
              · exact hci h
              · exact hai h
            simp [canonicalSKMatrix_apply_ne 1 hV.isSymm _ hne, Function.update_of_ne hne_pair]
      have hd_sub : HasDerivAt (fun y ↦ M x (Function.update g (r_k k) y) -
            M 0 (Function.update g (r_k k) y))
          (x * Real.sqrt (V k.1 i) * isingSpin s₀ *
            condSpinCovGen B (J_s x (Function.update g (r_k k) y₀)) b k.1 l
              (Function.update τ₀ i s₀)) y₀ := by
        have hfn : (fun y ↦ M x (Function.update g (r_k k) y) -
              M 0 (Function.update g (r_k k) y)) =
            fun y ↦ M x (Function.update g (r_k k) y) - M 0 (Function.update g (r_k k) y₀) := by
          ext y; rw [hM0_const y]
        rw [hfn]; exact (hpair.1.sub (hasDerivAt_const y₀ _)).congr_deriv (by ring)
      exact (hd_sub.mul hpair.2).congr_deriv (by dsimp only [I_k]; ring)
    have hibp := integral_pi_gaussianReal_mul_coord (r_k k) hG_cont.measurable
      ((hIk_cont k x).const_mul (x * isingSpin s₀ * Real.sqrt (V k.1 i))).measurable
      (A := 4) (B := |x| * 1 * Real.sqrt (V k.1 i) * 12)
      (fun g ↦ by
        dsimp only [G]; rw [abs_mul]
        exact (mul_le_mul (abs_condMagGen_sub_le_two _ _ _ _ _ _ _ _ _ _)
          (abs_condSpinCovGen_le_two _ b k.2 hlB _) (abs_nonneg _) (by positivity)).trans
          (by norm_num))
      (fun g ↦ by
        rw [abs_mul, abs_mul, abs_mul, abs_isingSpin, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hIk_bdd k x g) (by positivity)) hderiv_G
    have hrew : term k x =
        fun g ↦ (2 * isingSpin s₀ * Real.sqrt (V k.1 i)) * (g (r_k k) * G g) := by
      ext g; simp only [term, G, r_k]
      rw [canonicalSKMatrix_apply_ne 1 hV.isSymm g (hki k), one_mul]; ring
    rw [hrew, stdUpperGaussianMeasure_def, integral_const_mul, hibp, integral_const_mul,
      ← mul_assoc]
    congr 1
    have hsq_spin : isingSpin s₀ * isingSpin s₀ = 1 := by simpa [sq] using isingSpin_sq s₀
    have hsq_V : Real.sqrt (V k.1 i) * Real.sqrt (V k.1 i) = V i k.1 := by
      rw [← sq, Real.sq_sqrt (hV.nonneg k.1 i), hV.isSymm.apply k.1 i]
    calc 2 * x * V i k.1 = 2 * x * (isingSpin s₀ * isingSpin s₀) *
            (Real.sqrt (V k.1 i) * Real.sqrt (V k.1 i)) := by rw [hsq_spin, hsq_V, mul_one]
      _ = _ := by ring
  let R := t * cRow S
  have hR_nonneg : 0 ≤ R := mul_nonneg ht.nonneg hK.cRow_nonneg
  have hexp_lt_two : Real.exp R < 2 :=
    (Real.exp_lt_exp.mpr ht.mul_cRow_lt).trans_eq (Real.exp_log two_pos)
  have hK_pos : 0 < K n := hK.isSparsityScale.pos hn
  have hC_var_pos : 0 < C_var :=
    div_pos (by nlinarith [hK.cs_pos, ht.nonneg]) (sub_pos.mpr hexp_lt_two)
  let M_cov := 2 * C_var / K n
  have hM_nonneg : 0 ≤ M_cov := div_nonneg (mul_nonneg (by positivity) hC_var_pos.le) hK_pos.le
  have hineq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ψ' x ≤ 2 * x * (3 * V i l + R * M_cov + R * ψ x) := by
    intro x hx
    let l_sub : ComplIdx B := ⟨l, hlB⟩
    have hsplit : ψ' x =
        2 * x * V i l * (∫ g, I_k l_sub x g ∂stdUpperGaussianMeasure n) +
        ∑ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ l),
          2 * x * V i k.1 * (∫ g, I_k k x g ∂stdUpperGaussianMeasure n) := by
      simp only [ψ']; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l_sub)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp [Finset.mem_erase, l_sub, Subtype.ext_iff]
    rw [hsplit]
    have hl_term : 2 * x * V i l * (∫ g, I_k l_sub x g ∂stdUpperGaussianMeasure n) ≤
        2 * x * (3 * V i l) := by
      have hint_l : ∫ g, I_k l_sub x g ∂stdUpperGaussianMeasure n ≤ 3 := by
        calc ∫ g, I_k l_sub x g ∂stdUpperGaussianMeasure n
            ≤ ∫ _g, (3 : ℝ) ∂stdUpperGaussianMeasure n := by
              refine integral_mono (hIk_int l_sub x) (integrable_const 3) fun g ↦ ?_
              simp only [I_k, l_sub]
              have hm_s := abs_condMagGen_le_one B (J_s x g) b l (Function.update τ₀ i s₀)
              have hm_0 := abs_condMagGen_le_one B (J_s 0 g) b l (Function.update τ₀ i s₀)
              change |M x g| ≤ 1 at hm_s
              change |M 0 g| ≤ 1 at hm_0
              change condSpinCovGen B (J_s x g) b l l (Function.update τ₀ i s₀) ^ 2 -
                  2 * (M x g - M 0 g) *
                    (M x g * condSpinCovGen B (J_s x g) b l l (Function.update τ₀ i s₀)) ≤ 3
              rw [condSpinCovGen_self (J_s x g) b hlB (Function.update τ₀ i s₀)]
              change (1 - M x g ^ 2) ^ 2 - 2 * (M x g - M 0 g) * (M x g * (1 - M x g ^ 2)) ≤ 3
              have h1m0 : 0 ≤ 1 - M x g ^ 2 := by nlinarith [abs_le.mp hm_s]
              have h1m1 : 1 - M x g ^ 2 ≤ 1 := by linarith [sq_nonneg (M x g)]
              have hsq1 : (1 - M x g ^ 2) ^ 2 ≤ 1 := by nlinarith
              have h2m : -2 * M x g ^ 2 + 2 * M 0 g * M x g ≤ 1 := by
                nlinarith [abs_le.mp hm_s, abs_le.mp hm_0, sq_nonneg (2 * M x g - M 0 g)]
              have hquad : (1 - M x g ^ 2) * (-2 * M x g ^ 2 + 2 * M 0 g * M x g) ≤ 1 := by
                rcases le_or_gt 0 (-2 * M x g ^ 2 + 2 * M 0 g * M x g) with hp | hn'
                · exact (mul_le_mul h1m1 h2m hp zero_le_one).trans_eq (one_mul 1)
                · exact (mul_nonpos_of_nonneg_of_nonpos h1m0 hn'.le).trans zero_le_one
              have hid : (1 - M x g ^ 2) ^ 2 - 2 * (M x g - M 0 g) * (M x g * (1 - M x g ^ 2)) =
                  (1 - M x g ^ 2) ^ 2 + (1 - M x g ^ 2) * (-2 * M x g ^ 2 + 2 * M 0 g * M x g) := by
                ring
              rw [hid]; linarith
          _ = 3 := by simp
      calc 2 * x * V i l * (∫ g, I_k l_sub x g ∂stdUpperGaussianMeasure n)
          ≤ 2 * x * V i l * 3 :=
            mul_le_mul_of_nonneg_left hint_l (mul_nonneg (by linarith [hx.1]) (hV.nonneg i l))
        _ = 2 * x * (3 * V i l) := by ring
    have hrest_term : (∑ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ l),
          2 * x * V i k.1 * (∫ g, I_k k x g ∂stdUpperGaussianMeasure n)) ≤
        2 * x * (R * M_cov + R * ψ x) := by
      have hk_le : ∀ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ l),
          ∫ g, I_k k x g ∂stdUpperGaussianMeasure n ≤ M_cov + ψ x := by
        intro k hk_mem
        have hkl : k.1 ≠ l := (Finset.mem_filter.mp hk_mem).2
        have hl_ins : l ∉ insert k.1 B := Finset.mem_insert.not.mpr (not_or.mpr ⟨hkl.symm, hlB⟩)
        let d_k (g : UpperTriIdx n → ℝ) : ℝ :=
          deltaOp k.1 (condMagGen (insert k.1 B) (J_s x g) b l)
            (Function.update (Function.update τ₀ i s₀) k.1 false)
        have hpt : ∀ g : UpperTriIdx n → ℝ, I_k k x g ≤ 2 * d_k g ^ 2 + (M x g - M 0 g) ^ 2 := by
          intro g; simp only [I_k]
          have hcov_le_d : condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀) ^ 2 ≤
              d_k g ^ 2 := by
            have hupd_eq : deltaOp k.1 (condMagGen (insert k.1 B) (J_s x g) b l)
                (Function.update τ₀ i s₀) = d_k g := by
              simp only [d_k, deltaOp_def, Function.update_idem]
            rw [← hupd_eq]
            exact condSpinCovGen_sq_le_deltaOp_sq
              (isSymm_scaleRowOutside B i x (isSymm_canonicalSKMatrix 1 V g)) b k.2 hlB hkl _
          have hmk := abs_condMagGen_le_one B (J_s x g) b k.1 (Function.update τ₀ i s₀)
          have hsq_mk : (condMagGen B (J_s x g) b k.1 (Function.update τ₀ i s₀) *
                condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀)) ^ 2 ≤
              condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀) ^ 2 := by
            rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp hmk])
          have hcs := sq_nonneg ((M x g - M 0 g) +
            condMagGen B (J_s x g) b k.1 (Function.update τ₀ i s₀) *
              condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀))
          change condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀) ^ 2 -
              2 * (M x g - M 0 g) * (condMagGen B (J_s x g) b k.1 (Function.update τ₀ i s₀) *
                condSpinCovGen B (J_s x g) b k.1 l (Function.update τ₀ i s₀)) ≤ _
          linarith
        have hdk_int : Integrable (fun g ↦ d_k g ^ 2) (stdUpperGaussianMeasure n) := by
          have hcm : ∀ τ₁, Continuous fun g ↦ condMagGen (insert k.1 B) (J_s x g) b l τ₁ :=
            fun τ₁ ↦ continuous_condMagGen_param (insert k.1 B)
              (continuous_scaleRowOutside_slice B i x V) hl_ins τ₁
          have hdc : Continuous d_k := by
            simp only [d_k, deltaOp_def]; exact continuous_const.mul ((hcm _).sub (hcm _))
          exact integrable_sq_of_abs_le hdc.measurable zero_le_one fun g ↦
            abs_deltaOp_le k.1 (abs_condMagGen_le_one _ _ b l) _
        have hF_int : Integrable (fun g ↦ (M x g - M 0 g) ^ 2) (stdUpperGaussianMeasure n) :=
          integrable_sq_of_abs_le
            ((hM_cont.comp (continuous_const.prodMk continuous_id)).sub hM0_cont).measurable
            (by positivity) fun g ↦ abs_condMagGen_sub_le_two _ _ _ _ _ _ _ _ _ _
        have hdk_bound : ∫ g, d_k g ^ 2 ∂stdUpperGaussianMeasure n ≤ C_var / K n := by
          let V' := scaleRowOutside B i (x ^ 2) V
          have hV' := isVarianceProfile_scaleRowOutside B i (sq_nonneg x) hV
          have hV'_le : ∀ a c : Fin n, V' a c ≤ t * S n a c := fun a c ↦
            (scaleRowOutside_le B i (pow_le_one₀ hx.1.le hx.2.le) hV a c).trans (hV_le a c)
          have hrew : ∀ g, J_s x g = canonicalSKMatrix 1 V' g :=
            fun g ↦ (canonicalSKMatrix_scaleRowOutside_sq B i hx.1.le hV g).symm
          simp_rw [d_k, hrew]
          exact delta_condMag_sq_le hK ht _ hn hV' hV'_le k.2 hlB hkl rfl b _
        calc ∫ g, I_k k x g ∂stdUpperGaussianMeasure n
            ≤ ∫ g, (2 * d_k g ^ 2 + (M x g - M 0 g) ^ 2) ∂stdUpperGaussianMeasure n :=
              integral_mono (hIk_int k x) ((hdk_int.const_mul 2).fun_add hF_int) hpt
          _ = 2 * (∫ g, d_k g ^ 2 ∂stdUpperGaussianMeasure n) + ψ x := by
              rw [integral_add (hdk_int.const_mul 2) hF_int, integral_const_mul]
          _ ≤ 2 * (C_var / K n) + ψ x := by linarith
          _ = M_cov + ψ x := by simp only [M_cov]; ring
      have hMψ_nn : 0 ≤ M_cov + ψ x := add_nonneg hM_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      calc (∑ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ l),
              2 * x * V i k.1 * (∫ g, I_k k x g ∂stdUpperGaussianMeasure n))
          ≤ ∑ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ l),
              2 * x * V i k.1 * (M_cov + ψ x) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hk_le k hk)
              (mul_nonneg (by linarith [hx.1]) (hV.nonneg i k.1))
        _ = 2 * x * (∑ k ∈ Finset.univ.filter (fun k : ComplIdx B ↦ k.1 ≠ l), V i k.1) *
              (M_cov + ψ x) := by rw [← Finset.sum_mul]; congr 1; rw [Finset.mul_sum]
        _ ≤ 2 * x * R * (M_cov + ψ x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (sum_compl_le_mul_cRow hK ht.nonneg hn hV hV_le B i _) (by linarith [hx.1])) hMψ_nn
        _ = 2 * x * (R * M_cov + R * ψ x) := by ring
    linarith
  have hgron := quad_linear_gronwall_bound (mul_nonneg (by positivity) (hV.nonneg i l))
    hR_nonneg hψ0 hψ_cont hψ_deriv hineq
  have hVil : V i l ≤ t * Cs / K n :=
    (hV_le i l).trans (mul_le_mul_of_nonneg_left (hK.entry_le hn i l) ht.nonneg) |>.trans_eq
      (by ring)
  have hexp_ge_one : 1 ≤ Real.exp R := Real.one_le_exp hR_nonneg
  have hterm1 : Real.exp R * (3 * V i l) ≤ 2 * (3 * (t * Cs / K n)) := by
    have hnn : 0 ≤ 3 * V i l := mul_nonneg (by positivity) (hV.nonneg i l)
    have hnn2 : 0 ≤ t * Cs / K n := div_nonneg (mul_nonneg ht.nonneg hK.cs_pos.le) hK_pos.le
    nlinarith
  have hterm2 : (Real.exp R - 1) * M_cov ≤ 1 * M_cov :=
    mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
  have hrew_M : ∀ g : UpperTriIdx n → ℝ,
      condMagGen (insert i A) (scaleRowOutside (insert i A) i s_end
          (canonicalSKMatrix 1 ((u * t) • zeroRowsCols A (S n)) g)) b l
          (Function.update τ₀ i s₀) -
        condMagGen (insert i A) (scaleRowOutside (insert i A) i 0
          (canonicalSKMatrix 1 ((u * t) • zeroRowsCols A (S n)) g)) b l
          (Function.update τ₀ i s₀) = M 1 g - M 0 g := by
    intro g
    have hs_scale : scaleRowOutside B i s_end (canonicalSKMatrix 1 V₀ g) = J_s 1 g := by
      dsimp only [J_s]; rw [scaleRowOutside_one]
      exact (canonicalSKMatrix_scaleRowOutside_sq B i hs_end.1 hV₀ g).symm
    have h0_scale : scaleRowOutside B i 0 (canonicalSKMatrix 1 V₀ g) = J_s 0 g := by
      ext a c; dsimp only [J_s]; simp only [scaleRowOutside_apply]
      split_ifs with hcond
      · rw [zero_mul, zero_mul]
      · rcases eq_or_ne a c with rfl | hne
        · simp
        · rw [canonicalSKMatrix_apply_ne 1 hV.isSymm g hne,
            canonicalSKMatrix_apply_ne 1 hV₀.isSymm g hne]
          have hV_eq : V a c = V₀ a c := by
            simp only [V, scaleRowOutside_apply, ite_eq_right_iff]
            exact fun h ↦ False.elim (hcond h)
          rw [hV_eq]
    dsimp only [M, B, V₀] at hs_scale h0_scale ⊢; rw [hs_scale, h0_scale]
  simp_rw [hrew_M]
  calc ψ 1 ≤ Real.exp R * (3 * V i l) + (Real.exp R - 1) * M_cov := hgron
    _ ≤ 2 * (3 * (t * Cs / K n)) + 1 * M_cov := add_le_add hterm1 hterm2
    _ = C_step / K n := by simp only [C_step, M_cov]; ring

/-- **Lemma 7, Part 2** (cavity form, `arxiv.tex`, lines 575--577 and 708--711):
under Assumptions 1 and 2 (including $t = 0$), there exists $C > 0$
depending only on $\boldsymbol{C}_s$, $\boldsymbol{C}_{\mathrm{row}}$, and $t$ such that for all
$n > 0$, $u \in [0, 1]$, $q \in \mathbb{R}_+^n$, $(W, \eta)$ satisfying `IsInterpolatedSKField`,
$A \subseteq [n]$, and distinct $i, l \notin A$,
$\mathbb{E}[(m_{(A), l} - m_{(A \cup \{i\}), l})^2] \le C / K_n$. -/
theorem lemma_preTAP_remove_cavity {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η)
      (A : Finset (Fin n)) {i l : Fin n} (_hi : i ∉ A) (_hl : l ∉ A) (_hil : l ≠ i),
      ∫ ω, (interpCavityMag u A (W ω) h (η ω) l -
        interpCavityMag u (insert i A) (W ω) h (η ω) l) ^ 2 ∂P ≤ C / K n := by
  let C_var := (6 * Cs * t + 1) / (2 - Real.exp (t * cRow S))
  let C_step := 6 * Cs * t + 2 * C_var
  have hexp_lt_two : Real.exp (t * cRow S) < 2 :=
    (Real.exp_lt_exp.mpr ht.mul_cRow_lt).trans_eq (Real.exp_log two_pos)
  have hC_var_pos : 0 < C_var :=
    div_pos (by nlinarith [hK.cs_pos, ht.nonneg]) (sub_pos.mpr hexp_lt_two)
  have hC_step_pos : 0 < C_step := by nlinarith [hK.cs_pos, ht.nonneg]
  refine ⟨2 * C_step, by positivity,
    fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI A {i l} hi hl hil ↦ ?_⟩
  have hS_vp := hK.isVarianceProfile hn
  refine integral_canonical_le_of_interpolated ht.nonneg hS_vp hq hI
    (F := fun W₀ η₀ ↦ (interpCavityMag u A W₀ h η₀ l -
      interpCavityMag u (insert i A) W₀ h η₀ l) ^ 2)
    (((continuous_interpCavityMag_pair u A h l).sub
      (continuous_interpCavityMag_pair u (insert i A) h l)).pow 2) (M := 4)
    (fun W₀ η₀ ↦ by
      rw [abs_pow]
      have hsub : |interpCavityMag u A W₀ h η₀ l - interpCavityMag u (insert i A) W₀ h η₀ l| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [abs_interpCavityMag_le_one u A W₀ h η₀ l,
          abs_interpCavityMag_le_one u (insert i A) W₀ h η₀ l])
      exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans (by norm_num))
    (fun ξ ↦ ?_)
  let B := insert i A
  have hlB : l ∉ B := by simp [B, Finset.mem_insert, hil, hl]
  let V₀ := (u * t) • zeroRowsCols A (S n)
  let b₀ : Fin n → ℝ :=
    fun r ↦ h + Real.sqrt (1 - u) * (if r ∈ A then 0 else canonicalSKField q ξ r)
  let τ₀ : Fin n → Bool := fun _ ↦ false
  let D (s₀ : Bool) (g : UpperTriIdx n → ℝ) : ℝ :=
    condMagGen B (scaleRowOutside B i 1 (canonicalSKMatrix 1 V₀ g)) b₀ l
        (Function.update τ₀ i s₀) -
      condMagGen B (scaleRowOutside B i 0 (canonicalSKMatrix 1 V₀ g)) b₀ l
        (Function.update τ₀ i s₀)
  have hpt : ∀ g : UpperTriIdx n → ℝ,
      (interpCavityMag u A (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l -
        interpCavityMag u B (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l) ^ 2 ≤
        (D true g) ^ 2 + (D false g) ^ 2 := by
    intro g
    rw [interpCavityMag_eq_condMagGen hu.1 ht.nonneg hS_vp g h (canonicalSKField q ξ) hl τ₀]
    have hconv := condMagGen_insert_eq_conv (isSymm_canonicalSKMatrix 1 V₀ g) b₀ hi hl hil τ₀
    set α := (1 + condMagGen A (canonicalSKMatrix 1 V₀ g) b₀ i τ₀) / 2
    have hB_t := interpCavityMag_insert_eq_condMagGen_scale_zero hu.1 ht.nonneg hS_vp g h
      (canonicalSKField q ξ) hi hl hil τ₀ true
    have hB_f := interpCavityMag_insert_eq_condMagGen_scale_zero hu.1 ht.nonneg hS_vp g h
      (canonicalSKField q ξ) hi hl hil τ₀ false
    have hdiff : condMagGen A (canonicalSKMatrix 1 V₀ g) b₀ l τ₀ -
          interpCavityMag u B (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l =
        α * D true g + (1 - α) * D false g := by
      rw [hconv.2.2]; dsimp only [D]; rw [scaleRowOutside_one]
      have h1 : α * condMagGen B (scaleRowOutside B i 0 (canonicalSKMatrix 1 V₀ g)) b₀ l
            (Function.update τ₀ i true) +
          (1 - α) * condMagGen B (scaleRowOutside B i 0 (canonicalSKMatrix 1 V₀ g)) b₀ l
            (Function.update τ₀ i false) =
          interpCavityMag u B (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l := by
        rw [← hB_t, ← hB_f]; ring
      linarith
    rw [hdiff]
    have hconv_sq : (α * D true g + (1 - α) * D false g) ^ 2 ≤
        α * (D true g) ^ 2 + (1 - α) * (D false g) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hconv.1 (sub_nonneg.mpr hconv.2.1))
        (sq_nonneg (D true g - D false g))]
    have hle1 := mul_le_mul_of_nonneg_right hconv.2.1 (sq_nonneg (D true g))
    have hle2 := mul_le_mul_of_nonneg_right (show 1 - α ≤ 1 by linarith [hconv.1])
      (sq_nonneg (D false g))
    linarith
  have hD_int : ∀ s₀ : Bool, Integrable (fun g ↦ (D s₀ g) ^ 2) (stdUpperGaussianMeasure n) := by
    intro s₀
    have hc1 := continuous_condMagGen_param B (b := b₀)
      (continuous_scaleRowOutside_slice B i 1 V₀) hlB (Function.update τ₀ i s₀)
    have hc0 := continuous_condMagGen_param B (b := b₀)
      (continuous_scaleRowOutside_slice B i 0 V₀) hlB (Function.update τ₀ i s₀)
    exact integrable_sq_of_abs_le (hc1.sub hc0).measurable (by positivity) fun g ↦
      abs_condMagGen_sub_le_two _ _ _ _ _ _ _ _ _ _
  have hslice_int : Integrable (fun g ↦
      (interpCavityMag u A (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l -
        interpCavityMag u B (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l) ^ 2)
      (stdUpperGaussianMeasure n) := by
    have hm : Measurable fun g ↦
        interpCavityMag u A (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l -
          interpCavityMag u B (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l :=
      ((continuous_interpCavityMag_pair u A h l).sub
        (continuous_interpCavityMag_pair u B h l)).measurable.comp
        ((measurable_canonicalSKMatrix t (S n)).prodMk measurable_const)
    refine integrable_sq_of_abs_le hm (by positivity) (M := 2) fun g ↦ ?_
    refine (abs_sub _ _).trans ?_
    linarith [abs_interpCavityMag_le_one u A
        (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l,
      abs_interpCavityMag_le_one u B (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l]
  have hstep_t := preTAP_remove_canonical_step hK ht hn hu A hi hl hil b₀ τ₀ true 1
    ⟨zero_le_one, le_rfl⟩
  have hstep_f := preTAP_remove_canonical_step hK ht hn hu A hi hl hil b₀ τ₀ false 1
    ⟨zero_le_one, le_rfl⟩
  calc ∫ g, (interpCavityMag u A (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l -
            interpCavityMag u B (canonicalSKMatrix t (S n) g) h (canonicalSKField q ξ) l) ^ 2
          ∂stdUpperGaussianMeasure n
      ≤ ∫ g, ((D true g) ^ 2 + (D false g) ^ 2) ∂stdUpperGaussianMeasure n :=
        integral_mono hslice_int ((hD_int true).fun_add (hD_int false)) hpt
    _ = (∫ g, (D true g) ^ 2 ∂stdUpperGaussianMeasure n) +
          (∫ g, (D false g) ^ 2 ∂stdUpperGaussianMeasure n) :=
        integral_add (hD_int true) (hD_int false)
    _ ≤ C_step / K n + C_step / K n := add_le_add hstep_t hstep_f
    _ = (2 * C_step) / K n := by ring

/-- **Lemma 7, Part 2** (`arxiv.tex`, lines 708--711): for all distinct
$i, l \in [n]$, $\mathbb{E}[(m_l - m_{(i), l})^2] \le C / K_n$. -/
theorem lemma_preTAP_remove {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {q : Fin n → ℝ} (_hq : ∀ r : Fin n, 0 ≤ q r)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) q P W η)
      {i l : Fin n} (_hil : l ≠ i),
      ∫ ω, (interpMag u (W ω) h (η ω) l -
        interpCavityMag u {i} (W ω) h (η ω) l) ^ 2 ∂P ≤ C / K n := by
  obtain ⟨C, hC, hbound⟩ := lemma_preTAP_remove_cavity hK ht h
  refine ⟨C, hC, fun {n} hn {u} hu {q} hq {Ω} _ {P} {W} {η} hI {i l} hil ↦ ?_⟩
  simpa [interpMag_eq_cavityMag_empty] using
    hbound hn hu hq hI ∅ (Finset.notMem_empty i) (Finset.notMem_empty l) hil

end Papers.arxiv_2604_25535
