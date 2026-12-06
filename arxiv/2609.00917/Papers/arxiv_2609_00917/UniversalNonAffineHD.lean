module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Alexa, "The Discrete Harmonic Center
   of a Quadrilateral", arXiv:2609.00917, https://arxiv.org/abs/2609.00917. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00917.HigherDimPolytopes

/-!
# No Universal Non-Affine `(d + 2)`-Data in Higher Dimensions (`d ≥ 2`)

Generalization of `no_universal_nonaffine_five_vertices` and `not_exists_universal_nonaffine_five`
from `d = 3` (`BipyramidPolytope.lean`) to arbitrary dimension `d ≥ 2` (`rippa_insertion.tex`,
Section 9 Discussion line `889`):

* For every `d ≥ 2` and every data vector `f : Fin (d + 2) → ℝ`, there exist `d + 2` pairwise
  distinct vertices `V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)` affinely spanning `ℝ^d` and an
  affine function `L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ` realizing `f` (`f i = L (V i)` for all
  `i : Fin (d + 2)`).

## Main declarations

* `Papers.arxiv_2609_00917.no_universal_nonaffine_vertices`.
* `Papers.arxiv_2609_00917.not_exists_universal_nonaffine`.

## Source correspondence

* `rippa_insertion.tex` (Section 9, Discussion line `889`): non-existence of a universal
  non-affine `(d + 2)`-vector for `d ≥ 2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_00917

private lemma euclid_single_eq {d : ℕ} (j i : Fin d) (r : ℝ) :
    (EuclideanSpace.single j r) i = if i = j then r else 0 := by
  simp

private lemma euclid_single_self {d : ℕ} (j : Fin d) (r : ℝ) :
    (EuclideanSpace.single j r) j = r := by
  simp

private lemma euclid_single_ne {d : ℕ} {j i : Fin d} (h : i ≠ j) (r : ℝ) :
    (EuclideanSpace.single j r) i = 0 := by
  simp [h]

/-- For any `d ≥ 2` and any data vector `f : Fin (d + 2) → ℝ`, there exist `d + 2` pairwise
distinct vertices `V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)` affinely spanning `ℝ^d` and an
affine function `L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ` such that `f i = L (V i)` for all `i`. -/
theorem no_universal_nonaffine_vertices {d : ℕ} (hd : 2 ≤ d) (f : Fin (d + 2) → ℝ) :
    ∃ (V : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
      Function.Injective V ∧ affineSpan ℝ (Set.range V) = ⊤ ∧ ∀ i : Fin (d + 2), f i = L (V i) := by
  let e₀ : Fin d := ⟨0, by omega⟩
  let e₁ : Fin d := ⟨1, by omega⟩
  have he01 : e₀ ≠ e₁ := by simp [Fin.ext_iff, e₀, e₁]
  by_cases hconst : ∀ i : Fin (d + 2), f i = f 0
  · let V : Fin (d + 2) → EuclideanSpace ℝ (Fin d) := fun i ↦
      if hi0 : (i : ℕ) = 0 then 0
      else if hi : (i : ℕ) < d + 1 then EuclideanSpace.single ⟨(i : ℕ) - 1, by omega⟩ 1
      else EuclideanSpace.single e₀ 1 + EuclideanSpace.single e₁ 1
    have hV0 : ∀ {i : Fin (d + 2)}, (i : ℕ) = 0 → V i = 0 := fun hi ↦ by
      dsimp only [V]; simp [hi]
    have hVmid : ∀ {i : Fin (d + 2)}, (i : ℕ) ≠ 0 → (hi : (i : ℕ) < d + 1) →
        V i = EuclideanSpace.single ⟨(i : ℕ) - 1, by omega⟩ 1 := fun h0 hl ↦ by
      dsimp only [V]; simp [h0, hl]
    have hVlast : ∀ {i : Fin (d + 2)}, (i : ℕ) ≠ 0 → ¬ (i : ℕ) < d + 1 →
        V i = EuclideanSpace.single e₀ 1 + EuclideanSpace.single e₁ 1 := fun h0 hl ↦ by
      dsimp only [V]; simp [h0, hl]
    have hV_inj : Function.Injective V := by
      intro a b hab
      by_cases ha0 : (a : ℕ) = 0 <;> by_cases hb0 : (b : ℕ) = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · rw [hV0 ha0] at hab
        by_cases hbl : (b : ℕ) < d + 1
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨(b : ℕ) - 1, by omega⟩) hab
          rw [hVmid hb0 hbl] at h; simp at h
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₀) hab
          rw [hVlast hb0 hbl] at h; simp [he01] at h
      · rw [hV0 hb0] at hab
        by_cases hal : (a : ℕ) < d + 1
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨(a : ℕ) - 1, by omega⟩) hab
          rw [hVmid ha0 hal] at h; simp at h
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₀) hab
          rw [hVlast ha0 hal] at h; simp [he01] at h
      · by_cases hal : (a : ℕ) < d + 1 <;> by_cases hbl : (b : ℕ) < d + 1
        · rw [hVmid ha0 hal, hVmid hb0 hbl] at hab
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨(a : ℕ) - 1, by omega⟩) hab
          have heq : (⟨(a : ℕ) - 1, by omega⟩ : Fin d) = ⟨(b : ℕ) - 1, by omega⟩ := by
            by_contra hne
            rw [euclid_single_self, euclid_single_ne hne] at h
            norm_num at h
          have hval := congrArg Fin.val heq; dsimp at hval
          exact Fin.ext (by omega)
        · rw [hVmid ha0 hal, hVlast hb0 hbl] at hab
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₀) hab
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₁) hab
          simp only [PiLp.add_apply, euclid_single_self, euclid_single_ne he01,
            euclid_single_ne he01.symm, add_zero, zero_add] at h0 h1
          have hq0 : e₀ = ⟨(a : ℕ) - 1, by omega⟩ := by
            by_contra hne; rw [euclid_single_ne hne] at h0; norm_num at h0
          rw [euclid_single_ne (by rw [← hq0]; exact he01.symm)] at h1
          norm_num at h1
        · rw [hVlast ha0 hal, hVmid hb0 hbl] at hab
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₀) hab
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₁) hab
          simp only [PiLp.add_apply, euclid_single_self, euclid_single_ne he01,
            euclid_single_ne he01.symm, add_zero, zero_add] at h0 h1
          have hq0 : e₀ = ⟨(b : ℕ) - 1, by omega⟩ := by
            by_contra hne; rw [euclid_single_ne hne] at h0; norm_num at h0
          rw [euclid_single_ne (by rw [← hq0]; exact he01.symm)] at h1
          norm_num at h1
        · exact Fin.ext (by omega)
    have hV_span : affineSpan ℝ (Set.range V) = ⊤ := by
      rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
        (Set.range_nonempty _), eq_top_iff]
      intro v _
      have hk_eq : ∀ k : Fin d, V ⟨k.1 + 1, by omega⟩ -ᵥ V 0 = EuclideanSpace.single k 1 :=
        fun k ↦ by
          have hk0 : (⟨k.1 + 1, by omega⟩ : Fin (d + 2)).1 ≠ 0 := by dsimp; omega
          have hkl : (⟨k.1 + 1, by omega⟩ : Fin (d + 2)).1 < d + 1 := by dsimp; omega
          rw [vsub_eq_sub, hV0 (Fin.val_zero _), hVmid hk0 hkl, sub_zero]
          have hidx : (⟨(⟨k.1 + 1, by omega⟩ : Fin (d + 2)).1 - 1, by omega⟩ : Fin d) = k :=
            Fin.ext (by simp)
          rw [hidx]
      have hv : v = ∑ k : Fin d, v k • (V ⟨k.1 + 1, by omega⟩ -ᵥ V 0) := by
        simp_rw [hk_eq]
        ext i; simp [Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _))
    exact ⟨V, AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (f 0), hV_inj, hV_span, hconst⟩
  · push Not at hconst
    obtain ⟨i₁, hi₁⟩ := hconst
    have hi₁0 : i₁ ≠ 0 := fun h ↦ hi₁ (h ▸ rfl)
    let j₁ : Fin (d + 2) := ⟨1, by omega⟩
    let σ : Equiv.Perm (Fin (d + 2)) := Equiv.swap i₁ j₁
    let g : Fin (d + 2) → ℝ := f ∘ σ.symm
    have hj1_ne0 : j₁ ≠ 0 := by simp [j₁]
    have hg0 : g 0 = f 0 := by
      change f ((Equiv.swap i₁ j₁) 0) = f 0
      rw [Equiv.swap_apply_of_ne_of_ne hi₁0.symm hj1_ne0.symm]
    have hg1 : g j₁ = f i₁ := by change f ((Equiv.swap i₁ j₁) j₁) = f i₁; simp
    have hg10 : g j₁ ≠ g 0 := by rw [hg1, hg0]; exact hi₁
    let W : Fin (d + 2) → EuclideanSpace ℝ (Fin d) := fun j ↦
      g j • EuclideanSpace.single e₀ 1 +
      if hj : (j : ℕ) < 2 then 0
      else if hj' : (j : ℕ) < d + 1 then EuclideanSpace.single ⟨(j : ℕ) - 1, by omega⟩ 1
      else (2 : ℝ) • EuclideanSpace.single e₁ 1
    have hW_low : ∀ {j : Fin (d + 2)}, (j : ℕ) < 2 → W j = g j • EuclideanSpace.single e₀ 1 :=
      fun hj ↦ by dsimp only [W]; simp [hj]
    have hW_mid : ∀ {j : Fin (d + 2)}, ¬ (j : ℕ) < 2 → (hj' : (j : ℕ) < d + 1) →
        W j = g j • EuclideanSpace.single e₀ 1 + EuclideanSpace.single ⟨(j : ℕ) - 1, by omega⟩ 1 :=
      fun hj hj' ↦ by dsimp only [W]; simp [hj, hj']
    have hW_last : ∀ {j : Fin (d + 2)}, ¬ (j : ℕ) < 2 → ¬ (j : ℕ) < d + 1 →
        W j = g j • EuclideanSpace.single e₀ 1 + (2 : ℝ) • EuclideanSpace.single e₁ 1 :=
      fun hj hj' ↦ by dsimp only [W]; simp [hj, hj']
    have hW_e0 : ∀ j : Fin (d + 2), (W j) e₀ = g j := fun j ↦ by
      by_cases hj : (j : ℕ) < 2
      · rw [hW_low hj]; simp
      · by_cases hj' : (j : ℕ) < d + 1
        · rw [hW_mid hj hj']
          have hne : e₀ ≠ ⟨(j : ℕ) - 1, by omega⟩ := by simp [Fin.ext_iff, e₀]; omega
          simp [hne]
        · rw [hW_last hj hj']; simp [he01]
    have hW_inj : Function.Injective W := by
      intro a b hab
      by_cases ha2 : (a : ℕ) < 2 <;> by_cases hb2 : (b : ℕ) < 2
      · by_cases ha0 : (a : ℕ) = 0 <;> by_cases hb0 : (b : ℕ) = 0
        · exact Fin.ext (ha0.trans hb0.symm)
        · have ha' : a = 0 := Fin.ext ha0
          have hb' : b = j₁ := Fin.ext (by change (b : ℕ) = 1; omega)
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₀) hab
          rw [hW_e0, hW_e0, ha', hb'] at h; exact absurd h.symm hg10
        · have ha' : a = j₁ := Fin.ext (by change (a : ℕ) = 1; omega)
          have hb' : b = 0 := Fin.ext hb0
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₀) hab
          rw [hW_e0, hW_e0, ha', hb'] at h; exact absurd h hg10
        · exact Fin.ext (by omega)
      · by_cases hbl : (b : ℕ) < d + 1
        · rw [hW_low ha2, hW_mid hb2 hbl] at hab
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨(b : ℕ) - 1, by omega⟩) hab
          have hne0 : (⟨(b : ℕ) - 1, by omega⟩ : Fin d) ≠ e₀ := by simp [Fin.ext_iff, e₀]; omega
          simp [hne0] at h
        · rw [hW_low ha2, hW_last hb2 hbl] at hab
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₁) hab
          simp [he01.symm] at h
      · by_cases hal : (a : ℕ) < d + 1
        · rw [hW_mid ha2 hal, hW_low hb2] at hab
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨(a : ℕ) - 1, by omega⟩) hab
          have hne0 : (⟨(a : ℕ) - 1, by omega⟩ : Fin d) ≠ e₀ := by simp [Fin.ext_iff, e₀]; omega
          simp [hne0] at h
        · rw [hW_last ha2 hal, hW_low hb2] at hab
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₁) hab
          simp [he01.symm] at h
      · by_cases hal : (a : ℕ) < d + 1 <;> by_cases hbl : (b : ℕ) < d + 1
        · rw [hW_mid ha2 hal, hW_mid hb2 hbl] at hab
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨(a : ℕ) - 1, by omega⟩) hab
          have hne0 : (⟨(a : ℕ) - 1, by omega⟩ : Fin d) ≠ e₀ := by simp [Fin.ext_iff, e₀]; omega
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            euclid_single_ne hne0, mul_zero, zero_add] at h
          have heq : (⟨(a : ℕ) - 1, by omega⟩ : Fin d) = ⟨(b : ℕ) - 1, by omega⟩ := by
            by_contra hne
            rw [euclid_single_self, euclid_single_ne hne] at h
            norm_num at h
          have hval := congrArg Fin.val heq; dsimp at hval
          exact Fin.ext (by omega)
        · rw [hW_mid ha2 hal, hW_last hb2 hbl] at hab
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₁) hab
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            euclid_single_ne he01.symm, mul_zero, zero_add, euclid_single_self, mul_one] at h
          rw [euclid_single_eq] at h
          split_ifs at h <;> norm_num at h
        · rw [hW_last ha2 hal, hW_mid hb2 hbl] at hab
          have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₁) hab
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            euclid_single_ne he01.symm, mul_zero, zero_add, euclid_single_self, mul_one] at h
          rw [euclid_single_eq] at h
          split_ifs at h <;> norm_num at h
        · exact Fin.ext (by omega)
    have hW_span : affineSpan ℝ (Set.range W) = ⊤ := by
      rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
        (Set.range_nonempty _), eq_top_iff]
      intro v _
      have h0_2 : ((0 : Fin (d + 2)) : ℕ) < 2 := by simp
      have hj1_2 : (j₁ : ℕ) < 2 := by change (1 : ℕ) < 2; omega
      have he0_mem : EuclideanSpace.single e₀ (1 : ℝ) ∈ vectorSpan ℝ (Set.range W) := by
        have hdiff : W j₁ -ᵥ W 0 = (g j₁ - g 0) • EuclideanSpace.single e₀ (1 : ℝ) := by
          rw [vsub_eq_sub, hW_low hj1_2, hW_low h0_2, sub_smul]
        have hsub : W j₁ -ᵥ W 0 ∈ vectorSpan ℝ (Set.range W) :=
          vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)
        rw [hdiff] at hsub
        have hsm := Submodule.smul_mem _ (g j₁ - g 0)⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hg10), one_smul] at hsm
      have he_mem : ∀ k : Fin d, EuclideanSpace.single k (1 : ℝ) ∈ vectorSpan ℝ (Set.range W) := by
        intro k
        by_cases hk0 : k = e₀
        · exact hk0 ▸ he0_mem
        · have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
          let j : Fin (d + 2) := ⟨k.1 + 1, by omega⟩
          have hj2 : ¬ (j : ℕ) < 2 := by dsimp [j]; omega
          have hjl : (j : ℕ) < d + 1 := by dsimp [j]; omega
          have hk_eq : (⟨(j : ℕ) - 1, by omega⟩ : Fin d) = k := Fin.ext (by simp [j])
          have hj_diff : W j -ᵥ W 0 =
              (g j - g 0) • EuclideanSpace.single e₀ 1 + EuclideanSpace.single k 1 := by
            rw [vsub_eq_sub, hW_mid hj2 hjl, hW_low h0_2, hk_eq]
            module
          have hsub : W j -ᵥ W 0 ∈ vectorSpan ℝ (Set.range W) :=
            vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)
          have hek : EuclideanSpace.single k (1 : ℝ) =
              (W j -ᵥ W 0) - (g j - g 0) • EuclideanSpace.single e₀ 1 := by
            rw [hj_diff]; module
          rw [hek]
          exact Submodule.sub_mem _ hsub (Submodule.smul_mem _ _ he0_mem)
      have hv : v = ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (he_mem k)
    refine ⟨W ∘ σ, innerAffineMap (EuclideanSpace.single e₀ 1) 0, hW_inj.comp σ.injective, ?_,
      fun i ↦ ?_⟩
    · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hW_span]
    · simp only [Function.comp_apply, innerAffineMap_apply, add_zero,
        EuclideanSpace.inner_single_left, hW_e0]
      simp [g]

/-- Corollary for arbitrary dimension `d ≥ 2`: there is no universal data vector `f : Fin (d + 2)
→ ℝ` that is non-affine on every affinely spanning `(d + 2)`-tuple of distinct points in `ℝ^d`. -/
theorem not_exists_universal_nonaffine {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ f : Fin (d + 2) → ℝ, ∀ V : Fin (d + 2) → EuclideanSpace ℝ (Fin d),
      Function.Injective V → affineSpan ℝ (Set.range V) = ⊤ →
        WithLp.toLp 2 f ∉ affineSubspaceHD d V := by
  rintro ⟨f, hf⟩
  obtain ⟨V, L, hinj, hspan, hL⟩ := no_universal_nonaffine_vertices hd f
  exact hf V hinj hspan (mem_affineSubspaceHD_iff.mpr ⟨L, hL⟩)

end Papers.arxiv_2609_00917
