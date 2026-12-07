module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import TauCeti.RepresentationTheory.CharacterTable.Table

import PaperLib.RepresentationTheory.Character.GroupFourier

/-!
# Babai's Spectrum Formula and Hoffman's Weighted Coclique Bound

This module formalizes the spectral graph theory background from Section 2.2 of
`arXiv:2610.38472v3`:

1. **Group-difference matrices and Babai's spectrum formula**: For a weight function `w : G → R`
   on a group `G`, `groupDiffMatrix w` has `(x, y)`-entry `w (x * y⁻¹)`. When `G` is finite and
   `w : G → ℝ` is symmetric (`IsSymmGroupWeight w`) and conjugation-invariant, the real spectrum of
   `groupDiffMatrix w` consists of the real character sums
   `E_w(θ) = θ(1)⁻¹ * ∑ g, θ(g) * w(g)` (`charEigenvalue w θ`) as `θ` ranges over
   `TauCeti.irreducibleCharacters ℂ G`.
2. **Edge-pair weights and Hoffman's weighted coclique bound**: Real weights on unordered distinct
   vertex pairs `{e : Sym2 V // ¬ e.IsDiag} → ℝ` embed into `SimpleGraph.weightedAdjSet` via
   `pairWeightMatrix`, yielding the upper bound `|S| ≤ |V| / d` (and `Γ.indepNum ≤ |V| / d`)
   whenever `w` is adjacent, `(d - 1)`-regular (`0 < d`), and has real spectrum bounded below by
   `-1`, along with the symmetric group-weight specialization `symmGroupPairWeight`.

## Main declarations

* `Papers.arxiv_2610_38472.IsSymmGroupWeight`, `Papers.arxiv_2610_38472.groupDiffMatrix`,
  `Papers.arxiv_2610_38472.charEigenvalue`,
  `Papers.arxiv_2610_38472.spectrum_real_groupDiffMatrix`,
  `Papers.arxiv_2610_38472.image_ofReal_spectrum_real_groupDiffMatrix`.
* `Papers.arxiv_2610_38472.IsAdjacentPairWeight`,
  `Papers.arxiv_2610_38472.IsRegularPairWeight`,
  `Papers.arxiv_2610_38472.pairWeightMatrix`,
  `Papers.arxiv_2610_38472.symmGroupPairWeight`,
  `Papers.arxiv_2610_38472.card_le_div_of_isIndepSet_of_weightedAdjSet`,
  `Papers.arxiv_2610_38472.indepNum_le_div_of_weightedAdjSet`,
  `Papers.arxiv_2610_38472.card_le_div_of_isIndepSet_of_pairWeight`,
  `Papers.arxiv_2610_38472.indepNum_le_div_of_pairWeight`.

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 2.2, `\label{Babai}`: `groupDiffMatrix`, `IsSymmGroupWeight`, `charEigenvalue`,
  `im_charEigenvalue_eq_zero`, `spectrum_real_groupDiffMatrix`,
  `image_ofReal_spectrum_real_groupDiffMatrix`.
* Section 2.2, `\label{Hoffman}`: `IsAdjacentPairWeight`, `IsRegularPairWeight`,
  `pairWeightMatrix`, `card_le_div_of_isIndepSet_of_weightedAdjSet`,
  `indepNum_le_div_of_weightedAdjSet`, `card_le_div_of_isIndepSet_of_pairWeight`,
  `indepNum_le_div_of_pairWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_38472

open scoped Finset Matrix

/-! ### 1. Group-Difference Matrices and Symmetric Weights -/

section GroupDiffMatrix

variable {G R : Type*}

/-- A function `w : G → R` on a type with inversion is symmetric if `w g⁻¹ = w g` for all `g`. -/
def IsSymmGroupWeight [Inv G] (w : G → R) : Prop :=
  ∀ g : G, w g⁻¹ = w g

/-- Definitional expansion of `IsSymmGroupWeight`. -/
theorem isSymmGroupWeight_def [Inv G] (w : G → R) :
    IsSymmGroupWeight w ↔ ∀ g : G, w g⁻¹ = w g := by
  rw [IsSymmGroupWeight]

@[simp, grind =]
theorem isSymmGroupWeight_iff [Inv G] {w : G → R} :
    IsSymmGroupWeight w ↔ ∀ g : G, w g⁻¹ = w g := by
  rw [IsSymmGroupWeight]

variable [Group G]

/-- The group-difference matrix on `G` attached to `w : G → R`, whose `(x, y)`-entry is
`w (x * y⁻¹)`. -/
def groupDiffMatrix (w : G → R) : Matrix G G R :=
  Matrix.of fun x y ↦ w (x * y⁻¹)

/-- Definitional expansion of `groupDiffMatrix`. -/
theorem groupDiffMatrix_def (w : G → R) :
    groupDiffMatrix w = Matrix.of fun x y ↦ w (x * y⁻¹) := by
  rw [groupDiffMatrix]

@[simp, grind =]
theorem groupDiffMatrix_apply (w : G → R) (x y : G) :
    groupDiffMatrix w x y = w (x * y⁻¹) := by
  rw [groupDiffMatrix]
  rfl

/-- If `w 1 = 0`, then every diagonal entry of `groupDiffMatrix w` vanishes. -/
theorem groupDiffMatrix_apply_self [Zero R] {w : G → R} (hw1 : w 1 = 0) (x : G) :
    groupDiffMatrix w x x = 0 := by
  simp [hw1]

/-- `groupDiffMatrix w` is symmetric if and only if `w` is a symmetric group weight. -/
@[simp, grind =]
theorem isSymm_groupDiffMatrix_iff {w : G → R} :
    (groupDiffMatrix w).IsSymm ↔ IsSymmGroupWeight w := by
  refine ⟨fun h g ↦ ?_, fun h ↦ Matrix.IsSymm.ext fun x y ↦ ?_⟩
  · have h1 := congr_fun (congr_fun h.eq g) 1
    simpa only [Matrix.transpose_apply, groupDiffMatrix_apply, one_mul, inv_one, mul_one] using h1
  · rw [groupDiffMatrix_apply, groupDiffMatrix_apply, show y * x⁻¹ = (x * y⁻¹)⁻¹ by group]
    exact h (x * y⁻¹)

/-- Every column sum of `groupDiffMatrix w` equals `∑ g, w g`. -/
theorem sum_groupDiffMatrix_left [Fintype G] [AddCommMonoid R] (w : G → R) (j : G) :
    (∑ i : G, groupDiffMatrix w i j) = ∑ g : G, w g := by
  rw [groupDiffMatrix_def]
  exact Fintype.sum_equiv (Equiv.mulRight j⁻¹) _ _ fun _ ↦ rfl

/-- Every row sum of `groupDiffMatrix w` equals `∑ g, w g`. -/
theorem sum_groupDiffMatrix_right [Fintype G] [AddCommMonoid R] (w : G → R) (i : G) :
    (∑ j : G, groupDiffMatrix w i j) = ∑ g : G, w g := by
  rw [groupDiffMatrix_def]
  exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft i)) _ _ fun _ ↦ rfl

end GroupDiffMatrix

section GroupDiffWeightedAdj

variable {G : Type*} [Group G]

/-- On a normal Cayley graph `SimpleGraph.mulCayley D` (where `D` is conjugation-invariant), any
symmetric real group weight `w` vanishing at `1` and supported in `D` yields a weighted adjacency
matrix in `(SimpleGraph.mulCayley D).weightedAdjSet`. -/
theorem groupDiffMatrix_mem_weightedAdjSet_mulCayley {D : Set G} {w : G → ℝ}
    (hw : IsSymmGroupWeight w) (hw1 : w 1 = 0)
    (hD : ∀ g ∈ D, ∀ h : G, h * g * h⁻¹ ∈ D) (hsupp : ∀ g : G, w g ≠ 0 → g ∈ D) :
    groupDiffMatrix w ∈ (SimpleGraph.mulCayley D).weightedAdjSet := by
  refine ⟨isSymm_groupDiffMatrix_iff.mpr hw, groupDiffMatrix_apply_self hw1, ?_⟩
  intro u v huv hna
  rw [groupDiffMatrix_apply]
  by_contra hne
  have hmem : v⁻¹ * u ∈ D := by
    have h1 := hD (u * v⁻¹) (hsupp _ hne) v⁻¹
    rwa [show v⁻¹ * (u * v⁻¹) * (v⁻¹)⁻¹ = v⁻¹ * u by group] at h1
  exact hna ((SimpleGraph.mulCayley_adj D u v).mpr ⟨huv, Or.inr hmem⟩)

/-- If `w : G → ℝ` is symmetric, conjugation-invariant, vanishes at `1`, and is supported in `D`,
then `groupDiffMatrix w` belongs to `(SimpleGraph.mulCayley D).weightedAdjSet`. -/
theorem groupDiffMatrix_mem_weightedAdjSet_mulCayley_of_conjInvariant {D : Set G} {w : G → ℝ}
    (hw : IsSymmGroupWeight w) (hw1 : w 1 = 0)
    (hconj : ∀ g h : G, w (h * g * h⁻¹) = w g) (hsupp : ∀ g : G, w g ≠ 0 → g ∈ D) :
    groupDiffMatrix w ∈ (SimpleGraph.mulCayley D).weightedAdjSet := by
  refine ⟨isSymm_groupDiffMatrix_iff.mpr hw, groupDiffMatrix_apply_self hw1, ?_⟩
  intro u v huv hna
  rw [groupDiffMatrix_apply]
  by_contra hne
  have hne' : w (v⁻¹ * u) ≠ 0 := by
    have heq := hconj (u * v⁻¹) v⁻¹
    rw [show v⁻¹ * (u * v⁻¹) * (v⁻¹)⁻¹ = v⁻¹ * u by group] at heq
    rwa [heq]
  exact hna ((SimpleGraph.mulCayley_adj D u v).mpr ⟨huv, Or.inr (hsupp _ hne')⟩)

end GroupDiffWeightedAdj

/-! ### 2. Babai's Spectrum Formula for Symmetric Class Functions -/

section CharEigenvalue

/-- Normalized character sum `E_w(θ) = θ(1)⁻¹ * ∑ g, θ(g) * w(g)` associated with a real weight
`w : G → ℝ` and a complex function `θ : G → ℂ`. -/
noncomputable def charEigenvalue {G : Type*} [One G] [Fintype G] (w : G → ℝ) (θ : G → ℂ) : ℂ :=
  (θ 1)⁻¹ * ∑ g : G, θ g * (w g : ℂ)

/-- Definitional expansion of `charEigenvalue`. -/
theorem charEigenvalue_def {G : Type*} [One G] [Fintype G] (w : G → ℝ) (θ : G → ℂ) :
    charEigenvalue w θ = (θ 1)⁻¹ * ∑ g : G, θ g * (w g : ℂ) := by
  rw [charEigenvalue]

/-- For any symmetric real weight `w : G → ℝ` on a finite group `G` and any complex irreducible
character `θ ∈ TauCeti.irreducibleCharacters ℂ G`, the normalized character sum
`charEigenvalue w θ` has zero imaginary part. -/
theorem im_charEigenvalue_eq_zero {G : Type*} [Group G] [Fintype G] {w : G → ℝ}
    (hw : IsSymmGroupWeight w) {θ : G → ℂ} (hθ : θ ∈ TauCeti.irreducibleCharacters ℂ G) :
    (charEigenvalue w θ).im = 0 := by
  obtain ⟨n, ρ, _, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hθ
  refine Complex.conj_eq_iff_im.mp ?_
  rw [charEigenvalue_def, map_mul, map_inv₀, Representation.char_one, map_natCast, map_sum]
  congr 1
  calc
    (∑ g : G, (starRingEnd ℂ) (ρ.character g * (w g : ℂ)))
      = ∑ g : G, ρ.character g⁻¹ * (w g : ℂ) :=
        Finset.sum_congr rfl fun g _ ↦ by
          rw [map_mul, Representation.conj_char, Complex.conj_ofReal]
    _ = ∑ g : G, ρ.character g * (w g⁻¹ : ℂ) :=
        Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by simp
    _ = ∑ g : G, ρ.character g * (w g : ℂ) :=
        Finset.sum_congr rfl fun g _ ↦ by rw [hw g]

/-- For a symmetric real weight `w` and `θ ∈ TauCeti.irreducibleCharacters ℂ G`, coercing the real
part of `charEigenvalue w θ` back to `ℂ` recovers `charEigenvalue w θ`. -/
theorem ofReal_re_charEigenvalue {G : Type*} [Group G] [Fintype G] {w : G → ℝ}
    (hw : IsSymmGroupWeight w) {θ : G → ℂ} (hθ : θ ∈ TauCeti.irreducibleCharacters ℂ G) :
    ((charEigenvalue w θ).re : ℂ) = charEigenvalue w θ :=
  Complex.ext rfl (im_charEigenvalue_eq_zero hw hθ).symm

end CharEigenvalue

section BabaiHelpers

private lemma mem_spectrum_real_iff_exists_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (μ : ℝ) :
    μ ∈ spectrum ℝ A ↔ ∃ u : n → ℝ, u ≠ 0 ∧ A *ᵥ u = μ • u := by
  constructor
  · rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro ⟨j, rfl⟩
    refine ⟨⇑(hA.isHermitian.eigenvectorBasis j), ?_, hA.isHermitian.mulVec_eigenvectorBasis j⟩
    exact (WithLp.ofLp_eq_zero 2).ne.mpr (hA.isHermitian.eigenvectorBasis.orthonormal.ne_zero j)
  · rintro ⟨u, hu, heig⟩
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

variable {G : Type*} [Group G] [Fintype G]

private lemma exists_real_mulVec_iff_exists_complex_rightWalkMatrix {w : G → ℝ}
    (hw : IsSymmGroupWeight w) (μ : ℝ) :
    (∃ u : G → ℝ, u ≠ 0 ∧ groupDiffMatrix w *ᵥ u = μ • u) ↔
      ∃ v : G → ℂ, v ≠ 0 ∧
        TauCeti.rightWalkMatrix (fun g ↦ (w g : ℂ)) *ᵥ v = (μ : ℂ) • v := by
  have hmat : TauCeti.rightWalkMatrix (fun g ↦ (w g : ℂ)) =
      Matrix.of (fun x y : G ↦ ((groupDiffMatrix w x y : ℝ) : ℂ)) := by
    ext x y
    simp only [TauCeti.rightWalkMatrix_apply, Matrix.of_apply, groupDiffMatrix_apply]
    rw [show y * x⁻¹ = (x * y⁻¹)⁻¹ by group, hw (x * y⁻¹)]
  constructor
  · rintro ⟨u, hu, heig⟩
    refine ⟨fun x ↦ (u x : ℂ), fun h ↦ hu (funext fun x ↦ Complex.ofReal_injective ?_), ?_⟩
    · simpa using congr_fun h x
    · rw [hmat]
      ext x
      have hx := congr_fun heig x
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      exact_mod_cast hx
  · rintro ⟨v, hv, heig⟩
    rw [hmat] at heig
    have hre_or_im : (fun x ↦ (v x).re) ≠ 0 ∨ (fun x ↦ (v x).im) ≠ 0 := by
      by_contra! hall
      exact hv (funext fun x ↦ Complex.ext (congr_fun hall.1 x) (congr_fun hall.2 x))
    rcases hre_or_im with hre | him
    · refine ⟨fun x ↦ (v x).re, hre, funext fun x ↦ ?_⟩
      have hx := congrArg Complex.re (congr_fun heig x)
      simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using hx
    · refine ⟨fun x ↦ (v x).im, him, funext fun x ↦ ?_⟩
      have hx := congrArg Complex.im (congr_fun heig x)
      simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using hx

private lemma fourierTransform_eq_charEigenvalue_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {w : G → ℝ} (hconj : ∀ g h : G, w (h * g * h⁻¹) = w g)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    TauCeti.fourierTransform (fun g ↦ (w g : ℂ)) ρ =
      charEigenvalue w ρ.character • LinearMap.id := by
  have hconjC : ∀ s t : G, ((w (t * s * t⁻¹) : ℝ) : ℂ) = (w s : ℂ) := fun s t ↦ by rw [hconj s t]
  rw [TauCeti.fourierTransform_of_isConjInvariant hconjC ρ, charEigenvalue_def,
    Representation.char_one, div_eq_inv_mul]
  congr 2
  exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _

private lemma rightWalkMatrix_mulVec_eq_groupConv {w : G → ℝ} (hw : IsSymmGroupWeight w)
    (v : G → ℂ) :
    TauCeti.rightWalkMatrix (fun g ↦ (w g : ℂ)) *ᵥ v =
      TauCeti.groupConv (fun g ↦ (w g : ℂ)) v := by
  funext s
  rw [TauCeti.rightWalkMatrix_mulVec, TauCeti.groupConv_apply]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun r ↦ ?_
  simp only [Equiv.inv_apply]
  rw [← hw r, inv_inv]

end BabaiHelpers

section BabaiSpectrum

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Babai's spectrum formula**: for any symmetric conjugation-invariant real weight `w : G → ℝ`
on a finite group `G`, the real spectrum of `groupDiffMatrix w` equals the image of
`TauCeti.irreducibleCharacters ℂ G` under `θ ↦ (charEigenvalue w θ).re`. -/
theorem spectrum_real_groupDiffMatrix {w : G → ℝ} (hw : IsSymmGroupWeight w)
    (hconj : ∀ g h : G, w (h * g * h⁻¹) = w g) :
    spectrum ℝ (groupDiffMatrix w) =
      (fun θ ↦ (charEigenvalue w θ).re) '' TauCeti.irreducibleCharacters ℂ G := by
  have hsymm : (groupDiffMatrix w).IsSymm := isSymm_groupDiffMatrix_iff.mpr hw
  ext μ
  rw [mem_spectrum_real_iff_exists_mulVec_eq_smul hsymm,
    exists_real_mulVec_iff_exists_complex_rightWalkMatrix hw]
  constructor
  · rintro ⟨v, hv, heig⟩
    let _ : Invertible (Nat.card G : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let ρ := fun i : Fin (Nat.card (ConjClasses G)) ↦ TauCeti.irreducibleRepresentation ℂ i
    have hex : ∃ i : Fin (Nat.card (ConjClasses G)), TauCeti.fourierTransform v (ρ i) ≠ 0 := by
      by_contra! hall
      apply hv
      funext s
      rw [TauCeti.fourier_inversion ρ (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
        (Nat.card_fin _) v s]
      simp [hall]
    obtain ⟨i, hi⟩ := hex
    refine ⟨(ρ i).character, TauCeti.character_mem_irreducibleCharacters (ρ i), ?_⟩
    have h1 : TauCeti.fourierTransform (TauCeti.rightWalkMatrix (fun g ↦ (w g : ℂ)) *ᵥ v) (ρ i) =
        (μ : ℂ) • TauCeti.fourierTransform v (ρ i) := by
      rw [heig, TauCeti.fourierTransform_smul]
    have h2 : TauCeti.fourierTransform (TauCeti.rightWalkMatrix (fun g ↦ (w g : ℂ)) *ᵥ v) (ρ i) =
        charEigenvalue w (ρ i).character • TauCeti.fourierTransform v (ρ i) := by
      rw [rightWalkMatrix_mulVec_eq_groupConv hw, TauCeti.fourierTransform_groupConv,
        fourierTransform_eq_charEigenvalue_smul hconj (ρ i), LinearMap.smul_comp,
        LinearMap.id_comp]
    have heqC : charEigenvalue w (ρ i).character = (μ : ℂ) :=
      smul_left_injective ℂ hi (h2.symm.trans h1)
    simpa using congrArg Complex.re heqC
  · rintro ⟨θ, hθ, rfl⟩
    have hθ_mem := hθ
    obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hθ
    have : Nontrivial (Fin n → ℂ) := hρ.nontrivial
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Fin n → ℂ)
    have heigF : Module.End.HasEigenvalue (TauCeti.fourierTransform (fun g ↦ (w g : ℂ)) ρ)
        (charEigenvalue w ρ.character) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv₀⟩
      rw [Module.End.mem_eigenspace_iff, fourierTransform_eq_charEigenvalue_smul hconj ρ]
      simp
    have heigW := TauCeti.hasEigenvalue_rightWalkMatrix_of_fourierTransform
      (fun g ↦ (w g : ℂ)) ρ heigF
    obtain ⟨v, hv⟩ := heigW.exists_hasEigenvector
    refine ⟨v, hv.2, ?_⟩
    rw [ofReal_re_charEigenvalue hw hθ_mem]
    simpa [Matrix.toLin'_apply] using hv.apply_eq_smul

/-- Complexified form of Babai's spectrum formula: coercing the real spectrum of
`groupDiffMatrix w` to `ℂ` yields
`charEigenvalue w '' TauCeti.irreducibleCharacters ℂ G`. -/
theorem image_ofReal_spectrum_real_groupDiffMatrix {w : G → ℝ} (hw : IsSymmGroupWeight w)
    (hconj : ∀ g h : G, w (h * g * h⁻¹) = w g) :
    Complex.ofReal '' spectrum ℝ (groupDiffMatrix w) =
      charEigenvalue w '' TauCeti.irreducibleCharacters ℂ G := by
  rw [spectrum_real_groupDiffMatrix hw hconj, Set.image_image]
  exact Set.image_congr fun θ hθ ↦ ofReal_re_charEigenvalue hw hθ

end BabaiSpectrum

/-! ### 3. Edge-Pair Weights and Hoffman's Weighted Coclique Bound -/

section PairWeights

variable {V : Type*}

/-- A real weight function on unordered distinct vertex pairs `{e : Sym2 V // ¬ e.IsDiag}` is
adjacent for `Γ` if its support is contained in `Γ.edgeSet`. -/
def IsAdjacentPairWeight (Γ : SimpleGraph V) (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ) : Prop :=
  ∀ e, w e ≠ 0 → (e : Sym2 V) ∈ Γ.edgeSet

/-- Definitional expansion of `IsAdjacentPairWeight`. -/
theorem isAdjacentPairWeight_def (Γ : SimpleGraph V) (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ) :
    IsAdjacentPairWeight Γ w ↔ ∀ e, w e ≠ 0 → (e : Sym2 V) ∈ Γ.edgeSet := by
  rw [IsAdjacentPairWeight]

@[simp, grind =]
theorem isAdjacentPairWeight_iff {Γ : SimpleGraph V} {w : {e : Sym2 V // ¬ e.IsDiag} → ℝ} :
    IsAdjacentPairWeight Γ w ↔ ∀ e, w e ≠ 0 → (e : Sym2 V) ∈ Γ.edgeSet := by
  rw [IsAdjacentPairWeight]

/-- A real weight function on `{e : Sym2 V // ¬ e.IsDiag}` is `d`-regular if `0 < d` and for every
vertex `j : V`, the weights of unordered pairs incident to `j` sum to `d`. -/
def IsRegularPairWeight [Fintype V] [DecidableEq V] (d : ℝ)
    (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ) : Prop :=
  0 < d ∧ ∀ j : V, (∑ i : {i : V // i ≠ j}, w ⟨s(i.1, j), Sym2.mk_isDiag_iff.not.mpr i.2⟩) = d

/-- Definitional expansion of `IsRegularPairWeight`. -/
theorem isRegularPairWeight_def [Fintype V] [DecidableEq V] (d : ℝ)
    (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ) :
    IsRegularPairWeight d w ↔
      0 < d ∧ ∀ j : V, (∑ i : {i : V // i ≠ j}, w ⟨s(i.1, j), Sym2.mk_isDiag_iff.not.mpr i.2⟩) =
        d := by
  rw [IsRegularPairWeight]

@[simp, grind =]
theorem isRegularPairWeight_iff [Fintype V] [DecidableEq V] {d : ℝ}
    {w : {e : Sym2 V // ¬ e.IsDiag} → ℝ} :
    IsRegularPairWeight d w ↔
      0 < d ∧ ∀ j : V, (∑ i : {i : V // i ≠ j}, w ⟨s(i.1, j), Sym2.mk_isDiag_iff.not.mpr i.2⟩) =
        d := by
  rw [IsRegularPairWeight]

variable [DecidableEq V]

/-- Symmetric zero-diagonal matrix on `V` associated with an edge-pair weight
`w : {e : Sym2 V // ¬ e.IsDiag} → ℝ`, with `(i, j)`-entry `w s(i, j)` for `i ≠ j` and `0` on the
diagonal. -/
def pairWeightMatrix (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if h : i ≠ j then w ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ else 0

/-- Definitional expansion of `pairWeightMatrix`. -/
theorem pairWeightMatrix_def (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ) :
    pairWeightMatrix w =
      Matrix.of fun i j ↦ if h : i ≠ j then w ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ else 0 := by
  rw [pairWeightMatrix]

@[simp, grind =]
theorem pairWeightMatrix_apply_of_ne (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ) {i j : V} (h : i ≠ j) :
    pairWeightMatrix w i j = w ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ := by
  simp [pairWeightMatrix_def, h]

@[simp, grind =]
theorem pairWeightMatrix_apply_self (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ) (i : V) :
    pairWeightMatrix w i i = 0 := by
  simp [pairWeightMatrix_def]

/-- `pairWeightMatrix w` is symmetric for every edge-pair weight `w`. -/
theorem isSymm_pairWeightMatrix (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ) :
    (pairWeightMatrix w).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [pairWeightMatrix_apply_of_ne w (Ne.symm hij), pairWeightMatrix_apply_of_ne w hij]
    exact congrArg w (Subtype.ext Sym2.eq_swap)

/-- Every adjacent edge-pair weight `w` defines a weighted adjacency matrix in
`Γ.weightedAdjSet`. -/
theorem pairWeightMatrix_mem_weightedAdjSet {Γ : SimpleGraph V}
    {w : {e : Sym2 V // ¬ e.IsDiag} → ℝ} (hw : IsAdjacentPairWeight Γ w) :
    pairWeightMatrix w ∈ Γ.weightedAdjSet := by
  refine ⟨isSymm_pairWeightMatrix w, pairWeightMatrix_apply_self w, fun u v huv hna ↦ ?_⟩
  rw [pairWeightMatrix_apply_of_ne w huv]
  by_contra hne
  exact hna (Γ.mem_edgeSet.mp (hw _ hne))

private lemma sum_pairWeightMatrix_left [Fintype V] (w : {e : Sym2 V // ¬ e.IsDiag} → ℝ)
    (j : V) :
    (∑ i : V, pairWeightMatrix w i j) =
      ∑ i : {i : V // i ≠ j}, w ⟨s(i.1, j), Sym2.mk_isDiag_iff.not.mpr i.2⟩ := by
  have hfilt : (∑ i : V, pairWeightMatrix w i j) =
      ∑ i ∈ Finset.univ.filter (· ≠ j), pairWeightMatrix w i j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  rw [hfilt, Finset.sum_subtype (p := fun x ↦ x ≠ j) (Finset.univ.filter (· ≠ j))
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    (fun x ↦ pairWeightMatrix w x j)]
  exact Finset.sum_congr rfl fun i _ ↦ pairWeightMatrix_apply_of_ne w i.2

end PairWeights

section HoffmanBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Hoffman's weighted coclique bound (matrix form, independent set)**: if `W ∈ Γ.weightedAdjSet`
has constant column sum `d - 1` with `0 < d` and `spectrum ℝ W ⊆ Set.Ici (-1)`, then every
independent set `S : Finset V` of `Γ` satisfies `(S.card : ℝ) ≤ (Fintype.card V : ℝ) / d`. -/
theorem card_le_div_of_isIndepSet_of_weightedAdjSet {Γ : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ Γ.weightedAdjSet) {d : ℝ} (hd : 0 < d) (hreg : ∀ j : V, ∑ i : V, W i j = d - 1)
    (hspec : spectrum ℝ W ⊆ Set.Ici (-1)) {S : Finset V} (hS : Γ.IsIndepSet (S : Set V)) :
    (S.card : ℝ) ≤ (Fintype.card V : ℝ) / d := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg _) hd.le
  · obtain ⟨v₀, hv₀⟩ := hSne
    have : Nonempty V := ⟨v₀⟩
    rcases hW with ⟨hW_symm, hW_diag, hW_off⟩
    let n : ℝ := Fintype.card V
    let s : ℝ := S.card
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hs_pos : 0 < s := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, hv₀⟩)
    let x : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
    let ones : V → ℝ := fun _ ↦ 1
    let y : V → ℝ := x - (s / n) • ones
    have hx_ones : x ⬝ᵥ ones = s := by
      simp [x, ones, dotProduct, s]
    have hx_sq : x ⬝ᵥ x = s := by
      have hterm : ∀ u : V, x u * x u = x u * ones u := fun u ↦ by
        by_cases hu : u ∈ S <;> simp [x, ones, hu]
      simpa [dotProduct, hterm] using hx_ones
    have hones_x : ones ⬝ᵥ x = s := by rw [dotProduct_comm, hx_ones]
    have hones_sq : ones ⬝ᵥ ones = n := by simp [ones, dotProduct, n]
    have hxWx : x ⬝ᵥ (W *ᵥ x) = 0 := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u ∈ S
      · rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hv : v ∈ S
        · by_cases huv : u = v
          · simp [huv, hW_diag v]
          · simp [hW_off u v huv (hS hu hv huv)]
        · simp [x, hv]
      · simp [x, hu]
    have hW_ones : W *ᵥ ones = (d - 1) • ones := by
      ext i
      have hsym : ∀ j : V, W i j = W j i := fun j ↦ (hW_symm.apply i j).symm
      simpa [Matrix.mulVec, dotProduct, ones, hsym] using hreg i
    have hlam_ge : -1 ≤ hW_symm.isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      let kLast : Fin (Fintype.card V) :=
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      let eV : Fin (Fintype.card V) ≃ V :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      have heq : hW_symm.isHermitian.eigenvalues₀ kLast =
          hW_symm.isHermitian.eigenvalues (eV kLast) := by
        simp [Matrix.IsHermitian.eigenvalues, eV]
      rw [heq]
      exact hspec (hW_symm.isHermitian.eigenvalues_mem_spectrum_real (eV kLast))
    have hy_self_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (y u)
    have hquad_nn : 0 ≤ y ⬝ᵥ (W *ᵥ y) + y ⬝ᵥ y := by
      have hray := SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec hW_symm y
      have h1 := mul_le_mul_of_nonneg_right hlam_ge hy_self_nn
      linarith
    have hyWy : y ⬝ᵥ (W *ᵥ y) =
        -(2 * (s / n) * (d - 1) * s) + (s / n) ^ 2 * (d - 1) * n := by
      have hxW1 : x ⬝ᵥ (W *ᵥ ones) = (d - 1) * s := by
        rw [hW_ones, dotProduct_smul, smul_eq_mul, hx_ones]
      have h1Wx : ones ⬝ᵥ (W *ᵥ x) = (d - 1) * s := by
        calc
          ones ⬝ᵥ (W *ᵥ x) = ∑ i : V, ∑ j : V, W i j * x j := by
            simp [dotProduct, Matrix.mulVec, ones]
          _ = ∑ j : V, (∑ i : V, W i j) * x j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
          _ = ∑ j : V, (d - 1) * x j := Finset.sum_congr rfl fun j _ ↦ by rw [hreg j]
          _ = (d - 1) * (x ⬝ᵥ ones) := by
            rw [← Finset.mul_sum]
            simp [dotProduct, ones]
          _ = (d - 1) * s := by rw [hx_ones]
      have h1W1 : ones ⬝ᵥ (W *ᵥ ones) = (d - 1) * n := by
        rw [hW_ones, dotProduct_smul, smul_eq_mul, hones_sq]
      dsimp only [y]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hxWx, hxW1, h1Wx, h1W1]
      ring
    have hyy : y ⬝ᵥ y = s - 2 * (s / n) * s + (s / n) ^ 2 * n := by
      dsimp only [y]
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hx_sq, hx_ones, hones_x, hones_sq]
      ring
    have hsimp : y ⬝ᵥ (W *ᵥ y) + y ⬝ᵥ y = s * (1 - d * s / n) := by
      rw [hyWy, hyy]
      field_simp [hn_pos.ne']
      ring
    rw [hsimp] at hquad_nn
    have hfactor : 0 ≤ 1 - d * s / n := nonneg_of_mul_nonneg_right hquad_nn hs_pos
    have hds : d * s ≤ n := by
      rwa [sub_nonneg, div_le_one hn_pos] at hfactor
    exact (le_div_iff₀' hd).mpr hds

/-- **Hoffman's weighted coclique bound (matrix form)**: if `W ∈ Γ.weightedAdjSet` has constant
column sum `d - 1` with `0 < d` and `spectrum ℝ W ⊆ Set.Ici (-1)`, then
`(Γ.indepNum : ℝ) ≤ (Fintype.card V : ℝ) / d`. -/
theorem indepNum_le_div_of_weightedAdjSet {Γ : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ Γ.weightedAdjSet) {d : ℝ} (hd : 0 < d) (hreg : ∀ j : V, ∑ i : V, W i j = d - 1)
    (hspec : spectrum ℝ W ⊆ Set.Ici (-1)) :
    (Γ.indepNum : ℝ) ≤ (Fintype.card V : ℝ) / d := by
  obtain ⟨S, hS⟩ := Γ.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact card_le_div_of_isIndepSet_of_weightedAdjSet hW hd hreg hspec hS.isIndepSet

/-- **Hoffman's weighted coclique bound (edge-pair weight form, independent set)**: for any
adjacent `(d - 1)`-regular weight `w : {e : Sym2 V // ¬ e.IsDiag} → ℝ` on `Γ` whose matrix has
real spectrum in `[-1, +∞)`, every independent set `S : Finset V` satisfies
`(S.card : ℝ) ≤ (Fintype.card V : ℝ) / d`. -/
theorem card_le_div_of_isIndepSet_of_pairWeight {Γ : SimpleGraph V}
    {w : {e : Sym2 V // ¬ e.IsDiag} → ℝ} {d : ℝ} (hadj : IsAdjacentPairWeight Γ w)
    (hreg : IsRegularPairWeight (d - 1) w)
    (hspec : spectrum ℝ (pairWeightMatrix w) ⊆ Set.Ici (-1)) {S : Finset V}
    (hS : Γ.IsIndepSet (S : Set V)) :
    (S.card : ℝ) ≤ (Fintype.card V : ℝ) / d := by
  have hd : 0 < d := by linarith [hreg.1]
  exact card_le_div_of_isIndepSet_of_weightedAdjSet (pairWeightMatrix_mem_weightedAdjSet hadj) hd
    (fun j ↦ (sum_pairWeightMatrix_left w j).trans (hreg.2 j)) hspec hS

/-- **Hoffman's weighted coclique bound**: for any finite simple graph `Γ` and any adjacent
`(d - 1)`-regular weight `w : {e : Sym2 V // ¬ e.IsDiag} → ℝ` with
`spectrum ℝ (pairWeightMatrix w) ⊆ Set.Ici (-1)`, the independence number of `Γ` is at most
`(Fintype.card V : ℝ) / d`. -/
theorem indepNum_le_div_of_pairWeight {Γ : SimpleGraph V} {w : {e : Sym2 V // ¬ e.IsDiag} → ℝ}
    {d : ℝ} (hadj : IsAdjacentPairWeight Γ w) (hreg : IsRegularPairWeight (d - 1) w)
    (hspec : spectrum ℝ (pairWeightMatrix w) ⊆ Set.Ici (-1)) :
    (Γ.indepNum : ℝ) ≤ (Fintype.card V : ℝ) / d := by
  obtain ⟨S, hS⟩ := Γ.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  exact card_le_div_of_isIndepSet_of_pairWeight hadj hreg hspec hS.isIndepSet

end HoffmanBound

end Papers.arxiv_2610_38472
