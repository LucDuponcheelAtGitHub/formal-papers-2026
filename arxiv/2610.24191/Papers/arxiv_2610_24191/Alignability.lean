module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24191.Alignment

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Alignable Sets, Cyclic Cross-Correlation, and Fréchet Means of Aligned Data

This file formalizes the theory of alignable sets, cyclic shift alignment via circular
cross-correlation and the discrete Fourier transform, and Fréchet-mean consistency for aligned
datasets from Section 3 of Mixon, Needham, and Willey, *Certifiably Correct Fréchet Means in
Orbit Spaces* (`arXiv:2610.24191v2`), under standard Lean axioms.

## Main declarations

* `IsAlignable`, `IsAlignableFamily`, `isAlignableFamily_iff_isAlignable_range`,
  `IsAlignable.isAligned_of_unique_aligned_to_anchor`: alignable subsets and families and reduction
  to pairwise alignment against a unique-alignment anchor.
* `nonAlignableThreePts`, `not_isAlignableFamily_nonAlignableThreePts`,
  `not_isAlignable_range_nonAlignableThreePts`, `alignableThreePts`,
  `not_isAlignedFamily_alignableThreePts`, `isAlignableFamily_alignableThreePts`,
  `isAlignable_range_alignableThreePts`: non-alignable and alignable three-point examples in
  $\mathbb{R}^2$ under $\{\pm I\}$.
* `cyclicShiftGroup`, `circularCrossCorr`, `dftVec`, `idftVec`,
  `isAligned_pair_cyclicShiftGroup_iff_circularCrossCorr`,
  `idftVec_dftVec_mul_star_eq_circularCrossCorr`,
  `isAligned_pair_cyclicShiftGroup_iff_idftVec_re_le`: cyclic shift alignment via circular
  cross-correlation and DFT peak characterization.
* `frechetFunctional_euclideanMean_of_isAlignedFamily`,
  `isFrechetMeanMetric_euclideanMean_of_isAlignedFamily`,
  `isFrechetMeanMetric_euclideanMean_of_isAligned_range`: Fréchet-mean optimality of the Euclidean
  centroid for any aligned sample (all $n \in \mathbb{N}$).
* `exists_not_isAlignedFamily_and_isFrechetMeanMetric_euclideanMean`,
  `exists_signGroup_not_isAlignedFamily_and_isFrechetMeanMetric_euclideanMean`: failure of the
  converse for every non-alignable dataset.
* `centroidCounterexamplePts`, `euclideanMean_centroidCounterexamplePts`,
  `isAligned_pair_centroidCounterexamplePts_euclideanMean`,
  `frechetFunctional_lt_euclideanMean_centroidCounterexamplePts`,
  `not_isFrechetMeanMetric_euclideanMean_centroidCounterexamplePts`: counterexample showing that
  pairwise alignment of every sample point with the Euclidean centroid does not guarantee
  Fréchet-mean optimality.

## Source correspondence

* Alignable sets, anchor reduction, and three-point examples (`Alignment.tex:176-205`):
  `IsAlignable`, `IsAlignableFamily`, `IsAlignable.isAligned_of_unique_aligned_to_anchor`,
  `not_isAlignable_range_nonAlignableThreePts`, and `isAlignable_range_alignableThreePts`.
* `ex:cyclic_perm_alignment` (`Alignment.tex:206-212`):
  `isAligned_pair_cyclicShiftGroup_iff_circularCrossCorr`,
  `idftVec_dftVec_mul_star_eq_circularCrossCorr`, and
  `isAligned_pair_cyclicShiftGroup_iff_idftVec_re_le`.
* `thm:frechet_aligned` (`Alignment.tex:229-258`):
  `frechetFunctional_euclideanMean_of_isAlignedFamily`,
  `isFrechetMeanMetric_euclideanMean_of_isAlignedFamily`, and
  `isFrechetMeanMetric_euclideanMean_of_isAligned_range`.
* Converse failure (`Alignment.tex:262-267`):
  `exists_not_isAlignedFamily_and_isFrechetMeanMetric_euclideanMean` and
  `exists_signGroup_not_isAlignedFamily_and_isFrechetMeanMetric_euclideanMean`.
* Centroid-alignment counterexample (`Alignment.tex:277-289`):
  `centroidCounterexamplePts`, `isAligned_pair_centroidCounterexamplePts_euclideanMean`,
  `frechetFunctional_lt_euclideanMean_centroidCounterexamplePts`, and
  `not_isFrechetMeanMetric_euclideanMean_centroidCounterexamplePts`.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix Topology InnerProductSpace

/-! ## Alignable Sets, Three-Point Examples, and Cyclic Cross-Correlation / DFT -/

section AlignableAndCyclic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A subset $S \subseteq V$ is alignable with respect to $G \le O(V)$ if there exist orbit
representatives $g_x \in G$ for $x \in S$ such that $\{g_x x : x \in S\}$ is aligned. -/
def IsAlignable (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (S : Set V) : Prop :=
  ∃ g : V → G, IsAligned G ((fun x ↦ (g x : V ≃ₗᵢ[ℝ] V) x) '' S)

theorem isAlignable_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    IsAlignable G (V := V) =
      fun S ↦ ∃ g : V → G, IsAligned G ((fun x ↦ (g x : V ≃ₗᵢ[ℝ] V) x) '' S) := by rfl

@[simp, grind =]
theorem isAlignable_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (S : Set V) :
    IsAlignable G S ↔ ∃ g : V → G, IsAligned G ((fun x ↦ (g x : V ≃ₗᵢ[ℝ] V) x) '' S) := by rfl

/-- An indexed family $x : \iota \to V$ is alignable with respect to $G \le O(V)$ if there exist
group elements $g_i \in G$ such that $(g_i x_i)_{i \in \iota}$ is an aligned family. -/
def IsAlignableFamily (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {ι : Type*} (x : ι → V) : Prop :=
  ∃ g : ι → G, IsAlignedFamily G (fun i ↦ (g i : V ≃ₗᵢ[ℝ] V) (x i))

theorem isAlignableFamily_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {ι : Type*} :
    IsAlignableFamily G (V := V) (ι := ι) =
      fun x ↦ ∃ g : ι → G, IsAlignedFamily G (fun i ↦ (g i : V ≃ₗᵢ[ℝ] V) (x i)) := by rfl

@[simp, grind =]
theorem isAlignableFamily_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {ι : Type*} (x : ι → V) :
    IsAlignableFamily G x ↔
      ∃ g : ι → G, IsAlignedFamily G (fun i ↦ (g i : V ≃ₗᵢ[ℝ] V) (x i)) := by rfl

theorem IsAligned.isAlignable {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V} (h : IsAligned G S) :
    IsAlignable G S :=
  ⟨fun _ ↦ 1, (isAligned_iff G _).mpr fun _ ⟨_, hx, hxe⟩ _ ⟨_, hy, hye⟩ ↦
    hxe ▸ hye ▸ (isAligned_iff G S).mp h hx hy⟩

theorem IsAlignedFamily.isAlignableFamily {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {ι : Type*} {x : ι → V}
    (h : IsAlignedFamily G x) : IsAlignableFamily G x := ⟨fun _ ↦ 1, by simpa using h⟩

theorem IsAlignable.isAlignableFamily_of_range {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {ι : Type*}
    {x : ι → V} (h : IsAlignable G (Set.range x)) : IsAlignableFamily G x :=
  let ⟨g, hg⟩ := h
  ⟨fun i ↦ g (x i), (isAlignedFamily_iff _ _).mpr fun i j ↦
    (isAligned_iff _ _).mp hg ⟨x i, ⟨i, rfl⟩, rfl⟩ ⟨x j, ⟨j, rfl⟩, rfl⟩⟩

/-- When $x : \iota \to V$ is injective, family alignability coincides with set alignability of
`Set.range x`. -/
theorem isAlignableFamily_iff_isAlignable_range {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {ι : Type*}
    {x : ι → V} (hx : Function.Injective x) :
    IsAlignableFamily G x ↔ IsAlignable G (Set.range x) := by
  refine ⟨?_, IsAlignable.isAlignableFamily_of_range⟩
  rintro ⟨g, hg⟩; classical
  let f : V → G := fun v ↦ if h : ∃ i, x i = v then g h.choose else 1
  have hf_eq : ∀ k : ι, f (x k) = g k := fun k ↦ by
    dsimp only [f]; split_ifs with hk
    · exact congrArg g (hx hk.choose_spec)
    · exact False.elim (hk ⟨k, rfl⟩)
  refine ⟨f, (isAligned_iff _ _).mpr ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩
  dsimp only; rw [hf_eq i, hf_eq j]; exact (isAlignedFamily_iff _ _).mp hg i j

/-- Reduction of set alignment to pairwise alignment against an anchor $x_0 \in S$: if $S$ is
alignable and each $y \in S$ admits a unique orbit point aligned to $x_0$, then aligning each
$y \in S$ pairwise to $x_0$ aligns the entire set. -/
theorem IsAlignable.isAligned_of_unique_aligned_to_anchor {G : Subgroup (V ≃ₗᵢ[ℝ] V)} {S : Set V}
    (hS : IsAlignable G S) {x₀ : V} (hx₀ : x₀ ∈ S) {h : V → G}
    (huniq : ∀ y ∈ S, ∀ g : G, IsAligned G {x₀, (g : V ≃ₗᵢ[ℝ] V) y} →
      (g : V ≃ₗᵢ[ℝ] V) y = (h y : V ≃ₗᵢ[ℝ] V) y) :
    IsAligned G ((fun y ↦ (h y : V ≃ₗᵢ[ℝ] V) y) '' S) := by
  obtain ⟨g, hg⟩ := hS
  rw [isAligned_iff] at hg ⊢
  have heq : ∀ y ∈ S, (h y : V ≃ₗᵢ[ℝ] V) y = (((g x₀)⁻¹ * g y : G) : V ≃ₗᵢ[ℝ] V) y :=
    fun y hy ↦ (huniq y hy ((g x₀)⁻¹ * g y) <| (isAligned_pair_iff G _ _).mpr <| by
      have hm : (((g x₀)⁻¹ * g y : G) : V ≃ₗᵢ[ℝ] V) y = (g x₀).1.symm ((g y).1 y) := rfl
      rw [orbitDist_smul_right, ← orbitDist_smul_left G (g x₀), ← orbitDist_smul_right G (g y),
        hg ⟨x₀, hx₀, rfl⟩ ⟨y, hy, rfl⟩, hm, ← (g x₀).1.symm.norm_map ((g x₀).1 x₀ - (g y).1 y),
        map_sub, LinearIsometryEquiv.symm_apply_apply]).symm
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  dsimp only; rw [heq a ha, heq b hb, orbitDist_smul_left, orbitDist_smul_right,
    ← orbitDist_smul_left G (g a), ← orbitDist_smul_right G (g b), hg ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩]
  change ‖(g a).1 a - (g b).1 b‖ = ‖(g x₀).1.symm ((g a).1 a) - (g x₀).1.symm ((g b).1 b)‖
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- Three-point symmetric configuration $\{(2, 0), (-1, \sqrt{3}), (-1, -\sqrt{3})\}$ in
$\mathbb{R}^2$ that is not alignable under sign invariance. -/
noncomputable def nonAlignableThreePts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![-1, Real.sqrt 3], WithLp.toLp 2 ![-1, -Real.sqrt 3]]

private theorem signGroup_apply_eq_or_neg {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (g : signGroup W) (v : W) :
    (g : W ≃ₗᵢ[ℝ] W) v = v ∨ (g : W ≃ₗᵢ[ℝ] W) v = -v := by
  rcases (mem_signGroup_iff (V := W)).mp g.2 with hg | hg <;> [left; right] <;> simp [hg]

/-- The tuple `[(2, 0), (-1, √3), (-1, -√3)]` is not alignable under sign invariance. -/
theorem not_isAlignableFamily_nonAlignableThreePts :
    ¬ IsAlignableFamily (signGroup (EuclideanSpace ℝ (Fin 2))) nonAlignableThreePts := by
  rintro ⟨g, hg⟩
  have hal := (isAlignedFamily_signGroup_iff _).mp hg
  have h01 := hal 0 1
  have h02 := hal 0 2
  have h12 := hal 1 2
  have ip01 : ⟪nonAlignableThreePts 0, nonAlignableThreePts 1⟫_ℝ = -2 := by
    rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_two]; simp [nonAlignableThreePts]
  have ip02 : ⟪nonAlignableThreePts 0, nonAlignableThreePts 2⟫_ℝ = -2 := by
    rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_two]; simp [nonAlignableThreePts]
  have ip12 : ⟪nonAlignableThreePts 1, nonAlignableThreePts 2⟫_ℝ = -2 := by
    rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_two]
    simp only [nonAlignableThreePts, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_toLp]
    linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rcases signGroup_apply_eq_or_neg (g 0) (nonAlignableThreePts 0) with s0 | s0 <;>
    rcases signGroup_apply_eq_or_neg (g 1) (nonAlignableThreePts 1) with s1 | s1 <;>
    rcases signGroup_apply_eq_or_neg (g 2) (nonAlignableThreePts 2) with s2 | s2 <;>
    simp only [s0, s1, s2, inner_neg_left, inner_neg_right, neg_neg, ip01, ip02, ip12]
      at h01 h02 h12 <;> linarith

/-- The set $\{(2, 0), (-1, \sqrt{3}), (-1, -\sqrt{3})\} \subseteq \mathbb{R}^2$ is not alignable
under sign invariance. -/
theorem not_isAlignable_range_nonAlignableThreePts :
    ¬ IsAlignable (signGroup (EuclideanSpace ℝ (Fin 2))) (Set.range nonAlignableThreePts) :=
  fun h ↦ not_isAlignableFamily_nonAlignableThreePts h.isAlignableFamily_of_range

/-- Three-point configuration $[(1, 0), (-1, -1), (-1, -2)]$ in $\mathbb{R}^2$ that is not aligned
as given, yet becomes aligned upon negating the second and third vectors. -/
noncomputable def alignableThreePts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, -1], WithLp.toLp 2 ![-1, -2]]

/-- The tuple `[(1, 0), (-1, -1), (-1, -2)]` is not aligned under sign invariance. -/
theorem not_isAlignedFamily_alignableThreePts :
    ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin 2))) alignableThreePts := fun h ↦ by
  have h01 := (isAlignedFamily_signGroup_iff _).mp h 0 1
  rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_two] at h01
  simp [alignableThreePts] at h01; norm_num at h01

/-- The tuple `[(1, 0), (-1, -1), (-1, -2)]` is alignable under sign invariance by negating
indices `1` and `2`. -/
theorem isAlignableFamily_alignableThreePts :
    IsAlignableFamily (signGroup (EuclideanSpace ℝ (Fin 2))) alignableThreePts := by
  let gneg : signGroup (EuclideanSpace ℝ (Fin 2)) :=
    ⟨LinearIsometryEquiv.neg ℝ, (mem_signGroup_iff (V := _)).mpr (Or.inr rfl)⟩
  refine ⟨![1, gneg, gneg], (isAlignedFamily_signGroup_iff _).mpr fun i j ↦ ?_⟩
  rw [inner_euclideanSpace_eq_sum, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [alignableThreePts, gneg] <;> norm_num

theorem isAlignable_range_alignableThreePts :
    IsAlignable (signGroup (EuclideanSpace ℝ (Fin 2))) (Set.range alignableThreePts) := by
  refine (isAlignableFamily_iff_isAlignable_range fun i j hij ↦ ?_).mp
    isAlignableFamily_alignableThreePts
  have h0 := congrArg (fun v ↦ v.ofLp 0) hij; have h1 := congrArg (fun v ↦ v.ofLp 1) hij
  fin_cases i <;> fin_cases j <;> simp [alignableThreePts] at h0 h1 ⊢

/-- Group homomorphism from `Multiplicative (Fin d)` to coordinate permutations via cyclic shift
$i \mapsto i + k \pmod d$. -/
def cyclicShiftPerm {d : ℕ} [NeZero d] : Multiplicative (Fin d) →* Equiv.Perm (Fin d) where
  toFun k := Equiv.addRight (Multiplicative.toAdd k)
  map_one' := by ext i; simp
  map_mul' a b := by
    ext i; simp [Equiv.Perm.mul_apply, add_comm (Multiplicative.toAdd b), add_assoc]

/-- The cyclic coordinate-shift subgroup $C_d \le O(\mathbb{R}^d)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cyclicShiftGroup (d : ℕ) [NeZero d] :
    Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  ((coordPermToLIE (d := d)).comp cyclicShiftPerm).range

theorem cyclicShiftGroup_def (d : ℕ) [NeZero d] :
    cyclicShiftGroup d = ((coordPermToLIE (d := d)).comp cyclicShiftPerm).range := by rfl

@[simp, grind =]
theorem mem_cyclicShiftGroup_iff {d : ℕ} [NeZero d]
    {e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)} :
    e ∈ cyclicShiftGroup d ↔ ∃ k : Fin d, coordPermToLIE (Equiv.addRight k) = e := by
  rw [cyclicShiftGroup_def, MonoidHom.mem_range]; exact Multiplicative.exists

/-- Circular cross-correlation $(x \star y)_k = \sum_{j \in \mathrm{Fin}\, d} x_j y_{j - k}$ of
two vectors in `EuclideanSpace ℝ (Fin d)`. -/
def circularCrossCorr {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (k : Fin d) : ℝ :=
  ∑ j : Fin d, x.ofLp j * y.ofLp (j - k)

theorem circularCrossCorr_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    circularCrossCorr x y = fun k ↦ ∑ j : Fin d, x.ofLp j * y.ofLp (j - k) := by rfl

@[simp, grind =]
theorem circularCrossCorr_apply {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    circularCrossCorr x y k = ∑ j : Fin d, x.ofLp j * y.ofLp (j - k) := by rfl

/-- Discrete Fourier transform $\mathcal{F}(x)_m = \sum_{j=0}^{d-1} x_j e^{-2\pi i j m / d}$. -/
noncomputable def dftVec {d : ℕ} (x : Fin d → ℝ) (m : Fin d) : ℂ :=
  ∑ j : Fin d, (x j : ℂ) *
    Complex.exp (-2 * ↑Real.pi * Complex.I * (j.1 : ℂ) * (m.1 : ℂ) / (d : ℂ))

theorem dftVec_def {d : ℕ} (x : Fin d → ℝ) :
    dftVec x = fun m ↦ ∑ j : Fin d, (x j : ℂ) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (j.1 : ℂ) * (m.1 : ℂ) / (d : ℂ)) := by rfl

@[simp, grind =]
theorem dftVec_apply {d : ℕ} (x : Fin d → ℝ) (m : Fin d) :
    dftVec x m = ∑ j : Fin d, (x j : ℂ) *
      Complex.exp (-2 * ↑Real.pi * Complex.I * (j.1 : ℂ) * (m.1 : ℂ) / (d : ℂ)) := by rfl

/-- Inverse discrete Fourier transform
$\mathcal{F}^{-1}(z)_k = \frac{1}{d} \sum_{m=0}^{d-1} z_m e^{2\pi i k m / d}$. -/
noncomputable def idftVec {d : ℕ} (z : Fin d → ℂ) (k : Fin d) : ℂ :=
  (d : ℂ)⁻¹ * ∑ m : Fin d, z m *
    Complex.exp (2 * ↑Real.pi * Complex.I * (k.1 : ℂ) * (m.1 : ℂ) / (d : ℂ))

theorem idftVec_def {d : ℕ} (z : Fin d → ℂ) :
    idftVec z = fun k ↦ (d : ℂ)⁻¹ * ∑ m : Fin d, z m *
      Complex.exp (2 * ↑Real.pi * Complex.I * (k.1 : ℂ) * (m.1 : ℂ) / (d : ℂ)) := by rfl

@[simp, grind =]
theorem idftVec_apply {d : ℕ} (z : Fin d → ℂ) (k : Fin d) :
    idftVec z k = (d : ℂ)⁻¹ * ∑ m : Fin d, z m *
      Complex.exp (2 * ↑Real.pi * Complex.I * (k.1 : ℂ) * (m.1 : ℂ) / (d : ℂ)) := by rfl

/-- Two vectors in $\mathbb{R}^d$ are aligned under cyclic coordinate shifts $C_d$ if and only if
their circular cross-correlation achieves its maximum at shift $k = 0$. -/
theorem isAligned_pair_cyclicShiftGroup_iff_circularCrossCorr {d : ℕ} [NeZero d]
    (x y : EuclideanSpace ℝ (Fin d)) :
    IsAligned (cyclicShiftGroup d) ({x, y} : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ k : Fin d, circularCrossCorr x y k ≤ circularCrossCorr x y 0 := by
  rw [isAligned_pair_iff_forall_inner_sub_nonneg]
  have hshift : ∀ k : Fin d, ⟪x, coordPermToLIE (Equiv.addRight k) y⟫_ℝ =
      circularCrossCorr x y k := fun k ↦ by
    rw [inner_coordPermToLIE, circularCrossCorr_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (Equiv.addRight k)⁻¹ j = j - k by
      change (Equiv.addRight k).symm j = j - k; simp [sub_eq_add_neg]]
  have h0 : ⟪x, y⟫_ℝ = circularCrossCorr x y 0 := by
    rw [inner_euclideanSpace_eq_sum, circularCrossCorr_apply]; simp
  refine ⟨fun h k ↦ ?_, fun hmax ⟨e, he⟩ ↦ ?_⟩
  · have hk := h ⟨coordPermToLIE (Equiv.addRight k), mem_cyclicShiftGroup_iff.mpr ⟨k, rfl⟩⟩
    change 0 ≤ ⟪x, y - coordPermToLIE (Equiv.addRight k) y⟫_ℝ at hk
    rw [inner_sub_right, h0, hshift] at hk; linarith
  · obtain ⟨k, rfl⟩ := mem_cyclicShiftGroup_iff.mp he
    change 0 ≤ ⟪x, y - coordPermToLIE (Equiv.addRight k) y⟫_ℝ
    rw [inner_sub_right, h0, hshift]; linarith [hmax k]

private theorem sum_exp_roots_fin {d : ℕ} [NeZero d] (j l k : Fin d) :
    (∑ m : Fin d, Complex.exp
      (2 * ↑Real.pi * Complex.I * (((l.1 : ℤ) + (k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) *
        (m.1 : ℂ) / (d : ℂ))) = if l = j - k then (d : ℂ) else 0 := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  let s : ℤ := (l.1 : ℤ) + (k.1 : ℤ) - (j.1 : ℤ)
  split_ifs with hlj
  · have hmod : (l + k).1 = j.1 := congrArg Fin.val (eq_add_of_sub_eq hlj.symm).symm
    rw [Fin.val_add] at hmod
    have hdiv := Nat.div_add_mod (l.1 + k.1) d; rw [hmod] at hdiv
    have hdivZ : (d : ℤ) * (((l.1 + k.1) / d : ℕ) : ℤ) + (j.1 : ℤ) =
        (l.1 : ℤ) + (k.1 : ℤ) := mod_cast hdiv
    let q : ℤ := (((l.1 + k.1) / d : ℕ) : ℤ)
    have hq : s = q * (d : ℤ) := by dsimp [s, q]; linarith
    have hterm : ∀ m : Fin d,
        Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / (d : ℂ)) = 1 :=
      fun m ↦ by
        rw [show 2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / (d : ℂ) =
          (((q * (m.1 : ℤ) : ℤ) : ℂ)) * (2 * ↑Real.pi * Complex.I) by
            rw [hq]; push_cast; field_simp,
          Complex.exp_int_mul_two_pi_mul_I]
    change (∑ m : Fin d,
      Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / (d : ℂ))) = (d : ℂ)
    simp [hterm]
  · let r : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) / (d : ℂ))
    have hpow : ∀ m : ℕ,
        Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m : ℂ) / (d : ℂ)) = r ^ m :=
      fun m ↦ by
        dsimp [r]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hrd : r ^ d = 1 := by
      rw [← hpow d, show 2 * ↑Real.pi * Complex.I * (s : ℂ) * (d : ℂ) / (d : ℂ) =
        (s : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp, Complex.exp_int_mul_two_pi_mul_I]
    have hr_ne : r ≠ 1 := fun hr1 ↦ by
      dsimp [r] at hr1; obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hr1
      have hpi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hsd : (s : ℂ) = (q : ℂ) * (d : ℂ) := mul_left_cancel₀ hpi_ne <| by
        calc (2 * ↑Real.pi * Complex.I) * (s : ℂ)
            = (2 * ↑Real.pi * Complex.I * (s : ℂ) / (d : ℂ)) * (d : ℂ) := by field_simp
          _ = (2 * ↑Real.pi * Complex.I) * ((q : ℂ) * (d : ℂ)) := by rw [hq]; ring
      have hsdZ : s = q * (d : ℤ) := mod_cast hsd
      have hl_lt : (l.1 : ℤ) < d := mod_cast l.2
      have hk_lt : (k.1 : ℤ) < d := mod_cast k.2
      have hj_lt : (j.1 : ℤ) < d := mod_cast j.2
      have hq_bounds : -1 < q ∧ q < 2 := by dsimp [s] at hsdZ; exact ⟨by nlinarith, by nlinarith⟩
      have hmod : (l.1 + k.1) % d = j.1 := by
        dsimp [s] at hsdZ
        rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
        · rw [show l.1 + k.1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
        · rw [show l.1 + k.1 = j.1 + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      exact hlj (eq_sub_of_add_eq (Fin.ext (by rw [Fin.val_add]; exact hmod)))
    change (∑ m : Fin d,
      Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / (d : ℂ))) = 0
    rw [Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m : ℂ) / (d : ℂ)))]
    simp_rw [hpow]; rw [geom_sum_eq hr_ne, hrd, sub_self, zero_div]

/-- Circular cross-correlation via the discrete Fourier transform:
$\mathcal{F}^{-1}(\mathcal{F}(x) \circ \overline{\mathcal{F}(y)})_k = (x \star y)_k$. -/
theorem idftVec_dftVec_mul_star_eq_circularCrossCorr {d : ℕ} [NeZero d]
    (x y : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    idftVec (fun m ↦ dftVec x.ofLp m * star (dftVec y.ofLp m)) k =
      (circularCrossCorr x y k : ℂ) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [idftVec_apply, circularCrossCorr_apply]
  have hexpand : ∀ m : Fin d,
      dftVec x.ofLp m * star (dftVec y.ofLp m) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (k.1 : ℂ) * (m.1 : ℂ) / (d : ℂ)) =
      ∑ j : Fin d, ∑ l : Fin d, (x.ofLp j : ℂ) * (y.ofLp l : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((l.1 : ℤ) + (k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) * (m.1 : ℂ) / (d : ℂ)) := fun m ↦ by
    rw [dftVec_apply, dftVec_apply, star_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hconj : star ((y.ofLp l : ℂ) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (l.1 : ℂ) * (m.1 : ℂ) / (d : ℂ))) =
        (y.ofLp l : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (l.1 : ℂ) * (m.1 : ℂ) / (d : ℂ)) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
      simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]; ring
    rw [hconj, ← show Complex.exp (-2 * ↑Real.pi * Complex.I * (j.1 : ℂ) * (m.1 : ℂ) / (d : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (l.1 : ℂ) * (m.1 : ℂ) / (d : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (k.1 : ℂ) * (m.1 : ℂ) / (d : ℂ)) =
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((l.1 : ℤ) + (k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) * (m.1 : ℂ) / (d : ℂ)) by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring]; ring
  simp_rw [hexpand]; rw [Finset.sum_comm]
  rw [show (∑ j : Fin d, ∑ m : Fin d, ∑ l : Fin d, (x.ofLp j : ℂ) * (y.ofLp l : ℂ) *
      Complex.exp (2 * ↑Real.pi * Complex.I *
        (((l.1 : ℤ) + (k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) * (m.1 : ℂ) / (d : ℂ))) =
      ∑ j : Fin d, ∑ l : Fin d, (x.ofLp j : ℂ) * (y.ofLp l : ℂ) *
        ∑ m : Fin d, Complex.exp (2 * ↑Real.pi * Complex.I *
          (((l.1 : ℤ) + (k.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℂ) * (m.1 : ℂ) / (d : ℂ)) from
    Finset.sum_congr rfl fun j _ ↦ (Finset.sum_comm).trans
      (Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm)]
  simp_rw [sum_exp_roots_fin]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul, mul_comm _ (d : ℂ), ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
  push_cast; rfl

/-- Fourier-domain characterization of cyclic alignment: two vectors in $\mathbb{R}^d$ are aligned
under $C_d$ if and only if $\mathrm{Re}\,\mathcal{F}^{-1}(\mathcal{F}(x) \circ
\overline{\mathcal{F}(y)})$ is maximized at entry $0$. -/
theorem isAligned_pair_cyclicShiftGroup_iff_idftVec_re_le {d : ℕ} [NeZero d]
    (x y : EuclideanSpace ℝ (Fin d)) :
    IsAligned (cyclicShiftGroup d) ({x, y} : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ k : Fin d,
        (idftVec (fun m ↦ dftVec x.ofLp m * star (dftVec y.ofLp m)) k).re ≤
          (idftVec (fun m ↦ dftVec x.ofLp m * star (dftVec y.ofLp m)) 0).re := by
  rw [isAligned_pair_cyclicShiftGroup_iff_circularCrossCorr]
  simp_rw [idftVec_dftVec_mul_star_eq_circularCrossCorr, Complex.ofReal_re]

end AlignableAndCyclic

/-! ## Fréchet Means of Aligned Data, Converse Failure, and Centroid Inconsistency -/

section FrechetAligned

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem pairwise_orbitDist_sq_le_frechetFunctional
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (hn : 0 < n) (x : Fin n → V) (m : V) :
    (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, orbitDist G (x i) (x j) ^ 2 ≤
      frechetFunctional G x m := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hatt : ∀ i : Fin n, ∃ g : G,
      ‖m - (g : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 < orbitDist G m (x i) ^ 2 + ε / 2 := fun i ↦ by
    by_contra! hge
    have hle : orbitDist G m (x i) ^ 2 + ε / 2 ≤ orbitDist G m (x i) ^ 2 := by
      nth_rw 2 [orbitDist_sq]; exact le_ciInf hge
    linarith [half_pos hε]
  choose g hg using hatt
  let z : Fin n → V := fun i ↦ (g i : V ≃ₗᵢ[ℝ] V) (x i)
  have horb : ∀ i j : Fin n, orbitDist G (x i) (x j) ^ 2 ≤ ‖z i - z j‖ ^ 2 := fun i j ↦ by
    rw [show orbitDist G (x i) (x j) = orbitDist G (z i) (z j) by
      dsimp [z]; rw [orbitDist_smul_left, orbitDist_smul_right]]
    exact pow_le_pow_left₀ (orbitDist_nonneg G _ _) (orbitDist_le_norm_sub G _ _) 2
  have hstep1 : (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, orbitDist G (x i) (x j) ^ 2 ≤
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖z i - z j‖ ^ 2 :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ horb i j) (by positivity)
  have hstep2 : (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖z i - z j‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - z i‖ ^ 2 := by
    rw [symmetrized_mean_sq_norm_sub hn z, mean_sq_norm_sub_eq hn z m]
    linarith [sq_nonneg ‖m - euclideanMean z‖]
  have hsum_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, (orbitDist G m (x i) ^ 2 + ε / 2) =
      frechetFunctional G x m + ε / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, frechetFunctional_apply]
    simp_rw [← orbitDist_sq]; field_simp [hn'.ne']
  have hle_half : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - z i‖ ^ 2 ≤ frechetFunctional G x m + ε / 2 :=
    hsum_eq ▸ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hg i).le) (by positivity)
  linarith [hstep1.trans hstep2]

/-- When $x_1, \dots, x_n \in V$ form an aligned family with respect to $G \le O(V)$, the lifted
Fréchet functional at `euclideanMean x` equals the Euclidean sample variance. -/
theorem frechetFunctional_euclideanMean_of_isAlignedFamily
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} {x : Fin n → V}
    (hx : IsAlignedFamily G x) :
    frechetFunctional G x (euclideanMean x) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - euclideanMean x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [frechetFunctional_apply]
  refine le_antisymm ?_ ?_
  · rw [frechetFunctional_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [← orbitDist_sq, norm_sub_rev]
    exact pow_le_pow_left₀ (orbitDist_nonneg G _ _) (orbitDist_le_norm_sub G _ _) 2
  · rw [← symmetrized_mean_sq_norm_sub hn x]; simp_rw [← (isAlignedFamily_iff G x).mp hx _ _]
    exact pairwise_orbitDist_sq_le_frechetFunctional G hn x (euclideanMean x)

/-- If $x_1, \dots, x_n \in V$ is aligned with respect to $G \le O(V)$, then the orbit of its
Euclidean centroid `euclideanMean x` is a global Fréchet mean of $[x_1], \dots, [x_n]$ in
$V / G$. -/
theorem isFrechetMeanMetric_euclideanMean_of_isAlignedFamily
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} {x : Fin n → V}
    (hx : IsAlignedFamily G x) :
    IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G (euclideanMean x)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isFrechetMeanMetric_orbitMk_iff]; intro m; simp [frechetFunctional_apply]
  rw [isFrechetMeanMetric_orbitMk_iff]; intro m
  rw [frechetFunctional_euclideanMean_of_isAlignedFamily G hx,
    ← symmetrized_mean_sq_norm_sub hn x]
  simp_rw [← (isAlignedFamily_iff G x).mp hx _ _]
  exact pairwise_orbitDist_sq_le_frechetFunctional G hn x m

/-- Set-based version: if `Set.range x` is aligned with respect to $G \le O(V)$, then
`orbitMk G (euclideanMean x)` is a Fréchet mean of `fun i ↦ orbitMk G (x i)`. -/
theorem isFrechetMeanMetric_euclideanMean_of_isAligned_range
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} {x : Fin n → V}
    (hx : IsAligned G (Set.range x)) :
    IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G (euclideanMean x)) :=
  isFrechetMeanMetric_euclideanMean_of_isAlignedFamily G
    ((isAlignedFamily_iff_isAligned_range G x).mpr hx)

/-- Failure of the converse for every non-alignable sample under a finite group $G \le O(V)$:
given any non-alignable tuple $y : \mathrm{Fin}\, n \to V$, there exist orbit representatives
$x_i = g_i y_i$ that are not aligned, yet whose Euclidean centroid projects to a global Fréchet
mean in $V / G$. -/
theorem exists_not_isAlignedFamily_and_isFrechetMeanMetric_euclideanMean
    (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ} {y : Fin n → V}
    (hy : ¬ IsAlignableFamily G y) :
    ∃ g : Fin n → G,
      let x : Fin n → V := fun i ↦ (g i : V ≃ₗᵢ[ℝ] V) (y i)
      ¬ IsAlignedFamily G x ∧
        IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G (euclideanMean x)) := by
  have hn : 0 < n := by
    by_contra hn0
    have hn_zero : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_zero
    exact hy ⟨fun i ↦ Fin.elim0 i, (isAlignedFamily_iff _ _).mpr fun i ↦ Fin.elim0 i⟩
  obtain ⟨g, hmean⟩ := exists_frechetMean_euclideanMean G hn y
  refine ⟨g, fun hal ↦ hy ⟨g, hal⟩, ?_⟩
  rwa [show (fun i ↦ orbitMk G ((g i : V ≃ₗᵢ[ℝ] V) (y i))) = fun i ↦ orbitMk G (y i) from
    funext fun i ↦ orbitMk_smul G (g i) (y i)]

/-- Concrete witness in $\mathbb{R}^2$ under sign invariance from `nonAlignableThreePts`: there
exists a 3-point sample $x$ that is not aligned yet whose Euclidean centroid projects to a global
Fréchet mean in $\mathbb{R}^2 / \{\pm I\}$. -/
theorem exists_signGroup_not_isAlignedFamily_and_isFrechetMeanMetric_euclideanMean :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 2),
      ¬ IsAlignedFamily (signGroup (EuclideanSpace ℝ (Fin 2))) x ∧
        IsFrechetMeanMetric
          (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin 2))) (x i))
          (orbitMk (signGroup (EuclideanSpace ℝ (Fin 2))) (euclideanMean x)) := by
  obtain ⟨g, hnot, hmean⟩ :=
    exists_not_isAlignedFamily_and_isFrechetMeanMetric_euclideanMean
      (signGroup (EuclideanSpace ℝ (Fin 2))) not_isAlignableFamily_nonAlignableThreePts
  exact ⟨fun i ↦ (g i : _ ≃ₗᵢ[ℝ] _) (nonAlignableThreePts i), hnot, hmean⟩

/-- Parametric 3-point configuration $[(\varepsilon, 1), (\varepsilon, -1), (3, 0)]$ in
$\mathbb{R}^2$ disproving sufficiency of pairwise alignment to the Euclidean centroid. -/
noncomputable def centroidCounterexamplePts (ε : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![ε, 1], WithLp.toLp 2 ![ε, -1], WithLp.toLp 2 ![3, 0]]

/-- The Euclidean centroid of `centroidCounterexamplePts ε` is $(1 + \frac{2}{3}\varepsilon, 0)$. -/
theorem euclideanMean_centroidCounterexamplePts (ε : ℝ) :
    euclideanMean (centroidCounterexamplePts ε) = WithLp.toLp 2 ![1 + 2 / 3 * ε, 0] := by
  rw [euclideanMean_apply, Fin.sum_univ_three]
  ext i; fin_cases i
  · simp [centroidCounterexamplePts]; ring
  · simp [centroidCounterexamplePts]

/-- For every $\varepsilon \ge 0$, each of the three points in `centroidCounterexamplePts ε` is
pairwise aligned with the Euclidean centroid $(1 + \frac{2}{3}\varepsilon, 0)$ under sign
invariance. -/
theorem isAligned_pair_centroidCounterexamplePts_euclideanMean {ε : ℝ} (hε : 0 ≤ ε) (i : Fin 3) :
    IsAligned (signGroup (EuclideanSpace ℝ (Fin 2)))
      {centroidCounterexamplePts ε i, euclideanMean (centroidCounterexamplePts ε)} := by
  rw [isAligned_pair_signGroup_iff, euclideanMean_centroidCounterexamplePts,
    inner_euclideanSpace_eq_sum, Fin.sum_univ_two]
  fin_cases i <;> simp [centroidCounterexamplePts] <;> nlinarith

/-- Whenever $\varepsilon \ge 0$ and $\varepsilon^2 + 3\varepsilon < 1$ (in particular for every
$\varepsilon \in (0, 1/4)$), the lifted Fréchet functional of `centroidCounterexamplePts ε` under
sign invariance is strictly smaller at $(1, 2/3)$ than at the Euclidean centroid. -/
theorem frechetFunctional_lt_euclideanMean_centroidCounterexamplePts {ε : ℝ}
    (hε : 0 ≤ ε) (hε_small : ε ^ 2 + 3 * ε < 1) :
    frechetFunctional (signGroup (EuclideanSpace ℝ (Fin 2))) (centroidCounterexamplePts ε)
        (WithLp.toLp 2 ![1, 2 / 3]) <
      frechetFunctional (signGroup (EuclideanSpace ℝ (Fin 2))) (centroidCounterexamplePts ε)
        (euclideanMean (centroidCounterexamplePts ε)) := by
  let x := centroidCounterexamplePts ε
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + 2 / 3 * ε, 0]
  let m₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2 / 3]
  rw [show euclideanMean (centroidCounterexamplePts ε) = μ from
    euclideanMean_centroidCounterexamplePts ε, frechetFunctional_signGroup,
    frechetFunctional_signGroup, Fin.sum_univ_three, Fin.sum_univ_three]
  have nsq : ∀ a b : EuclideanSpace ℝ (Fin 2),
      ‖a - b‖ ^ 2 = (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2 ∧
      ‖a + b‖ ^ 2 = (a.ofLp 0 + b.ofLp 0) ^ 2 + (a.ofLp 1 + b.ofLp 1) ^ 2 := fun a b ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hμ0 : min (‖μ - x 0‖ ^ 2) (‖μ + x 0‖ ^ 2) = (1 - ε / 3) ^ 2 + 1 := by
    rw [(nsq μ (x 0)).1, (nsq μ (x 0)).2]; simp only [μ, x, centroidCounterexamplePts,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [min_eq_left (by nlinarith)]; ring
  have hμ1 : min (‖μ - x 1‖ ^ 2) (‖μ + x 1‖ ^ 2) = (1 - ε / 3) ^ 2 + 1 := by
    rw [(nsq μ (x 1)).1, (nsq μ (x 1)).2]; simp only [μ, x, centroidCounterexamplePts,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [min_eq_left (by nlinarith)]; ring
  have hμ2 : min (‖μ - x 2‖ ^ 2) (‖μ + x 2‖ ^ 2) = (2 / 3 * ε - 2) ^ 2 := by
    rw [(nsq μ (x 2)).1, (nsq μ (x 2)).2]; simp only [μ, x, centroidCounterexamplePts,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; rw [min_eq_left (by nlinarith)]; ring
  have hm0 : min (‖m₀ - x 0‖ ^ 2) (‖m₀ + x 0‖ ^ 2) ≤ (1 - ε) ^ 2 + 1 / 9 :=
    (min_le_left _ _).trans_eq <| by rw [(nsq m₀ (x 0)).1]; simp only [m₀, x,
      centroidCounterexamplePts, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hm1 : min (‖m₀ - x 1‖ ^ 2) (‖m₀ + x 1‖ ^ 2) ≤ (1 + ε) ^ 2 + 1 / 9 :=
    (min_le_right _ _).trans_eq <| by rw [(nsq m₀ (x 1)).2]; simp only [m₀, x,
      centroidCounterexamplePts, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hm2 : min (‖m₀ - x 2‖ ^ 2) (‖m₀ + x 2‖ ^ 2) ≤ 40 / 9 :=
    (min_le_left _ _).trans_eq <| by rw [(nsq m₀ (x 2)).1]; simp only [m₀, x,
      centroidCounterexamplePts, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  change ((3 : ℕ) : ℝ)⁻¹ * (min (‖m₀ - x 0‖ ^ 2) (‖m₀ + x 0‖ ^ 2) +
      min (‖m₀ - x 1‖ ^ 2) (‖m₀ + x 1‖ ^ 2) + min (‖m₀ - x 2‖ ^ 2) (‖m₀ + x 2‖ ^ 2)) <
    ((3 : ℕ) : ℝ)⁻¹ * (min (‖μ - x 0‖ ^ 2) (‖μ + x 0‖ ^ 2) +
      min (‖μ - x 1‖ ^ 2) (‖μ + x 1‖ ^ 2) + min (‖μ - x 2‖ ^ 2) (‖μ + x 2‖ ^ 2))
  rw [hμ0, hμ1, hμ2]; nlinarith

/-- Although every point in `centroidCounterexamplePts ε` is aligned with the Euclidean centroid,
the orbit of the Euclidean centroid is not a Fréchet mean in $\mathbb{R}^2 / \{\pm I\}$ whenever
$0 < \varepsilon < 1/4$. -/
theorem not_isFrechetMeanMetric_euclideanMean_centroidCounterexamplePts {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    (∀ i : Fin 3, IsAligned (signGroup (EuclideanSpace ℝ (Fin 2)))
      {centroidCounterexamplePts ε i, euclideanMean (centroidCounterexamplePts ε)}) ∧
    ¬ IsFrechetMeanMetric
      (fun i ↦ orbitMk (signGroup (EuclideanSpace ℝ (Fin 2))) (centroidCounterexamplePts ε i))
      (orbitMk (signGroup (EuclideanSpace ℝ (Fin 2)))
        (euclideanMean (centroidCounterexamplePts ε))) := by
  refine ⟨fun i ↦ isAligned_pair_centroidCounterexamplePts_euclideanMean hε.1.le i, ?_⟩
  rw [isFrechetMeanMetric_orbitMk_iff]; intro hall
  linarith [frechetFunctional_lt_euclideanMean_centroidCounterexamplePts hε.1.le
    (by nlinarith [hε.1, hε.2]), hall (WithLp.toLp 2 ![1, 2 / 3])]

end FrechetAligned

end Papers.arxiv_2610_24191
