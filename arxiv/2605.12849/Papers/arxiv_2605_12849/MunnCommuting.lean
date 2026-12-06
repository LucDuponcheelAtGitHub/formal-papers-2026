module
/- Source paper attribution (adapted work):
Hongyu Jia and Zhankui Xiao, "Commuting maps of inflated algebras",
arXiv:2605.12849 (v1, 2026-05-13), https://arxiv.org/abs/2605.12849.
Copyright © 2026 Hongyu Jia and Zhankui Xiao.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2605_12849.Defs

/-!
# Commuting Maps on Rectangular Brown--Munn Sandwich Matrix Algebras

This module formalizes the classification of commuting linear maps on rectangular Brown--Munn
sandwich matrix algebras $\mathfrak{M}(m, n, P)$ (`Matrix.MunnAlgebra P`) and their canonical
partial-identity models `Papers.arxiv_2605_12849.CanonicalMunnAlgebra R m n r` following the
concluding remark of
Jia and Xiao (arXiv:2605.12849v1).

Over any commutative ring `R`, every `R`-linear commuting map $\theta$ on
`Papers.arxiv_2605_12849.CanonicalMunnAlgebra R m n r` has the form $\theta(X) = c \cdot X +
\mu(X)$ for a scalar
$c \in R$ and a central-valued `R`-linear map $\mu$, and is therefore a standard commuting map.
Over any field `K`, transporting along the rank normal-form isomorphism
`Papers.arxiv_2605_12849.MunnAlgebra.equivCanonical P` establishes that every `K`-linear commuting
map on
`Matrix.MunnAlgebra P` is standard, and characterizes when every commuting map on
`Matrix.MunnAlgebra P` is proper.

## Main declarations

- `Papers.arxiv_2605_12849.partialOne_eq_min`,
  `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.equivMin`: rank truncation of
  `Matrix.partialOne R n m r` to `min r (min m n)` and the induced non-unital algebra equivalence.
- `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.exists_smul_add_central_of_isCommutingMap`,
  `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.isStandardCommutingMap_of_isCommutingMap`,
  `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.isStandardCommutingMap_iff_isCommutingMap`:
  scalar-plus-central
  decomposition and standardness of commuting maps on
  `Papers.arxiv_2605_12849.CanonicalMunnAlgebra R m n r` over
  arbitrary commutative rings.
- `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.isImproperCommutingMap_id`,
  `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.forall_isProperCommutingMap_iff`: improperness of
  the identity map
  in positive rank-deficient dimensions and properness characterization on canonical rectangular
  Munn algebras over nontrivial commutative rings.
- `Papers.arxiv_2605_12849.MunnAlgebra.exists_smul_add_central_of_isCommutingMap`,
  `Papers.arxiv_2605_12849.MunnAlgebra.isStandardCommutingMap_of_isCommutingMap`,
  `Papers.arxiv_2605_12849.MunnAlgebra.isStandardCommutingMap_iff_isCommutingMap`,
  `Papers.arxiv_2605_12849.MunnAlgebra.forall_isProperCommutingMap_iff`,
  `Papers.arxiv_2605_12849.MunnAlgebra.exists_isImproperCommutingMap_iff`: classification of
  commuting maps and
  characterization of properness on `Matrix.MunnAlgebra P` over fields.

## Source correspondence

- Source file: `Commuting_maps_1.tex` (arXiv:2605.12849v1)
- Section 3 concluding remark on rectangular Munn semigroup algebras $\mathfrak{M}(m, n, P)$
  (`\label{xxsec3}`, following `\label{l29}`):
  `Papers.arxiv_2605_12849.partialOne_eq_min`,
  `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.equivMin`,
  `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.exists_smul_add_central_of_isCommutingMap`,
  `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.isStandardCommutingMap_of_isCommutingMap`,
  `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.isImproperCommutingMap_id`,
  `Papers.arxiv_2605_12849.CanonicalMunnAlgebra.forall_isProperCommutingMap_iff`,
  `Papers.arxiv_2605_12849.MunnAlgebra.isStandardCommutingMap_of_isCommutingMap`,
  `Papers.arxiv_2605_12849.MunnAlgebra.exists_smul_add_central_of_isCommutingMap`,
  `Papers.arxiv_2605_12849.MunnAlgebra.forall_isProperCommutingMap_iff`,
  `Papers.arxiv_2605_12849.MunnAlgebra.exists_isImproperCommutingMap_iff`.

## Formalization Notes

- Statement note on properness at rank zero: when $\mathrm{rank}(P) = 0$, the sandwich product on
  $\mathfrak{M}(m, n, P)$ vanishes identically, so
  $Z(\mathfrak{M}(m, n, P)) = \mathfrak{M}(m, n, P)$ and every linear endomorphism is
  central-valued (hence proper with $z = 0$ and $\mu = \theta$). Accordingly, every commuting map
  on $\mathfrak{M}(m, n, P)$ is proper if and only if $\mathrm{rank}(P) = 0$ or
  $\mathrm{rank}(P) = m = n$
  (`Papers.arxiv_2605_12849.MunnAlgebra.forall_isProperCommutingMap_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2605_12849

open PaperLib
open scoped Matrix

/-! ### Internal transport helpers for scalar-plus-central decompositions -/

section PrivateTransport

private lemma mem_center_map_symm {R A B : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (e : A ≃ₙₐ[R] B) {b : B} (hb : b ∈ NonUnitalSubalgebra.center R B) :
    e.symm b ∈ NonUnitalSubalgebra.center R A := by
  rw [NonUnitalSubalgebra.mem_center_iff] at hb ⊢
  intro a
  calc
    a * e.symm b = e.symm (e a) * e.symm b := by simp
    _ = e.symm (e a * b) := (map_mul e.symm _ _).symm
    _ = e.symm (b * e a) := by rw [hb (e a)]
    _ = e.symm b * a := by simp [map_mul]

private lemma exists_smul_add_central_of_conjLinearMap {R A B : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (e : A ≃ₙₐ[R] B) {θ : A →ₗ[R] A}
    (h : ∃ c : R, ∃ μ : B →ₗ[R] B,
      (∀ y, μ y ∈ NonUnitalSubalgebra.center R B) ∧
        ∀ y, e.conjLinearMap θ y = c • y + μ y) :
    ∃ c : R, ∃ μ : A →ₗ[R] A,
      (∀ x, μ x ∈ NonUnitalSubalgebra.center R A) ∧ ∀ x, θ x = c • x + μ x := by
  rcases h with ⟨c, μ, hμ, hEq⟩
  refine ⟨c, e.symm.conjLinearMap μ, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa using mem_center_map_symm e (hμ (e x))
  · have hx := congrArg e.symm (hEq (e x))
    simpa [map_add, map_smul] using hx

private lemma exists_smul_add_central_of_opConj {R A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {θ : A →ₗ[R] A}
    (h : ∃ c : R, ∃ μ : Aᵐᵒᵖ →ₗ[R] Aᵐᵒᵖ,
      (∀ u, μ u ∈ NonUnitalSubalgebra.center R Aᵐᵒᵖ) ∧
        ∀ u, LinearMap.opConj θ u = c • u + μ u) :
    ∃ c : R, ∃ μ : A →ₗ[R] A,
      (∀ x, μ x ∈ NonUnitalSubalgebra.center R A) ∧ ∀ x, θ x = c • x + μ x := by
  rcases h with ⟨c, μ, hμ, hEq⟩
  refine ⟨c, LinearMap.opConj.symm μ, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [NonUnitalSubalgebra.mem_center_iff]
    intro a
    exact MulOpposite.op_injective
      ((NonUnitalSubalgebra.mem_center_iff.mp (hμ (MulOpposite.op x)) (MulOpposite.op a)).symm)
  · simpa using congrArg MulOpposite.unop (hEq (MulOpposite.op x))

private lemma lie_apply_eq_zero_of_mem_center {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] {ψ : A →ₗ[R] A}
    (hψ : ψ.IsCommutingMap) (x : A) {y : A} (hy : ψ y ∈ NonUnitalSubalgebra.center R A) :
    ⁅ψ x, y⁆ = 0 := by
  rw [hψ.lie_eq x y, Ring.lie_def, (NonUnitalSubalgebra.mem_center_iff.mp hy x).symm, sub_self]

end PrivateTransport

/-! ### Internal full matrix algebra commuting-map lemma -/

section PrivateFullMatrix
variable {R : Type*} [CommRing R] {n : ℕ}

private lemma matrix_single_one_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq α]
    [DecidableEq β] (a : α) (b : β) (M : Matrix β γ R) (x : α) (y : γ) :
    (Matrix.single a b (1 : R) * M) x y = if x = a then M b y else 0 := by
  rw [Matrix.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp
    · intro z _ hzb; rw [Matrix.single_apply]; simp [Ne.symm hzb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · simp only [hxa, ↓reduceIte]
    exact Finset.sum_eq_zero fun z _ ↦ by rw [Matrix.single_apply]; simp [Ne.symm hxa]

private lemma matrix_mul_single_one_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    [DecidableEq γ] (M : Matrix α β R) (a : β) (b : γ) (x : α) (y : γ) :
    (M * Matrix.single a b (1 : R)) x y = if y = b then M x a else 0 := by
  rw [Matrix.mul_apply]
  by_cases hyb : y = b
  · subst hyb
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro z _ hza; rw [Matrix.single_apply]; simp [Ne.symm hza]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hyb, ↓reduceIte]
    exact Finset.sum_eq_zero fun z _ ↦ by rw [Matrix.single_apply]; simp [Ne.symm hyb]

private lemma matrix_lie_single_apply (M : Matrix (Fin n) (Fin n) R) (a b x y : Fin n) :
    ⁅M, Matrix.single a b (1 : R)⁆ x y =
      (if y = b then M x a else 0) - (if x = a then M b y else 0) := by
  rw [Ring.lie_def, Matrix.sub_apply, matrix_mul_single_one_apply, matrix_single_one_apply_aux]
where
  matrix_single_one_apply_aux :
      (Matrix.single a b (1 : R) * M) x y = if x = a then M b y else 0 :=
    matrix_single_one_mul_apply a b M x y

private lemma single_lie_matrix_apply (a b : Fin n) (M : Matrix (Fin n) (Fin n) R)
    (x y : Fin n) :
    ⁅Matrix.single a b (1 : R), M⁆ x y =
      (if x = a then M b y else 0) - (if y = b then M x a else 0) := by
  rw [Ring.lie_def, Matrix.sub_apply, matrix_single_one_mul_apply, matrix_mul_single_one_apply]

private lemma matrix_mem_center_of_off_zero_and_const_diag {M : Matrix (Fin n) (Fin n) R}
    (hoff : ∀ u v : Fin n, u ≠ v → M u v = 0) {d : R} (hdiag : ∀ u : Fin n, M u u = d) :
    M ∈ NonUnitalSubalgebra.center R (Matrix (Fin n) (Fin n) R) := by
  rw [Matrix.mem_center_nonUnitalSubalgebra_iff]
  refine ⟨d, ?_⟩
  ext u v
  by_cases huv : u = v
  · subst huv; simp [Matrix.scalar_apply, hdiag u]
  · simp [Matrix.scalar_apply, huv, hoff u v huv]

private lemma commuting_apply_single_diag_off
    {ψ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R} (hψ : ψ.IsCommutingMap)
    (k u v : Fin n) (huv : u ≠ v) :
    ψ (Matrix.single k k 1) u v = 0 := by
  have hcol : ∀ j w : Fin n, w ≠ j → ψ (Matrix.single j j 1) w j = 0 := fun j w hwj ↦ by
    have h := congrFun (congrFun (hψ.lie_self (Matrix.single j j 1)) w) j
    simpa [matrix_lie_single_apply, hwj] using h
  have h := congrFun (congrFun
    (hψ.lie_eq (Matrix.single k k 1) (Matrix.single v v 1)) u) v
  rw [matrix_lie_single_apply, single_lie_matrix_apply] at h
  simp only [↓reduceIte, huv, sub_zero] at h
  have h1 : (if u = k then ψ (Matrix.single v v 1) k v else 0) = 0 := by
    split_ifs with huk
    · exact hcol v k (huk ▸ huv)
    · rfl
  have h2 : (if v = k then ψ (Matrix.single v v 1) u k else 0) = 0 := by
    split_ifs with hvk
    · subst hvk; exact hcol v u huv
    · rfl
  rw [h1, h2, sub_zero] at h
  exact h

private lemma commuting_single_diag_mem_center_of_off_eq_zero
    {ψ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R} (hψ : ψ.IsCommutingMap)
    {i₀ j₀ : Fin n} (hij₀ : i₀ ≠ j₀) (h0 : ψ (Matrix.single i₀ j₀ 1) i₀ j₀ = 0) (j : Fin n) :
    ψ (Matrix.single j j 1) ∈ NonUnitalSubalgebra.center R (Matrix (Fin n) (Fin n) R) := by
  have hi₀_center :
      ψ (Matrix.single i₀ i₀ 1) ∈ NonUnitalSubalgebra.center R (Matrix (Fin n) (Fin n) R) := by
    refine matrix_mem_center_of_off_zero_and_const_diag
      (commuting_apply_single_diag_off hψ i₀) (d := ψ (Matrix.single i₀ i₀ 1) i₀ i₀) fun u ↦ ?_
    have hj₀_eq : ψ (Matrix.single i₀ i₀ 1) j₀ j₀ = ψ (Matrix.single i₀ i₀ 1) i₀ i₀ := by
      have h := congrFun (congrFun
        (hψ.lie_eq (Matrix.single i₀ i₀ 1) (Matrix.single i₀ j₀ 1)) i₀) j₀
      rw [matrix_lie_single_apply, single_lie_matrix_apply] at h
      simp only [↓reduceIte, hij₀.symm, h0, sub_zero] at h
      exact (sub_eq_zero.mp h).symm
    by_cases hui : u = i₀
    · subst hui; rfl
    · by_cases huj : u = j₀
      · subst huj; exact hj₀_eq
      · have h := congrFun (congrFun
          (hψ.lie_eq (Matrix.single i₀ i₀ 1) (Matrix.single j₀ u 1)) j₀) u
        rw [matrix_lie_single_apply, single_lie_matrix_apply] at h
        simp only [↓reduceIte, hij₀.symm, hui, sub_self] at h
        exact (sub_eq_zero.mp h).symm.trans hj₀_eq
  by_cases hji : j = i₀
  · subst hji; exact hi₀_center
  · have hij : i₀ ≠ j := Ne.symm hji
    have hj0 : ψ (Matrix.single i₀ j 1) i₀ j = 0 := by
      have hlie : ⁅Matrix.single i₀ i₀ (1 : R), ψ (Matrix.single i₀ j 1)⁆ = 0 := by
        rw [← hψ.lie_eq, Ring.lie_def,
          NonUnitalSubalgebra.mem_center_iff.mp hi₀_center (Matrix.single i₀ j (1 : R)), sub_self]
      have h := congrFun (congrFun hlie i₀) j
      rw [single_lie_matrix_apply] at h
      simpa [hji] using h
    refine matrix_mem_center_of_off_zero_and_const_diag
      (commuting_apply_single_diag_off hψ j) (d := ψ (Matrix.single j j 1) i₀ i₀) fun u ↦ ?_
    have hjj_eq : ψ (Matrix.single j j 1) j j = ψ (Matrix.single j j 1) i₀ i₀ := by
      have h := congrFun (congrFun
        (hψ.lie_eq (Matrix.single i₀ j 1) (Matrix.single j j 1)) i₀) j
      rw [matrix_lie_single_apply, single_lie_matrix_apply] at h
      simp only [↓reduceIte, hij, hj0, zero_sub, neg_zero] at h
      exact sub_eq_zero.mp h.symm
    by_cases hui : u = i₀
    · subst hui; rfl
    · by_cases huj : u = j
      · subst huj; exact hjj_eq
      · have h := congrFun (congrFun
          (hψ.lie_eq (Matrix.single j j 1) (Matrix.single i₀ u 1)) i₀) u
        rw [matrix_lie_single_apply, single_lie_matrix_apply] at h
        simp only [↓reduceIte, hij, huj, sub_self] at h
        exact (sub_eq_zero.mp h).symm

private lemma isProperCommutingMap_matrix_of_isCommutingMap
    {θ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R} (hθ : θ.IsCommutingMap) :
    θ.IsProperCommutingMap := by
  by_cases hn : n ≤ 1
  · refine LinearMap.isProperCommutingMap_of_forall_mem_center fun X ↦ ?_
    rw [NonUnitalSubalgebra.mem_center_iff]
    intro Y
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hi : i = k := Fin.ext (by omega)
    have hj : j = k := Fin.ext (by omega)
    subst hi; subst hj; exact mul_comm _ _
  · let i₀ : Fin n := ⟨0, by omega⟩
    let j₀ : Fin n := ⟨1, by omega⟩
    have hij₀ : i₀ ≠ j₀ := Fin.ne_of_val_ne (by simp [i₀, j₀])
    let c : R := θ (Matrix.single i₀ j₀ 1) i₀ j₀
    let ψ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R := θ - c • LinearMap.id
    have hψ : ψ.IsCommutingMap := hθ.sub (LinearMap.isCommutingMap_id.smul c)
    have h0 : ψ (Matrix.single i₀ j₀ 1) i₀ j₀ = 0 := by simp [ψ, c]
    have hdiag_center := commuting_single_diag_mem_center_of_off_eq_zero hψ hij₀ h0
    have hoff_all : ∀ Y : Matrix (Fin n) (Fin n) R, ∀ u v : Fin n, u ≠ v → ψ Y u v = 0 := by
      intro Y u v huv
      have h := congrFun (congrFun
        (lie_apply_eq_zero_of_mem_center hψ Y (hdiag_center v)) u) v
      rw [matrix_lie_single_apply] at h
      simpa [huv] using h
    have hψ_center : ∀ X : Matrix (Fin n) (Fin n) R,
        ψ X ∈ NonUnitalSubalgebra.center R (Matrix (Fin n) (Fin n) R) := by
      intro X
      refine matrix_mem_center_of_off_zero_and_const_diag (hoff_all X) (d := ψ X i₀ i₀) fun u ↦ ?_
      by_cases hui : u = i₀
      · subst hui; rfl
      · have he_eq : ψ (Matrix.single u i₀ 1) u u = ψ (Matrix.single u i₀ 1) i₀ i₀ := by
          have h := congrFun (congrFun (hψ.lie_self (Matrix.single u i₀ 1)) u) i₀
          rw [matrix_lie_single_apply] at h
          simpa using sub_eq_zero.mp h
        have hX_lie := congrFun (congrFun (hψ.lie_eq X (Matrix.single u i₀ 1)) u) i₀
        rw [matrix_lie_single_apply] at hX_lie
        simp only [↓reduceIte] at hX_lie
        have hrhs : ⁅X, ψ (Matrix.single u i₀ 1)⁆ u i₀ = 0 := by
          rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
            Finset.sum_eq_single i₀, Finset.sum_eq_single u]
          · rw [he_eq, mul_comm, sub_self]
          · intro k _ hku; rw [hoff_all _ u k hku.symm, zero_mul]
          · intro hu; exact absurd (Finset.mem_univ u) hu
          · intro k _ hki; rw [hoff_all _ k i₀ hki, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        rw [hrhs] at hX_lie
        exact sub_eq_zero.mp hX_lie
    have hz : Matrix.scalar (Fin n) c ∈
        NonUnitalSubalgebra.center R (Matrix (Fin n) (Fin n) R) :=
      Matrix.mem_center_nonUnitalSubalgebra_iff.mpr ⟨c, rfl⟩
    refine (LinearMap.isProperCommutingMap_def θ).mpr
      ⟨Matrix.scalar (Fin n) c, hz, ψ, hψ_center, ?_⟩
    intro X
    have hsc : Matrix.scalar (Fin n) c * X = c • X := by
      ext u v; simp [Matrix.scalar_apply]
    rw [hsc]
    simp [ψ]

end PrivateFullMatrix

/-! ### Rank truncation of `Matrix.partialOne` -/

/-- Truncating the rank parameter `r` of `Matrix.partialOne R n m r` to `min r (min m n)` leaves
the `n × m` partial identity matrix unchanged. -/
theorem partialOne_eq_min {R : Type*} [Zero R] [One R] (n m r : ℕ) :
    Matrix.partialOne R n m r = Matrix.partialOne R n m (min r (min m n)) := by
  ext i j
  simp only [Matrix.partialOne_apply]
  have hij : (i.1 = j.1 ∧ i.1 < r) ↔ (i.1 = j.1 ∧ i.1 < min r (min m n)) := by omega
  simp [hij]

/-! ### Commuting maps on canonical rectangular Munn algebras -/

namespace CanonicalMunnAlgebra

section EquivMin
variable {R : Type*} [CommRing R]

/-- Canonical non-unital `R`-algebra equivalence identifying `CanonicalMunnAlgebra R m n r` with
`CanonicalMunnAlgebra R m n (min r (min m n))`. -/
def equivMin (m n r : ℕ) :
    CanonicalMunnAlgebra R m n r ≃ₙₐ[R] CanonicalMunnAlgebra R m n (min r (min m n)) :=
  Matrix.MunnAlgebra.congr (partialOne_eq_min n m r)

/-- Definitional unfolding of `CanonicalMunnAlgebra.equivMin`. -/
theorem equivMin_def (m n r : ℕ) :
    equivMin (R := R) m n r = Matrix.MunnAlgebra.congr (partialOne_eq_min n m r) := rfl

@[simp, grind =] theorem toMatrix_equivMin_apply {m n r : ℕ} (X : CanonicalMunnAlgebra R m n r) :
    (equivMin m n r X).toMatrix = X.toMatrix := rfl

@[simp, grind =] theorem toMatrix_equivMin_symm_apply {m n r : ℕ}
    (Y : CanonicalMunnAlgebra R m n (min r (min m n))) :
    ((equivMin m n r).symm Y).toMatrix = Y.toMatrix := rfl

end EquivMin

section PrivateRectHelpers
variable {R : Type*} [CommRing R] {m n r : ℕ}

private def canonicalIdem (R : Type*) [Zero R] [One R] (m n r : ℕ) :
    CanonicalMunnAlgebra R m n r :=
  ⟨Matrix.partialOne R m n r⟩

private lemma partialOne_mul_partialOne_self {p q k : ℕ} (hk : k ≤ q) :
    Matrix.partialOne R p q k * Matrix.partialOne R q p k = Matrix.partialOne R p p k := by
  ext a b
  rw [Matrix.mul_apply, Matrix.partialOne_apply]
  by_cases hab : a.1 = b.1 ∧ a.1 < k
  · have hb : b.1 < k := hab.1 ▸ hab.2
    simp only [hab.1, hb, and_self, ↓reduceIte]
    let l₀ : Fin q := ⟨a.1, hab.2.trans_le hk⟩
    rw [Finset.sum_eq_single l₀]
    · simp [l₀, hab.1, hb]
    · intro l _ hl
      have hne : a.1 ≠ l.1 := fun he ↦ hl (Fin.ext he.symm)
      simp [hne]
    · intro hl₀; exact absurd (Finset.mem_univ l₀) hl₀
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Matrix.partialOne_apply, Matrix.partialOne_apply]
    by_cases hal : a.1 = l.1 ∧ a.1 < k
    · have hlb : ¬ (l.1 = b.1 ∧ l.1 < k) := fun ⟨h1, _⟩ ↦ hab ⟨hal.1.trans h1, hal.2⟩
      simp [hlb]
    · simp [hal]

private lemma toMatrix_canonicalIdem_mul (hrn : r ≤ n)
    (Y : CanonicalMunnAlgebra R m n r) (i : Fin m) (j : Fin n) :
    (canonicalIdem R m n r * Y).toMatrix i j = if i.1 < r then Y.toMatrix i j else 0 := by
  rw [Matrix.MunnAlgebra.toMatrix_mul, canonicalIdem, partialOne_mul_partialOne_self hrn,
    Matrix.mul_apply]
  by_cases hi : i.1 < r
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki
      have hne : i.1 ≠ k.1 := fun he ↦ hki (Fin.ext he.symm)
      simp [hne]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hi]

private lemma toMatrix_mul_canonicalIdem (hrm : r ≤ m)
    (Y : CanonicalMunnAlgebra R m n r) (i : Fin m) (j : Fin n) :
    (Y * canonicalIdem R m n r).toMatrix i j = if j.1 < r then Y.toMatrix i j else 0 := by
  rw [Matrix.MunnAlgebra.toMatrix_mul, canonicalIdem, Matrix.mul_assoc,
    partialOne_mul_partialOne_self hrm, Matrix.mul_apply]
  by_cases hj : j.1 < r
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      have hne : k.1 ≠ j.1 := fun he ↦ hkj (Fin.ext he)
      simp [hne]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : ¬ (k.1 = j.1 ∧ k.1 < r) := fun ⟨he, hlt⟩ ↦ hj (he ▸ hlt)
    simp [hnot]

private lemma toMatrix_lie_canonicalIdem (hrm : r ≤ m) (hrn : r ≤ n)
    (Y : CanonicalMunnAlgebra R m n r) (i : Fin m) (j : Fin n) :
    ⁅Y, canonicalIdem R m n r⁆.toMatrix i j =
      (if j.1 < r then Y.toMatrix i j else 0) - (if i.1 < r then Y.toMatrix i j else 0) := by
  rw [Ring.lie_def, Matrix.MunnAlgebra.toMatrix_sub, Matrix.sub_apply,
    toMatrix_mul_canonicalIdem hrm, toMatrix_canonicalIdem_mul hrn]

private lemma mem_center_of_lie_canonicalIdem_and_topLeft_zero (hrm : r ≤ m) (hrn : r < n)
    {W : CanonicalMunnAlgebra R m n r} (hlie : ⁅W, canonicalIdem R m n r⁆ = 0)
    (htop : ∀ x y : Fin r,
      W.toMatrix ⟨x.1, x.2.trans_le hrm⟩ ⟨y.1, y.2.trans hrn⟩ = 0) :
    W ∈ NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r) := by
  rw [mem_center_canonicalMunnAlgebra_iff_of_lt (Or.inr hrn)]
  intro i j hij
  rw [mem_activeIndices, mem_activeIndices] at hij
  by_cases hi : i.1 < r
  · by_cases hj : j.1 < r
    · exact htop ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · have h := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix hlie) i) j
      rw [toMatrix_lie_canonicalIdem hrm hrn.le] at h
      simpa [hi, hj] using h
  · have hj : j.1 < r := hij.resolve_left hi
    have h := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix hlie) i) j
    rw [toMatrix_lie_canonicalIdem hrm hrn.le] at h
    simpa [hi, hj] using h

private lemma toMatrix_canonicalMunnUnit_mul (hrm : r ≤ m) (p : Fin m) (q : Fin n)
    (W : CanonicalMunnAlgebra R m n r) (a : Fin m) (b : Fin n) :
    (canonicalMunnUnit R m n r p q * W).toMatrix a b =
      if hq : q.1 < r then (if a = p then W.toMatrix ⟨q.1, hq.trans_le hrm⟩ b else 0) else 0 := by
  rw [Matrix.MunnAlgebra.toMatrix_mul, toMatrix_canonicalMunnUnit, Matrix.mul_apply]
  by_cases hq : q.1 < r
  · simp only [hq, ↓reduceDIte]
    let k₀ : Fin m := ⟨q.1, hq.trans_le hrm⟩
    rw [Finset.sum_eq_single k₀]
    · rw [matrix_single_one_mul_apply, Matrix.partialOne_apply]
      by_cases hap : a = p <;> simp [hap, k₀, hq]
    · intro k _ hk
      rw [matrix_single_one_mul_apply, Matrix.partialOne_apply]
      have hne : q.1 ≠ k.1 := fun he ↦ hk (Fin.ext he.symm)
      simp [hne]
    · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
  · simp only [hq, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [matrix_single_one_mul_apply, Matrix.partialOne_apply]
    simp [hq]

private lemma toMatrix_mul_canonicalMunnUnit (hrn : r ≤ n) (W : CanonicalMunnAlgebra R m n r)
    (p : Fin m) (q : Fin n) (a : Fin m) (b : Fin n) :
    (W * canonicalMunnUnit R m n r p q).toMatrix a b =
      if hp : p.1 < r then (if b = q then W.toMatrix a ⟨p.1, hp.trans_le hrn⟩ else 0) else 0 := by
  rw [Matrix.MunnAlgebra.toMatrix_mul, toMatrix_canonicalMunnUnit, Matrix.mul_assoc,
    Matrix.mul_apply]
  by_cases hp : p.1 < r
  · simp only [hp, ↓reduceDIte]
    let l₀ : Fin n := ⟨p.1, hp.trans_le hrn⟩
    rw [Finset.sum_eq_single l₀]
    · rw [matrix_mul_single_one_apply, Matrix.partialOne_apply]
      by_cases hbq : b = q <;> simp [hbq, l₀, hp]
    · intro l _ hl
      rw [matrix_mul_single_one_apply, Matrix.partialOne_apply]
      have hne : l.1 ≠ p.1 := fun he ↦ hl (Fin.ext he)
      simp [hne]
    · intro hl₀; exact absurd (Finset.mem_univ l₀) hl₀
  · simp only [hp, ↓reduceDIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [matrix_mul_single_one_apply, Matrix.partialOne_apply]
    have hnot : ¬ (l.1 = p.1 ∧ l.1 < r) := fun ⟨he, hlt⟩ ↦ hp (he ▸ hlt)
    simp [hnot]

private lemma toMatrix_lie_canonicalMunnUnit_inactive (hrm : r ≤ m) (hrn : r ≤ n)
    (W : CanonicalMunnAlgebra R m n r) {p : Fin m} {q : Fin n} (hp : p.1 < r) (hq : ¬ q.1 < r)
    (a : Fin m) :
    ⁅W, canonicalMunnUnit R m n r p q⁆.toMatrix a q = W.toMatrix a ⟨p.1, hp.trans_le hrn⟩ := by
  rw [Ring.lie_def, Matrix.MunnAlgebra.toMatrix_sub, Matrix.sub_apply,
    toMatrix_mul_canonicalMunnUnit hrn, toMatrix_canonicalMunnUnit_mul hrm]
  simp [hp, hq]

private lemma exists_smul_add_central_of_lt_width (hr0 : 0 < r) (hrm : r ≤ m) (hrn : r < n)
    {θ : CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r}
    (hθ : θ.IsCommutingMap) :
    ∃ c : R, ∃ μ : CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r,
      (∀ X, μ X ∈ NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r)) ∧
        ∀ X, θ X = c • X + μ X := by
  let E : CanonicalMunnAlgebra R m n r := canonicalIdem R m n r
  let ix : Fin r → Fin m := fun x ↦ ⟨x.1, x.2.trans_le hrm⟩
  let jx : Fin r → Fin n := fun x ↦ ⟨x.1, x.2.trans hrn⟩
  let j₀ : Fin n := ⟨r, hrn⟩
  have hj₀ : ¬ j₀.1 < r := Nat.lt_irrefl r
  let z₀ : Fin r := ⟨0, hr0⟩
  let c : R := (θ E).toMatrix (ix z₀) (jx z₀)
  let μ : CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r :=
    θ - c • LinearMap.id
  have hμ : μ.IsCommutingMap := hθ.sub (LinearMap.isCommutingMap_id.smul c)
  have hθE_rel : ∀ x y u v : Fin r,
      (if u = x then (θ E).toMatrix (ix y) (jx v) else 0) -
        (if v = y then (θ E).toMatrix (ix u) (jx x) else 0) = 0 := by
    intro x y u v
    have hlhs : ⁅θ (canonicalMunnUnit R m n r (ix x) (jx y)), E⁆.toMatrix (ix u) (jx v) = 0 := by
      rw [toMatrix_lie_canonicalIdem hrm hrn.le]
      simp [ix, jx, u.2, v.2]
    have h_eq := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix
      (hθ.lie_eq (canonicalMunnUnit R m n r (ix x) (jx y)) E).symm) (ix u)) (jx v)
    rw [hlhs, Ring.lie_def, Matrix.MunnAlgebra.toMatrix_sub, Matrix.sub_apply,
      toMatrix_canonicalMunnUnit_mul hrm, toMatrix_mul_canonicalMunnUnit hrn.le] at h_eq
    have hux : (ix u = ix x) ↔ (u = x) := by simp [ix, Fin.ext_iff]
    have hvy : (jx v = jx y) ↔ (v = y) := by simp [jx, Fin.ext_iff]
    simpa [ix, jx, x.2, y.2, hux, hvy] using h_eq
  have hμE_center : μ E ∈ NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r) := by
    refine mem_center_of_lie_canonicalIdem_and_topLeft_zero hrm hrn (hμ.lie_self E) fun a b ↦ ?_
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.MunnAlgebra.toMatrix_sub,
      Matrix.MunnAlgebra.toMatrix_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hEab : E.toMatrix (ix a) (jx b) = if a = b then 1 else 0 := by
      simp [E, canonicalIdem, ix, jx, Fin.ext_iff, a.2]
    rw [hEab]
    by_cases hab : a = b
    · subst hab
      have hdiag := hθE_rel z₀ a z₀ a
      simp only [↓reduceIte, mul_one] at hdiag ⊢
      rw [sub_eq_zero.mp hdiag, sub_self]
    · have hoff := hθE_rel a a a b
      simp only [↓reduceIte, Ne.symm hab, sub_zero] at hoff
      simp only [hab, ↓reduceIte, mul_zero, sub_zero]
      exact hoff
  have hμ_lie_E : ∀ X, ⁅μ X, E⁆ = 0 := fun X ↦
    lie_apply_eq_zero_of_mem_center hμ X hμE_center
  have hμ_off12 : ∀ X (i : Fin m) (j : Fin n), i.1 < r → ¬ j.1 < r → (μ X).toMatrix i j = 0 := by
    intro X i j hi hj
    have h := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix (hμ_lie_E X)) i) j
    rw [toMatrix_lie_canonicalIdem hrm hrn.le] at h
    simpa [hi, hj] using h
  have hμ_unit_center : ∀ z p : Fin r,
      μ (canonicalMunnUnit R m n r (ix z) (jx p)) ∈
        NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r) := by
    intro z p
    refine mem_center_of_lie_canonicalIdem_and_topLeft_zero hrm hrn
      (hμ_lie_E _) fun x y ↦ ?_
    let uy := canonicalMunnUnit R m n r (ix y) j₀
    have h := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix
      (hμ.lie_eq (canonicalMunnUnit R m n r (ix z) (jx p)) uy)) (ix x)) j₀
    rw [toMatrix_lie_canonicalMunnUnit_inactive hrm hrn.le _ y.2 hj₀,
      Ring.lie_def, Matrix.MunnAlgebra.toMatrix_sub, Matrix.sub_apply,
      toMatrix_canonicalMunnUnit_mul hrm, toMatrix_mul_canonicalMunnUnit hrn.le] at h
    have hj₀_ne : j₀ ≠ jx p := Fin.ne_of_val_ne p.2.ne'
    have hp_j₀ : (μ uy).toMatrix (ix p) j₀ = 0 := hμ_off12 uy (ix p) j₀ p.2 hj₀
    simpa [ix, jx, z.2, p.2, hj₀_ne, hp_j₀] using h
  have hμ_uy_center : ∀ y : Fin r,
      μ (canonicalMunnUnit R m n r (ix y) j₀) ∈
        NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r) := by
    intro y
    let uy := canonicalMunnUnit R m n r (ix y) j₀
    have huy_yy : (μ uy).toMatrix (ix y) (jx y) = 0 := by
      have h :=
        congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix (hμ.lie_self uy)) (ix y)) j₀
      rwa [toMatrix_lie_canonicalMunnUnit_inactive hrm hrn.le _ y.2 hj₀] at h
    have huy_rel : ∀ x z p w : Fin r,
        (if w = p then (μ uy).toMatrix (ix x) (jx z) else 0) -
          (if x = z then (μ uy).toMatrix (ix p) (jx w) else 0) = 0 := by
      intro x z p w
      have h := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix
        (lie_apply_eq_zero_of_mem_center hμ uy (hμ_unit_center z p))) (ix x)) (jx w)
      rw [Ring.lie_def, Matrix.MunnAlgebra.toMatrix_sub, Matrix.sub_apply,
        toMatrix_mul_canonicalMunnUnit hrn.le, toMatrix_canonicalMunnUnit_mul hrm] at h
      have hwp : (jx w = jx p) ↔ (w = p) := by simp [jx, Fin.ext_iff]
      have hxz : (ix x = ix z) ↔ (x = z) := by simp [ix, Fin.ext_iff]
      simpa [ix, jx, z.2, p.2, hwp, hxz] using h
    refine mem_center_of_lie_canonicalIdem_and_topLeft_zero hrm hrn (hμ_lie_E uy) fun x p ↦ ?_
    by_cases hxp : x = p
    · subst hxp
      have h := huy_rel y y x x
      simp only [↓reduceIte, huy_yy, zero_sub, neg_eq_zero] at h
      exact h
    · have h := huy_rel x p p p
      simpa [hxp] using h
  refine ⟨c, μ, fun X ↦ ?_, fun X ↦ by simp [μ]⟩
  refine mem_center_of_lie_canonicalIdem_and_topLeft_zero hrm hrn (hμ_lie_E X) fun x y ↦ ?_
  have h := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix
    (lie_apply_eq_zero_of_mem_center hμ X (hμ_uy_center y))) (ix x)) j₀
  rwa [toMatrix_lie_canonicalMunnUnit_inactive hrm hrn.le _ y.2 hj₀] at h

end PrivateRectHelpers

section MainCanonical
variable {R : Type*} [CommRing R]

private lemma exists_smul_add_central_of_le {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {θ : CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r}
    (hθ : θ.IsCommutingMap) :
    ∃ c : R, ∃ μ : CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r,
      (∀ X, μ X ∈ NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r)) ∧
        ∀ X, θ X = c • X + μ X := by
  by_cases hr0 : r = 0
  · subst hr0
    let e0 := Matrix.MunnAlgebra.congr (Matrix.partialOne_zero R n m)
    refine exists_smul_add_central_of_conjLinearMap e0 ⟨0, e0.conjLinearMap θ, ?_, ?_⟩
    · intro Y; rw [Matrix.MunnAlgebra.center_zero]; trivial
    · intro Y; simp
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    by_cases hrn_lt : r < n
    · exact exists_smul_add_central_of_lt_width hr_pos hrm hrn_lt hθ
    · have hrn_eq : r = n := le_antisymm hrn (not_lt.mp hrn_lt)
      by_cases hrm_lt : r < m
      · let eT : (CanonicalMunnAlgebra R m n r)ᵐᵒᵖ ≃ₙₐ[R] CanonicalMunnAlgebra R n m r :=
          (Matrix.MunnAlgebra.transposeOppositeEquiv (Matrix.partialOne R n m r)).trans
            (Matrix.MunnAlgebra.congr (Matrix.transpose_partialOne R n m r))
        have hθ_op : (eT.conjLinearMap (LinearMap.opConj θ)).IsCommutingMap := by
          rw [eT.isCommutingMap_conjLinearMap_iff, LinearMap.isCommutingMap_opConj_iff]
          exact hθ
        exact exists_smul_add_central_of_opConj
          (exists_smul_add_central_of_conjLinearMap eT
            (exists_smul_add_central_of_lt_width hr_pos hrn_eq.le hrm_lt hθ_op))
      · have hrm_eq : r = m := le_antisymm hrm (not_lt.mp hrm_lt)
        subst hrm_eq
        subst hrn_eq
        let e1 : CanonicalMunnAlgebra R r r r ≃ₙₐ[R] Matrix (Fin r) (Fin r) R :=
          (Matrix.MunnAlgebra.congr (Matrix.partialOne_self R r)).trans
            Matrix.MunnAlgebra.oneNonUnitalAlgEquiv
        have hθ1 : (e1.conjLinearMap θ).IsCommutingMap :=
          (e1.isCommutingMap_conjLinearMap_iff).mpr hθ
        rcases (LinearMap.isProperCommutingMap_def (e1.conjLinearMap θ)).mp
          (isProperCommutingMap_matrix_of_isCommutingMap hθ1) with ⟨z, hz, μ, hμ, hEq⟩
        rcases Matrix.mem_center_nonUnitalSubalgebra_iff.mp hz with ⟨c, rfl⟩
        refine exists_smul_add_central_of_conjLinearMap e1 ⟨c, μ, hμ, fun M ↦ ?_⟩
        rw [hEq M]
        congr 1
        ext u v
        simp [Matrix.scalar_apply]

/-- Over any commutative ring `R`, every commuting `R`-linear map `θ` on
`CanonicalMunnAlgebra R m n r` admits a scalar-plus-central decomposition `θ X = c • X + μ X` with
`μ` valued in the center of `CanonicalMunnAlgebra R m n r`. -/
theorem exists_smul_add_central_of_isCommutingMap {m n r : ℕ}
    {θ : CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r}
    (hθ : θ.IsCommutingMap) :
    ∃ c : R, ∃ μ : CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r,
      (∀ X, μ X ∈ NonUnitalSubalgebra.center R (CanonicalMunnAlgebra R m n r)) ∧
        ∀ X, θ X = c • X + μ X := by
  have hk_eq : Matrix.partialOne R n m r = Matrix.partialOne R n m (min r (min m n)) :=
    partialOne_eq_min n m r
  generalize hk : min r (min m n) = k at hk_eq
  have hkm : k ≤ m := hk ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hkn : k ≤ n := hk ▸ (min_le_right _ _).trans (min_le_right _ _)
  let e : CanonicalMunnAlgebra R m n r ≃ₙₐ[R] CanonicalMunnAlgebra R m n k :=
    Matrix.MunnAlgebra.congr hk_eq
  exact exists_smul_add_central_of_conjLinearMap e
    (exists_smul_add_central_of_le hkm hkn ((e.isCommutingMap_conjLinearMap_iff).mpr hθ))

/-- Over any commutative ring `R`, every commuting `R`-linear map on `CanonicalMunnAlgebra R m n r`
is a standard commuting map. -/
theorem isStandardCommutingMap_of_isCommutingMap {m n r : ℕ}
    {θ : CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r}
    (hθ : θ.IsCommutingMap) : θ.IsStandardCommutingMap := by
  rcases exists_smul_add_central_of_isCommutingMap hθ with ⟨c, μ, hμ, hEq⟩
  exact LinearMap.IsStandardCommutingMap.of_smul_add_central c μ hμ hEq

/-- Equivalence between `LinearMap.IsStandardCommutingMap` and `LinearMap.IsCommutingMap` on
`CanonicalMunnAlgebra R m n r`. -/
theorem isStandardCommutingMap_iff_isCommutingMap {m n r : ℕ}
    {θ : CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r} :
    θ.IsStandardCommutingMap ↔ θ.IsCommutingMap :=
  ⟨LinearMap.IsStandardCommutingMap.isCommutingMap, isStandardCommutingMap_of_isCommutingMap⟩

/-- Over a nontrivial commutative ring `R`, when `0 < r`, `0 < m`, `0 < n`, and `r < m ∨ r < n`,
the identity map on `CanonicalMunnAlgebra R m n r` is an improper commuting map. -/
theorem isImproperCommutingMap_id [Nontrivial R] {m n r : ℕ}
    (hr : 0 < r) (hm : 0 < m) (hn : 0 < n) (hlt : r < m ∨ r < n) :
    (LinearMap.id :
      CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r).IsImproperCommutingMap := by
  rw [LinearMap.isImproperCommutingMap_iff]
  refine ⟨LinearMap.isCommutingMap_id, ?_⟩
  rw [LinearMap.isProperCommutingMap_def]
  rintro ⟨z, hz, μ, hμ, hid⟩
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  have hi₀ : i₀ ∈ activeIndices m r := mem_activeIndices.mpr hr
  let X : CanonicalMunnAlgebra R m n r := canonicalMunnUnit R m n r i₀ j₀
  have hz_row : ∀ l : Fin n, z.toMatrix i₀ l = 0 := fun l ↦
    (mem_center_canonicalMunnAlgebra_iff_of_lt hlt).mp hz i₀ l (Or.inl hi₀)
  have hμX : (μ X).toMatrix i₀ j₀ = 0 :=
    (mem_center_canonicalMunnAlgebra_iff_of_lt hlt).mp (hμ X) i₀ j₀ (Or.inl hi₀)
  have hzX : (z * X).toMatrix i₀ j₀ = 0 := by
    rw [Matrix.MunnAlgebra.toMatrix_mul, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hz_row l, zero_mul]
  have h10 := congrFun (congrFun (congrArg Matrix.MunnAlgebra.toMatrix (hid X)) i₀) j₀
  rw [LinearMap.id_apply, Matrix.MunnAlgebra.toMatrix_add, Matrix.add_apply, hzX, hμX,
    add_zero] at h10
  have hX : X.toMatrix i₀ j₀ = 1 := by simp [X]
  rw [hX] at h10
  exact one_ne_zero h10

/-- Over a nontrivial commutative ring `R`, every commuting map on `CanonicalMunnAlgebra R m n r`
is proper if and only if `min r (min m n) = 0` or `m ≤ r ∧ n ≤ r ∧ m = n`. -/
theorem forall_isProperCommutingMap_iff [Nontrivial R] (m n r : ℕ) :
    (∀ θ : CanonicalMunnAlgebra R m n r →ₗ[R] CanonicalMunnAlgebra R m n r,
      θ.IsCommutingMap → θ.IsProperCommutingMap) ↔
      min r (min m n) = 0 ∨ (m ≤ r ∧ n ≤ r ∧ m = n) := by
  rw [NonUnitalAlgEquiv.forall_isProperCommutingMap_iff (equivMin (R := R) m n r)]
  set k := min r (min m n)
  have hkr : k ≤ r := min_le_left _ _
  have hkm : k ≤ m := (min_le_right _ _).trans (min_le_left _ _)
  have hkn : k ≤ n := (min_le_right _ _).trans (min_le_right _ _)
  constructor
  · intro hprop
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hk0, hnot_full⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hm_pos : 0 < m := hk_pos.trans_le hkm
    have hn_pos : 0 < n := hk_pos.trans_le hkn
    have hlt : k < m ∨ k < n := by omega
    have himp := isImproperCommutingMap_id (R := R) hk_pos hm_pos hn_pos hlt
    exact (LinearMap.isImproperCommutingMap_iff.mp himp).2 (hprop LinearMap.id
      LinearMap.isCommutingMap_id)
  · rintro (hk0 | ⟨hmr, hnr, rfl⟩)
    · rw [hk0]
      let e0 : CanonicalMunnAlgebra R m n 0 ≃ₙₐ[R]
          Matrix.MunnAlgebra (0 : Matrix (Fin n) (Fin m) R) :=
        Matrix.MunnAlgebra.congr (Matrix.partialOne_zero R n m)
      rw [NonUnitalAlgEquiv.forall_isProperCommutingMap_iff e0]
      intro θ _
      refine LinearMap.isProperCommutingMap_of_forall_mem_center fun X ↦ ?_
      rw [Matrix.MunnAlgebra.center_zero]
      trivial
    · have hkm_eq : k = m := by omega
      rw [hkm_eq]
      let e1 : CanonicalMunnAlgebra R m m m ≃ₙₐ[R] Matrix (Fin m) (Fin m) R :=
        (Matrix.MunnAlgebra.congr (Matrix.partialOne_self R m)).trans
          Matrix.MunnAlgebra.oneNonUnitalAlgEquiv
      rw [NonUnitalAlgEquiv.forall_isProperCommutingMap_iff e1]
      exact fun _ ↦ isProperCommutingMap_matrix_of_isCommutingMap

end MainCanonical
end CanonicalMunnAlgebra

/-! ### Commuting maps and properness on general rectangular Munn algebras over fields -/

namespace MunnAlgebra
section FieldClassification
variable {K : Type*} [Field K] {m n : ℕ}

/-- Over a field `K`, every commuting `K`-linear map on a rectangular Brown--Munn sandwich matrix
algebra `Matrix.MunnAlgebra P` is a standard commuting map. -/
theorem isStandardCommutingMap_of_isCommutingMap {P : Matrix (Fin n) (Fin m) K}
    {θ : Matrix.MunnAlgebra P →ₗ[K] Matrix.MunnAlgebra P} (hθ : θ.IsCommutingMap) :
    θ.IsStandardCommutingMap := by
  rw [← (equivCanonical P).isStandardCommutingMap_conjLinearMap_iff]
  exact CanonicalMunnAlgebra.isStandardCommutingMap_of_isCommutingMap
    (((equivCanonical P).isCommutingMap_conjLinearMap_iff).mpr hθ)

/-- Equivalence between `LinearMap.IsStandardCommutingMap` and `LinearMap.IsCommutingMap` on
`Matrix.MunnAlgebra P` over a field `K`. -/
theorem isStandardCommutingMap_iff_isCommutingMap {P : Matrix (Fin n) (Fin m) K}
    {θ : Matrix.MunnAlgebra P →ₗ[K] Matrix.MunnAlgebra P} :
    θ.IsStandardCommutingMap ↔ θ.IsCommutingMap :=
  ⟨LinearMap.IsStandardCommutingMap.isCommutingMap, isStandardCommutingMap_of_isCommutingMap⟩

/-- Over a field `K`, every commuting `K`-linear map `θ` on `Matrix.MunnAlgebra P` decomposes as
`θ X = c • X + μ X` for some scalar `c : K` and some central-valued `K`-linear map `μ`. -/
theorem exists_smul_add_central_of_isCommutingMap {P : Matrix (Fin n) (Fin m) K}
    {θ : Matrix.MunnAlgebra P →ₗ[K] Matrix.MunnAlgebra P} (hθ : θ.IsCommutingMap) :
    ∃ c : K, ∃ μ : Matrix.MunnAlgebra P →ₗ[K] Matrix.MunnAlgebra P,
      (∀ X, μ X ∈ NonUnitalSubalgebra.center K (Matrix.MunnAlgebra P)) ∧
        ∀ X, θ X = c • X + μ X :=
  exists_smul_add_central_of_conjLinearMap (equivCanonical P)
    (CanonicalMunnAlgebra.exists_smul_add_central_of_isCommutingMap
      (((equivCanonical P).isCommutingMap_conjLinearMap_iff).mpr hθ))

/-- Over a field `K`, every commuting `K`-linear map on `Matrix.MunnAlgebra P`
(`P : Matrix (Fin n) (Fin m) K`) is proper if and only if `P.rank = 0` or
`P.rank = m ∧ P.rank = n`. -/
theorem forall_isProperCommutingMap_iff (P : Matrix (Fin n) (Fin m) K) :
    (∀ θ : Matrix.MunnAlgebra P →ₗ[K] Matrix.MunnAlgebra P,
      θ.IsCommutingMap → θ.IsProperCommutingMap) ↔
      P.rank = 0 ∨ (P.rank = m ∧ P.rank = n) := by
  rw [NonUnitalAlgEquiv.forall_isProperCommutingMap_iff (equivCanonical P),
    CanonicalMunnAlgebra.forall_isProperCommutingMap_iff]
  rcases Matrix.rank_le_height_and_width P with ⟨hrn, hrm⟩
  have hmin : min P.rank (min m n) = P.rank := min_eq_left (le_min hrm hrn)
  rw [hmin]
  omega

/-- Over a field `K`, `Matrix.MunnAlgebra P` (`P : Matrix (Fin n) (Fin m) K`) admits an improper
commuting
map if and only if `0 < P.rank` and `P.rank < m ∨ P.rank < n`. -/
theorem exists_isImproperCommutingMap_iff (P : Matrix (Fin n) (Fin m) K) :
    (∃ θ : Matrix.MunnAlgebra P →ₗ[K] Matrix.MunnAlgebra P, θ.IsImproperCommutingMap) ↔
      0 < P.rank ∧ (P.rank < m ∨ P.rank < n) := by
  have hiff := forall_isProperCommutingMap_iff P
  rcases Matrix.rank_le_height_and_width P with ⟨hrn, hrm⟩
  constructor
  · rintro ⟨θ, hθ⟩
    rw [LinearMap.isImproperCommutingMap_iff] at hθ
    have hnot : ¬ (P.rank = 0 ∨ P.rank = m ∧ P.rank = n) :=
      fun hor ↦ hθ.2 (hiff.mpr hor θ hθ.1)
    omega
  · intro hlt
    have hnot : ¬ ∀ θ : Matrix.MunnAlgebra P →ₗ[K] Matrix.MunnAlgebra P,
        θ.IsCommutingMap → θ.IsProperCommutingMap := by
      rw [hiff]; omega
    push Not at hnot
    rcases hnot with ⟨θ, h1, h2⟩
    exact ⟨θ, LinearMap.isImproperCommutingMap_iff.mpr ⟨h1, h2⟩⟩

end FieldClassification
end MunnAlgebra

end Papers.arxiv_2605_12849
