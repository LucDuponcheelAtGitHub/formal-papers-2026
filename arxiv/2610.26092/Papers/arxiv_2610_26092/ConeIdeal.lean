module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
public import Papers.arxiv_2610_26092.Fibration

import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Affine Cone Ideal, Unmixedness, and Section Decomposition ($m \ge 4$)

This module introduces the reduced affine cone polynomial ring `MvPolynomial (coneVar m) K`
obtained by eliminating $u_{m-1} = -\sum_{j=0}^{m-2} u_j$ and $v_{m-1} = -\sum_{j=0}^{m-2} v_j$,
constructs the isomorphism `orbitQuotEquivConeQuot` with the homogeneous coordinate ring of $X_m$,
proves that `coneIdeal K m` is height-unmixed of height $2$ via a weakly regular sequence for
$m \ge 4$, and sets up the section decomposition $U_i = S_i(V) + T_i$.

## Main declarations

* `Papers.«arxiv-2610.26092».coneVar`, `Papers.«arxiv-2610.26092».coneU`,
  `Papers.«arxiv-2610.26092».coneV`, `Papers.«arxiv-2610.26092».coneQ`,
  `Papers.«arxiv-2610.26092».coneC`, `Papers.«arxiv-2610.26092».coneIdeal`: reduced cone ring
  coordinates and quadratic-cubic defining ideal.
* `Papers.«arxiv-2610.26092».orbitQuotEquivConeQuot`: $K$-algebra equivalence between the
  homogeneous coordinate ring of $X_m$ and `MvPolynomial (coneVar m) K ⧸ coneIdeal K m`.
* `Papers.«arxiv-2610.26092».isHeightUnmixed_coneIdeal`: `coneIdeal K m` is height-unmixed of
  height $2$ for $m \ge 4$ over a characteristic-zero field.
* `Papers.«arxiv-2610.26092».coneS`, `Papers.«arxiv-2610.26092».coneT`,
  `Papers.«arxiv-2610.26092».coneD`, `Papers.«arxiv-2610.26092».coneQT`,
  `Papers.«arxiv-2610.26092».coneRegElem`: section-shifted fiber coordinates and smooth-locus
  discriminant element.

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`), lines 265–323.
-/

public section

universe u

namespace Papers.arxiv_2610_26092

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 0. Shared summation and unit helpers -/

/-- Index inequality lifted to `Fin.val`. -/
theorem fin_val_ne {m : ℕ} {i : Fin m} {k : ℕ} {hk : k < m} (h : i ≠ ⟨k, hk⟩) : i.1 ≠ k :=
  fun he ↦ h (Fin.ext he)

/-- Finite sum supported at a single element `a`. -/
theorem sum_eq_single_univ {α M : Type*} [Fintype α] [AddCommMonoid M]
    (a : α) (f : α → M) (hf : ∀ x, x ≠ a → f x = 0) : ∑ x, f x = f a := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a}) fun x _ hx ↦
    hf x (Finset.notMem_singleton.mp hx), Finset.sum_singleton]

/-- Finite sum supported on a two-element subset `{a, b}`. -/
theorem sum_eq_pair {α M : Type*} [Fintype α] [AddCommMonoid M]
    (a b : α) (hab : a ≠ b) (f : α → M) (hf : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x, f x = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset α)) fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hf x hx.1 hx.2,
    Finset.sum_pair hab]

/-- Finite sum supported on a three-element subset `{a, b, c}`. -/
theorem sum_eq_triple {α M : Type*} [Fintype α] [AddCommMonoid M]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → M)
    (hf : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) : ∑ x, f x = f a + f b + f c := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset α)) fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2.1 hx.2.2,
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc]

/-- Left-invertibility implies `IsUnit` in a `CommMonoid`. -/
theorem isUnit_of_mul_eq_one {M : Type*} [CommMonoid M] {a b : M} (h : a * b = 1) :
    IsUnit a := ⟨⟨a, b, h, (mul_comm b a).trans h⟩, rfl⟩

/-- Extension of `f : Fin (m - 1) → R` to `Fin m → R` with sum zero. -/
noncomputable def elimLast {R : Type*} [CommRing R] {m : ℕ} (f : Fin (m - 1) → R)
    (i : Fin m) : R :=
  if h : i.1 < m - 1 then f ⟨i.1, h⟩ else -∑ j : Fin (m - 1), f j

/-- Unapplied definition of `elimLast`. -/
theorem elimLast_def {R : Type*} [CommRing R] {m : ℕ} (f : Fin (m - 1) → R) :
    elimLast f = fun i ↦ if h : i.1 < m - 1 then f ⟨i.1, h⟩ else -∑ j : Fin (m - 1), f j := by
  rfl

/-- Sum of `elimLast f` over `Fin m` is zero when `1 ≤ m`. -/
theorem sum_elimLast {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (f : Fin (m - 1) → R) : ∑ i : Fin m, elimLast f i = 0 := by
  rw [← (finCongr (by omega) : Fin (m - 1 + 1) ≃ Fin m).sum_comp, Fin.sum_univ_castSucc,
    show ∑ k : Fin (m - 1), elimLast f (finCongr (by omega) k.castSucc) = ∑ j, f j from
      Finset.sum_congr rfl fun k _ ↦ by simp [elimLast, k.isLt],
    show elimLast f (finCongr (by omega) (Fin.last (m - 1))) = -∑ j, f j from by
      change elimLast f ⟨m - 1, by omega⟩ = _; simp [elimLast], add_neg_cancel]

/-! ### 1. Generic zero-sum cone ring and linear elimination -/

section ConeRing

/-- Variable type for the affine cone ring $R_0 = K[U_0, \dots, U_{m-2}, V_0, \dots, V_{m-2}]$. -/
abbrev coneVar (m : ℕ) : Type := Fin (m - 1) ⊕ Fin (m - 1)

/-- Generic zero-sum $U$-coordinate in `MvPolynomial (coneVar m) K`, eliminating $U_{m-1}$. -/
noncomputable def coneU (K : Type u) [CommRing K] (m : ℕ) (i : Fin m) :
    MvPolynomial (coneVar m) K :=
  if h : i.1 < m - 1 then X (Sum.inl ⟨i.1, h⟩) else -∑ j : Fin (m - 1), X (Sum.inl j)

/-- Unapplied definition of `coneU`. -/
theorem coneU_def (K : Type u) [CommRing K] (m : ℕ) (i : Fin m) :
    coneU K m i = if h : i.1 < m - 1 then X (Sum.inl ⟨i.1, h⟩)
      else -∑ j : Fin (m - 1), X (Sum.inl j) := by rfl

/-- Generic zero-sum $V$-coordinate in `MvPolynomial (coneVar m) K`, eliminating $V_{m-1}$. -/
noncomputable def coneV (K : Type u) [CommRing K] (m : ℕ) (i : Fin m) :
    MvPolynomial (coneVar m) K :=
  if h : i.1 < m - 1 then X (Sum.inr ⟨i.1, h⟩) else -∑ j : Fin (m - 1), X (Sum.inr j)

/-- Unapplied definition of `coneV`. -/
theorem coneV_def (K : Type u) [CommRing K] (m : ℕ) (i : Fin m) :
    coneV K m i = if h : i.1 < m - 1 then X (Sum.inr ⟨i.1, h⟩)
      else -∑ j : Fin (m - 1), X (Sum.inr j) := by rfl

@[simp]
theorem coneU_lt (K : Type u) [CommRing K] {m : ℕ} {i : Fin m} (hi : i.1 < m - 1) :
    coneU K m i = X (Sum.inl ⟨i.1, hi⟩) := by
  simp [coneU, hi]

@[simp]
theorem coneV_lt (K : Type u) [CommRing K] {m : ℕ} {i : Fin m} (hi : i.1 < m - 1) :
    coneV K m i = X (Sum.inr ⟨i.1, hi⟩) := by
  simp [coneV, hi]

@[simp]
theorem coneV_last (K : Type u) [CommRing K] {m : ℕ} (hm1 : 1 ≤ m) :
    coneV K m ⟨m - 1, by omega⟩ = -∑ j : Fin (m - 1), X (Sum.inr j) := by
  simp [coneV]

/-- Sum of `coneU K m i` over `Fin m` vanishes. -/
theorem sum_coneU (K : Type u) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin m, coneU K m i = 0 :=
  sum_elimLast hm fun j ↦ (X (Sum.inl j) : MvPolynomial (coneVar m) K)

/-- Sum of `coneV K m i` over `Fin m` vanishes. -/
theorem sum_coneV (K : Type u) [CommRing K] {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin m, coneV K m i = 0 :=
  sum_elimLast hm fun j ↦ (X (Sum.inr j) : MvPolynomial (coneVar m) K)

/-- Quadratic equation $\bar{Q} = \sum_i U_i V_i$ in `MvPolynomial (coneVar m) K`. -/
noncomputable def coneQ (K : Type u) [CommRing K] (m : ℕ) : MvPolynomial (coneVar m) K :=
  ∑ i : Fin m, coneU K m i * coneV K m i

/-- Unapplied definition of `coneQ`. -/
theorem coneQ_def (K : Type u) [CommRing K] (m : ℕ) :
    coneQ K m = ∑ i : Fin m, coneU K m i * coneV K m i := by rfl

/-- Cubic equation $\bar{C} = \sum_i (3 U_i^2 V_i + V_i^3)$ in `MvPolynomial (coneVar m) K`. -/
noncomputable def coneC (K : Type u) [CommRing K] (m : ℕ) : MvPolynomial (coneVar m) K :=
  ∑ i : Fin m, (C 3 * coneU K m i ^ 2 * coneV K m i + coneV K m i ^ 3)

/-- Unapplied definition of `coneC`. -/
theorem coneC_def (K : Type u) [CommRing K] (m : ℕ) :
    coneC K m = ∑ i : Fin m, (C 3 * coneU K m i ^ 2 * coneV K m i + coneV K m i ^ 3) := by rfl

/-- Reduced defining ideal $(\bar{Q}, \bar{C})$ in `MvPolynomial (coneVar m) K`. -/
noncomputable def coneIdeal (K : Type u) [CommRing K] (m : ℕ) :
    Ideal (MvPolynomial (coneVar m) K) := Ideal.ofList [coneQ K m, coneC K m]

/-- Unapplied definition of `coneIdeal`. -/
theorem coneIdeal_def (K : Type u) [CommRing K] (m : ℕ) :
    coneIdeal K m = Ideal.ofList [coneQ K m, coneC K m] := by rfl

/-- Containment of `coneIdeal K m` in the kernel of a ring homomorphism. -/
theorem coneIdeal_le_ker_iff {K R : Type*} [CommRing K] [CommRing R] {m : ℕ}
    (f : MvPolynomial (coneVar m) K →+* R) :
    coneIdeal K m ≤ RingHom.ker f ↔ f (coneQ K m) = 0 ∧ f (coneC K m) = 0 := by
  simp only [coneIdeal, Ideal.ofList, Ideal.span_le, Set.subset_def, SetLike.mem_coe,
    Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun h ↦ ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩, fun h _ hp ↦ hp.elim (· ▸ h.1) (· ▸ h.2)⟩

/-- `coneQ K m` belongs to `coneIdeal K m`. -/
theorem coneQ_mem_coneIdeal (K : Type u) [CommRing K] (m : ℕ) :
    coneQ K m ∈ coneIdeal K m := by rw [coneIdeal]; exact Ideal.subset_span (by simp)

/-- `coneC K m` belongs to `coneIdeal K m`. -/
theorem coneC_mem_coneIdeal (K : Type u) [CommRing K] (m : ℕ) :
    coneC K m ∈ coneIdeal K m := by rw [coneIdeal]; exact Ideal.subset_span (by simp)

private noncomputable def orbitToConeAlgHom (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    MvPolynomial (Fin (2 * m - 1 + 1)) K →ₐ[K] MvPolynomial (coneVar m) K :=
  aeval (joinUV (coneU K m) (coneV K m) ∘ (projCoordEquiv (Nat.one_le_of_lt hm2)).symm)

private theorem orbitIdeal_le_ker_orbitToCone (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal ≤
      (coneIdeal K m).comap (orbitToConeAlgHom K hm2).toRingHom := by
  let hm1 := Nat.one_le_of_lt hm2; rw [toIdeal_affineOrbitIdeal, Ideal.span_le]; rintro _ ⟨j, rfl⟩
  change orbitToConeAlgHom K hm2 (pteForm K hm1 j) ∈ coneIdeal K m
  have hu : ∀ i, orbitToConeAlgHom K hm2 (X (projCoordEquiv hm1 (uCoord i))) = coneU K m i :=
    fun i ↦ by simp [orbitToConeAlgHom]
  have hv : ∀ i, orbitToConeAlgHom K hm2 (X (projCoordEquiv hm1 (vCoord i))) = coneV K m i :=
    fun i ↦ by simp [orbitToConeAlgHom]
  rw [pteForm_apply]; fin_cases j <;> dsimp
  · rw [pteFormPoly_zero, map_sum, map_sum]; simp only [rename_X, hu, sum_coneU K hm1, zero_mem]
  · rw [pteFormPoly_one, map_sum, map_sum]; simp only [rename_X, hv, sum_coneV K hm1, zero_mem]
  · rw [pteFormPoly_two, map_sum, map_sum, show ∑ x, orbitToConeAlgHom K hm2
        ((rename (projCoordEquiv hm1)) (X (uCoord x) * X (vCoord x))) = coneQ K m from
      Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, rename_X, rename_X, map_mul, hu, hv]]
    exact coneQ_mem_coneIdeal K m
  · rw [pteFormPoly_three, map_sum, map_sum, show ∑ x, orbitToConeAlgHom K hm2
        ((rename (projCoordEquiv hm1)) (C 3 * X (uCoord x) ^ 2 * X (vCoord x) + X (vCoord x) ^ 3))
        = coneC K m from Finset.sum_congr rfl fun i _ ↦ by
      simp only [map_add, map_mul, map_pow, rename_X, algHom_C, hu, hv, algebraMap_eq]]
    exact coneC_mem_coneIdeal K m

private noncomputable def coneToOrbitAlgHom (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    MvPolynomial (coneVar m) K →ₐ[K] MvPolynomial (Fin (2 * m - 1 + 1)) K :=
  let hm1 := Nat.one_le_of_lt hm2
  aeval fun | Sum.inl j => X (projCoordEquiv hm1 (uCoord ⟨j.1, by omega⟩))
            | Sum.inr j => X (projCoordEquiv hm1 (vCoord ⟨j.1, by omega⟩))

private theorem coneToOrbit_last (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m)
    (c : Fin m → Fin (2 * m)) (j : Fin 4)
    (hform : pteForm K (Nat.one_le_of_lt hm2) j =
      ∑ i : Fin m, X (projCoordEquiv (Nat.one_le_of_lt hm2) (c i))) :
    Ideal.Quotient.mk (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal
        (-∑ k : Fin (m - 1), X (projCoordEquiv (Nat.one_le_of_lt hm2) (c ⟨k.1, by omega⟩))) =
      Ideal.Quotient.mk _ (X (projCoordEquiv (Nat.one_le_of_lt hm2) (c ⟨m - 1, by omega⟩))) := by
  let hm1 := Nat.one_le_of_lt hm2; rw [Ideal.Quotient.eq]
  have hsum : (∑ k : Fin (m - 1), (X (projCoordEquiv hm1 (c ⟨k.1, by omega⟩)) :
      MvPolynomial (Fin (2 * m - 1 + 1)) K)) +
      X (projCoordEquiv hm1 (c ⟨m - 1, by omega⟩)) = pteForm K hm1 j := by
    rw [hform, ← (finCongr (by omega) : Fin (m - 1 + 1) ≃ Fin m).sum_comp, Fin.sum_univ_castSucc]
    rfl
  rw [show (-∑ k : Fin (m - 1), (X (projCoordEquiv hm1 (c ⟨k.1, by omega⟩)) :
      MvPolynomial (Fin (2 * m - 1 + 1)) K)) - X (projCoordEquiv hm1 (c ⟨m - 1, by omega⟩)) =
      -pteForm K hm1 j by rw [← hsum]; ring]
  exact neg_mem (by rw [toIdeal_affineOrbitIdeal]; exact Ideal.subset_span ⟨j, rfl⟩)

private theorem coneToOrbit_coneU (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) (i : Fin m) :
    Ideal.Quotient.mk (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal
        (coneToOrbitAlgHom K hm2 (coneU K m i)) =
      Ideal.Quotient.mk _ (X (projCoordEquiv (Nat.one_le_of_lt hm2) (uCoord i))) := by
  by_cases hi : i.1 < m - 1; · simp [coneU, hi, coneToOrbitAlgHom]
  rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (show i.1 = m - 1 by have := i.2; omega),
    show coneToOrbitAlgHom K hm2 (coneU K m ⟨m - 1, by omega⟩) = -∑ k : Fin (m - 1),
      X (projCoordEquiv (Nat.one_le_of_lt hm2) (uCoord ⟨k.1, by omega⟩)) by
      simp [coneU, coneToOrbitAlgHom]]
  exact coneToOrbit_last K hm2 uCoord 0 (by rw [pteForm_apply, pteFormPoly_zero, map_sum]; simp)

private theorem coneToOrbit_coneV (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) (i : Fin m) :
    Ideal.Quotient.mk (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal
        (coneToOrbitAlgHom K hm2 (coneV K m i)) =
      Ideal.Quotient.mk _ (X (projCoordEquiv (Nat.one_le_of_lt hm2) (vCoord i))) := by
  by_cases hi : i.1 < m - 1; · simp [coneV, hi, coneToOrbitAlgHom]
  rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (show i.1 = m - 1 by have := i.2; omega),
    show coneToOrbitAlgHom K hm2 (coneV K m ⟨m - 1, by omega⟩) = -∑ k : Fin (m - 1),
      X (projCoordEquiv (Nat.one_le_of_lt hm2) (vCoord ⟨k.1, by omega⟩)) by
      simp [coneV, coneToOrbitAlgHom]]
  exact coneToOrbit_last K hm2 vCoord 1 (by rw [pteForm_apply, pteFormPoly_one, map_sum]; simp)

private theorem coneIdeal_le_ker_coneToOrbit (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    coneIdeal K m ≤ (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal.comap
      (coneToOrbitAlgHom K hm2).toRingHom := by
  let hm1 := Nat.one_le_of_lt hm2; let mkO := Ideal.Quotient.mk (affineOrbitIdeal K hm1).toIdeal
  have hmem : ∀ j : Fin 4, mkO (pteForm K hm1 j) = 0 := fun j ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
    (by rw [toIdeal_affineOrbitIdeal]; exact Ideal.subset_span ⟨j, rfl⟩)
  rw [coneIdeal, Ideal.ofList, Ideal.span_le]
  intro p hp
  rcases show p = coneQ K m ∨ p = coneC K m by
      simpa only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] using hp with
    rfl | rfl <;>
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← Ideal.Quotient.eq_zero_iff_mem]
  · simpa [coneQ, mkO, map_sum, coneToOrbit_coneU, coneToOrbit_coneV, pteForm_apply,
      pteFormPoly_two, rename_X] using hmem 2
  · simpa [coneC, mkO, map_sum, coneToOrbit_coneU, coneToOrbit_coneV, pteForm_apply,
      pteFormPoly_three, rename_X] using hmem 3

private noncomputable def orbitToConeQuotHom (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    (MvPolynomial (Fin (2 * m - 1 + 1)) K ⧸
        (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal) →ₐ[K]
      (MvPolynomial (coneVar m) K ⧸ coneIdeal K m) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K (coneIdeal K m)).comp (orbitToConeAlgHom K hm2))
    fun _ hp ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mem_comap.mp (orbitIdeal_le_ker_orbitToCone K hm2 hp))

private theorem orbitToConeQuotHom_mk (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m)
    (p : MvPolynomial (Fin (2 * m - 1 + 1)) K) :
    orbitToConeQuotHom K hm2 (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (coneIdeal K m) (orbitToConeAlgHom K hm2 p) :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

private noncomputable def coneToOrbitQuotHom (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    (MvPolynomial (coneVar m) K ⧸ coneIdeal K m) →ₐ[K]
      (MvPolynomial (Fin (2 * m - 1 + 1)) K ⧸
        (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K (affineOrbitIdeal K _).toIdeal).comp
    (coneToOrbitAlgHom K hm2)) fun _ hp ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mem_comap.mp (coneIdeal_le_ker_coneToOrbit K hm2 hp))

private theorem coneToOrbitQuotHom_mk (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m)
    (p : MvPolynomial (coneVar m) K) :
    coneToOrbitQuotHom K hm2 (Ideal.Quotient.mk (coneIdeal K m) p) =
      Ideal.Quotient.mk _ (coneToOrbitAlgHom K hm2 p) :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

/-- `K`-algebra equivalence between the homogeneous coordinate ring of $X_m$ and the reduced cone
quotient `MvPolynomial (coneVar m) K ⧸ coneIdeal K m` for $m \ge 2$. -/
noncomputable def orbitQuotEquivConeQuot (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    (MvPolynomial (Fin (2 * m - 1 + 1)) K ⧸ (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal)
      ≃ₐ[K] (MvPolynomial (coneVar m) K ⧸ coneIdeal K m) :=
  AlgEquiv.ofAlgHom (orbitToConeQuotHom K hm2) (coneToOrbitQuotHom K hm2)
    (by
      apply Ideal.Quotient.algHom_ext K; apply MvPolynomial.algHom_ext; rintro (j | j)
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [coneToOrbitQuotHom_mk, coneToOrbitAlgHom, aeval_X, orbitToConeQuotHom_mk,
          orbitToConeAlgHom, aeval_X, Function.comp_apply, Equiv.symm_apply_apply, joinUV_uCoord]
        simp [coneU, j.isLt]
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [coneToOrbitQuotHom_mk, coneToOrbitAlgHom, aeval_X, orbitToConeQuotHom_mk,
          orbitToConeAlgHom, aeval_X, Function.comp_apply, Equiv.symm_apply_apply, joinUV_vCoord]
        simp [coneV, j.isLt])
    (by
      apply Ideal.Quotient.algHom_ext K; apply MvPolynomial.algHom_ext; intro k
      let hm1 := Nat.one_le_of_lt hm2; obtain ⟨r, rfl⟩ := (projCoordEquiv hm1).surjective k
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [orbitToConeQuotHom_mk, orbitToConeAlgHom, aeval_X, Function.comp_apply,
        Equiv.symm_apply_apply, coneToOrbitQuotHom_mk]
      by_cases hu : r.1 < m
      · rw [show r = uCoord ⟨r.1, hu⟩ from Fin.ext (val_uCoord ⟨r.1, hu⟩).symm, joinUV_uCoord]
        exact coneToOrbit_coneU K hm2 ⟨r.1, hu⟩
      · have hr : r.1 < 2 * m := r.isLt
        rw [show r = vCoord ⟨r.1 - m, by omega⟩ from
          Fin.ext (by rw [val_vCoord]; dsimp; omega), joinUV_vCoord]
        exact coneToOrbit_coneV K hm2 ⟨r.1 - m, by omega⟩)

end ConeRing

/-! ### 2. Weak regularity and height-unmixedness of `coneIdeal` ($m \ge 4$) -/

section UnmixedCone

private theorem coneIdeal_ne_top (K : Type u) [Field K] {m : ℕ} : coneIdeal K m ≠ ⊤ :=
  fun htop ↦ by
  let f := (aeval (R := K) (0 : coneVar m → K)).toRingHom
  have hu : ∀ i, f (coneU K m i) = 0 := fun i ↦ by by_cases h : i.1 < m - 1 <;> simp [f, coneU, h]
  have hv : ∀ i, f (coneV K m i) = 0 := fun i ↦ by by_cases h : i.1 < m - 1 <;> simp [f, coneV, h]
  have hle : coneIdeal K m ≤ RingHom.ker f := (coneIdeal_le_ker_iff f).mpr
    ⟨by rw [coneQ, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, hu i, hv i, mul_zero],
     by rw [coneC, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
          rw [map_add, map_mul, map_mul, map_pow, map_pow, hu i, hv i]; ring⟩
  have h1 : f 1 = 0 := hle (htop ▸ Submodule.mem_top)
  rw [map_one] at h1; exact one_ne_zero h1

private def coneSplitU0Equiv {m : ℕ} (hm4 : 4 ≤ m) :
    coneVar m ≃ Option (Fin (m - 2) ⊕ Fin (m - 1)) where
  toFun | Sum.inl i => if hi : i.1 = 0 then none else some (Sum.inl ⟨i.1 - 1, by omega⟩)
        | Sum.inr j => some (Sum.inr j)
  invFun | none => Sum.inl ⟨0, by omega⟩ | some (Sum.inl i) => Sum.inl ⟨i.1 + 1, by omega⟩
         | some (Sum.inr j) => Sum.inr j
  left_inv | Sum.inl i => by by_cases hi : i.1 = 0 <;> simp [hi, Fin.ext_iff]; omega
           | Sum.inr _ => rfl
  right_inv | none => by simp | some (Sum.inl _) => by simp | some (Sum.inr _) => rfl

private def splitV0Equiv {m : ℕ} (hm4 : 4 ≤ m) :
    (Fin (m - 2) ⊕ Fin (m - 1)) ≃ Option (Fin (m - 2) ⊕ Fin (m - 2)) where
  toFun | Sum.inl i => some (Sum.inl i)
        | Sum.inr j => if hj : j.1 = 0 then none else some (Sum.inr ⟨j.1 - 1, by omega⟩)
  invFun | none => Sum.inr ⟨0, by omega⟩ | some (Sum.inl i) => Sum.inl i
         | some (Sum.inr j) => Sum.inr ⟨j.1 + 1, by omega⟩
  left_inv | Sum.inl _ => rfl
           | Sum.inr j => by by_cases hj : j.1 = 0 <;> simp [hj, Fin.ext_iff]; omega
  right_inv | none => by simp | some (Sum.inl _) => rfl | some (Sum.inr _) => by simp

private theorem irreducible_coneQ (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    Irreducible (coneQ K m) := by
  let σ' := Fin (m - 2) ⊕ Fin (m - 1); let σ'' := Fin (m - 2) ⊕ Fin (m - 2)
  let eU0 := (renameEquiv K (coneSplitU0Equiv hm4)).trans (optionEquivLeft K σ')
  let eV0 := (renameEquiv K (splitV0Equiv hm4)).trans (optionEquivLeft K σ'')
  let restU : Fin m → MvPolynomial σ' K := fun i ↦
    if i.1 = 0 then 0 else if h : i.1 < m - 1 then X (Sum.inl ⟨i.1 - 1, by omega⟩)
    else -∑ j : Fin (m - 2), X (Sum.inl j)
  let restV : Fin m → MvPolynomial σ' K := fun i ↦
    if h : i.1 < m - 1 then X (Sum.inr ⟨i.1, h⟩) else -∑ j : Fin (m - 1), X (Sum.inr j)
  have heU : ∀ i : Fin m, eU0 (coneU K m i) = Polynomial.C (restU i) +
      (if i.1 = 0 then Polynomial.X else if i.1 = m - 1 then -Polynomial.X else 0) := fun i ↦ by
    by_cases h0 : i.1 = 0; · simp [eU0, coneU, restU, h0, show 0 < m - 1 by omega, coneSplitU0Equiv]
    by_cases hi : i.1 < m - 1
    · simp [eU0, coneU, restU, h0, hi, show i.1 ≠ m - 1 by omega, coneSplitU0Equiv]
    have hlast : i.1 = m - 1 := by have := i.2; omega
    let e : Fin (m - 2 + 1) ≃ Fin (m - 1) := finCongr (by omega)
    simp only [eU0, AlgEquiv.trans_apply, renameEquiv_apply, coneU, ↓reduceDIte, map_neg, map_sum,
      rename_X, restU, hlast, lt_self_iff_false, show m - 1 ≠ 0 by omega, ↓reduceIte]
    rw [← e.sum_comp, Fin.sum_univ_succ,
      show coneSplitU0Equiv hm4 (Sum.inl (e 0)) = none by simp [coneSplitU0Equiv, e],
      optionEquivLeft_X_none, Finset.sum_congr rfl fun k _ ↦ by
        rw [show coneSplitU0Equiv hm4 (Sum.inl (e k.succ)) = some (Sum.inl k) by
          simp [coneSplitU0Equiv, e], optionEquivLeft_X_some], ← map_sum]; ring
  have heV : ∀ i : Fin m, eU0 (coneV K m i) = Polynomial.C (restV i) := fun i ↦ by
    by_cases hi : i.1 < m - 1 <;> simp [eU0, coneV, restV, hi, coneSplitU0Equiv, map_sum]
  let coeffA := restV ⟨0, by omega⟩ - restV ⟨m - 1, by omega⟩
  let coeffB := ∑ i : Fin m, restU i * restV i
  have heQ : eU0 (coneQ K m) = Polynomial.C coeffA * Polynomial.X + Polynomial.C coeffB := by
    rw [coneQ, map_sum, show ∑ i : Fin m, eU0 (coneU K m i * coneV K m i) =
        (∑ i : Fin m, (if i.1 = 0 then Polynomial.C (restV i) * Polynomial.X
          else if i.1 = m - 1 then -(Polynomial.C (restV i) * Polynomial.X) else 0)) +
        Polynomial.C coeffB by
      simp only [coeffB, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, heU i, heV i]; split_ifs <;> simp [add_mul, Polynomial.C_mul] <;> ring]
    rw [sum_eq_pair ⟨0, by omega⟩ ⟨m - 1, by omega⟩ (by simp [Fin.ext_iff]; omega)
      _ fun k hk0 hkL ↦ by rw [ite_eq_right (fin_val_ne hk0), ite_eq_right (fin_val_ne hkL)]]
    simp [coeffA, Polynomial.C_sub, show m - 1 ≠ 0 by omega]; ring
  have hirrA : Irreducible coeffA := by
    have heA : eV0 coeffA = Polynomial.C (C (2 : K)) * Polynomial.X +
        Polynomial.C (∑ j : Fin (m - 2), X (Sum.inr j : σ'')) := by
      let e : Fin (m - 2 + 1) ≃ Fin (m - 1) := finCongr (by omega)
      rw [show coeffA = X (Sum.inr (e 0)) - (-∑ j : Fin (m - 1), X (Sum.inr j)) by
          simp [coeffA, restV, show 0 < m - 1 by omega]; congr 3,
        sub_neg_eq_add, map_add, map_sum, ← e.sum_comp, Fin.sum_univ_succ]
      simp only [eV0, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, map_sum]
      rw [show splitV0Equiv hm4 (Sum.inr (e 0)) = none by simp [splitV0Equiv, e],
        optionEquivLeft_X_none, Finset.sum_congr rfl fun k _ ↦ by
          rw [show splitV0Equiv hm4 (Sum.inr (e k.succ)) = some (Sum.inr k) by
            simp [splitV0Equiv, e], optionEquivLeft_X_some], ← map_sum,
        show Polynomial.C (C (2 : K)) = (2 : Polynomial (MvPolynomial σ'' K)) by
          rw [map_ofNat, map_ofNat]]; ring
    exact (MulEquiv.irreducible_iff eV0).mp <| by
      rw [heA]; exact Polynomial.irreducible_C_mul_X_add_C (C_ne_zero.mpr (by norm_num))
        ((isUnit_iff_ne_zero.mpr (by norm_num)).map C).isRelPrime_left
  have hndvd : ¬ coeffA ∣ coeffB := by
    rintro ⟨q, hq⟩
    let w : σ' → K := fun | Sum.inl i => if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
                          | Sum.inr j => if j.1 = 0 then 1 else if j.1 = 1 then -2 else 0
    have hwA : aeval w coeffA = 0 := by
      have hsumV : ∑ j : Fin (m - 1), w (Sum.inr j) = -1 := by
        rw [sum_eq_pair ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _
          fun j hj0 hj1 ↦ by
            dsimp only [w]; rw [ite_eq_right (fin_val_ne hj0), ite_eq_right (fin_val_ne hj1)]]
        simp [w]; norm_num
      simp [coeffA, restV, show 0 < m - 1 by omega, hsumV, w]
    have hwB : aeval w coeffB = -2 := by
      have hsumU : ∑ j : Fin (m - 2), w (Sum.inl j) = 0 := by
        rw [sum_eq_pair ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _
          fun j hj0 hj1 ↦ by
            dsimp only [w]; rw [ite_eq_right (fin_val_ne hj0), ite_eq_right (fin_val_ne hj1)]]
        simp [w]
      simp only [coeffB, map_sum, map_mul]
      rw [sum_eq_pair ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) _ fun i hi1 hi2 ↦ by
        by_cases h0 : i.1 = 0; · simp [restU, h0]
        by_cases hi' : i.1 < m - 1
        · dsimp only [restU]; rw [ite_eq_right h0, dite_eq_left hi', aeval_X]; dsimp only [w]
          rw [ite_eq_right (by have := fin_val_ne hi1; omega),
            ite_eq_right (by have := fin_val_ne hi2; omega), zero_mul]
        · simp [restU, h0, hi', hsumU]]
      simp [restU, restV, show 1 < m - 1 by omega, show 2 < m - 1 by omega, w]
    have h0 := congrArg (aeval w) hq; rw [map_mul, hwA, hwB, zero_mul] at h0; norm_num at h0
  exact (MulEquiv.irreducible_iff eU0).mp <| by
    rw [heQ]; exact Polynomial.irreducible_C_mul_X_add_C hirrA.ne_zero
      (hirrA.isRelPrime_iff_not_dvd.mpr hndvd)

private theorem not_coneQ_dvd_coneC (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    ¬ coneQ K m ∣ coneC K m := by
  rintro ⟨q, hq⟩
  let p : coneVar m → K := fun | Sum.inl _ => 0 | Sum.inr j => if j.1 = 0 ∨ j.1 = 1 then 1 else 0
  have hpU : ∀ i : Fin m, aeval p (coneU K m i) = 0 := fun i ↦ by
    by_cases hi : i.1 < m - 1 <;> simp [coneU, hi, p]
  have hpQ : aeval p (coneQ K m) = 0 := by
    rw [coneQ, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, hpU i, zero_mul]
  have hpC : aeval p (coneC K m) = -6 := by
    have hsumV : ∑ j : Fin (m - 1), p (Sum.inr j) = 2 := by
      rw [sum_eq_pair ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _ fun j hj0 hj1 ↦ by
        dsimp only [p]; rw [ite_eq_right (fun h ↦ h.elim (fin_val_ne hj0) (fin_val_ne hj1))]]
      simp [p]; ring
    have hpV : ∀ i : Fin m, aeval p (coneV K m i) =
        if i.1 = 0 ∨ i.1 = 1 then 1 else if i.1 = m - 1 then -2 else 0 := fun i ↦ by
      by_cases hi : i.1 < m - 1; · simp [coneV, hi, p, show i.1 ≠ m - 1 by omega]
      rw [coneV, dite_eq_right hi, map_neg, map_sum]; simp only [aeval_X, hsumV]
      have hlast : i.1 = m - 1 := by have := i.2; omega
      rw [ite_eq_right (by omega), ite_eq_left hlast]
    simp only [coneC, map_sum, map_add, map_mul, map_pow, hpU, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_add]
    rw [sum_eq_triple ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m - 1, by omega⟩ (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) _ fun x hx0 hx1 hxL ↦ by
        rw [hpV x, ite_eq_right (fun h ↦ h.elim (fin_val_ne hx0) (fin_val_ne hx1)),
          ite_eq_right (fin_val_ne hxL), zero_pow (by norm_num)]]
    rw [hpV, hpV, hpV]; dsimp only; split_ifs <;> first | omega | norm_num
  have h0 := congrArg (aeval p) hq; rw [map_mul, hpQ, hpC, zero_mul] at h0; norm_num at h0

/-- For $m \ge 4$ over a characteristic-zero field, `coneIdeal K m` is height-unmixed of
height $2$. -/
theorem isHeightUnmixed_coneIdeal (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : (coneIdeal K m).IsHeightUnmixed 2 := by
  have hprime : (Ideal.span {coneQ K m}).IsPrime := (Ideal.span_singleton_prime
    (irreducible_coneQ K hm4).ne_zero).mpr (irreducible_coneQ K hm4).prime
  have _ : IsDomain (MvPolynomial (coneVar m) K ⧸ Ideal.span {coneQ K m}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hprime
  have hC_ne : Ideal.Quotient.mk (Ideal.span {coneQ K m}) (coneC K m) ≠ 0 := fun h0 ↦
    not_coneQ_dvd_coneC K hm4 (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  let eQ : QuotSMulTop (coneQ K m) (MvPolynomial (coneVar m) K) ≃ₗ[MvPolynomial (coneVar m) K]
      MvPolynomial (coneVar m) K ⧸ Ideal.span {coneQ K m} := Submodule.quotEquivOfEq _ _
    (by rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
  have hweakC : RingTheory.Sequence.IsWeaklyRegular (QuotSMulTop (coneQ K m)
      (MvPolynomial (coneVar m) K)) [Ideal.Quotient.mk (Ideal.span {coneQ K m}) (coneC K m)] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
    exact ⟨(eQ.isSMulRegular_congr _).mpr fun _ _ h ↦ mul_left_cancel₀ hC_ne h,
      RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
  exact TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_isWeaklyRegular
    (RingTheory.Sequence.IsWeaklyRegular.cons'
      (fun _ _ h ↦ mul_left_cancel₀ (irreducible_coneQ K hm4).ne_zero h) hweakC)
    (coneIdeal_ne_top K)

end UnmixedCone

/-! ### 3. Section decomposition and base-polynomial identities -/

section ConeSectionDefs

/-- Polynomial lift of the permutation-cycle section coordinate $s_i(V)$ to
`MvPolynomial (coneVar m) K`. -/
noncomputable def coneS (K : Type u) [Field K] (m : ℕ) (i : Fin m) :
    MvPolynomial (coneVar m) K := aeval (coneV K m) (sectionLinearPoly K m i)

/-- Unapplied definition of `coneS`. -/
theorem coneS_def (K : Type u) [Field K] (m : ℕ) (i : Fin m) :
    coneS K m i = aeval (coneV K m) (sectionLinearPoly K m i) := by rfl

/-- Shifted fiber coordinate $T_i = U_i - S_i(V)$ in `MvPolynomial (coneVar m) K`. -/
noncomputable def coneT (K : Type u) [Field K] (m : ℕ) (i : Fin m) :
    MvPolynomial (coneVar m) K := coneU K m i - coneS K m i

/-- Unapplied definition of `coneT`. -/
theorem coneT_def (K : Type u) [Field K] (m : ℕ) (i : Fin m) :
    coneT K m i = coneU K m i - coneS K m i := by rfl

/-- Non-equal base coordinate difference $D = V_0 - V_{m-1}$ in `MvPolynomial (coneVar m) K`. -/
noncomputable def coneD (K : Type u) [CommRing K] {m : ℕ} (hm1 : 1 ≤ m) :
    MvPolynomial (coneVar m) K := coneV K m ⟨0, hm1⟩ - coneV K m ⟨m - 1, by omega⟩

/-- Unapplied definition of `coneD`. -/
theorem coneD_def (K : Type u) [CommRing K] {m : ℕ} (hm1 : 1 ≤ m) :
    coneD K hm1 = coneV K m ⟨0, hm1⟩ - coneV K m ⟨m - 1, by omega⟩ := by rfl

/-- Fiber quadratic form $Q_T = \sum_i T_i^2 V_i$ in `MvPolynomial (coneVar m) K`. -/
noncomputable def coneQT (K : Type u) [Field K] (m : ℕ) : MvPolynomial (coneVar m) K :=
  ∑ i : Fin m, coneT K m i ^ 2 * coneV K m i

/-- Unapplied definition of `coneQT`. -/
theorem coneQT_def (K : Type u) [Field K] (m : ℕ) :
    coneQT K m = ∑ i : Fin m, coneT K m i ^ 2 * coneV K m i := by rfl

/-- Regular element $D \cdot T_1 \cdot Q_T$ isolating the smooth locus over $V_0 \neq V_{m-1}$. -/
noncomputable def coneRegElem (K : Type u) [Field K] {m : ℕ} (hm2 : 2 ≤ m) :
    MvPolynomial (coneVar m) K :=
  coneD K (Nat.one_le_of_lt hm2) * coneT K m ⟨1, hm2⟩ * coneQT K m

/-- Unapplied definition of `coneRegElem`. -/
theorem coneRegElem_def (K : Type u) [Field K] {m : ℕ} (hm2 : 2 ≤ m) :
    coneRegElem K hm2 = coneD K (Nat.one_le_of_lt hm2) * coneT K m ⟨1, hm2⟩ * coneQT K m := by
  rfl

/-- Evaluation of `aeval v (sectionLinearPoly K m i)` at `w`. -/
theorem eval_aeval_sectionLinearPoly {K : Type u} [Field K] {m : ℕ} {σ : Type*}
    (v : Fin m → MvPolynomial σ K) (w : σ → K) (i : Fin m) :
    MvPolynomial.eval w (aeval v (sectionLinearPoly K m i)) =
      sectionU (fun j ↦ MvPolynomial.eval w (v j)) i :=
  (AlgHom.congr_fun (algHom_ext fun _ ↦ by simp :
    (aeval w).comp (aeval v) = aeval (fun j ↦ MvPolynomial.eval w (v j))) _).trans
    (eval_sectionLinearPoly _ i)

/-- Step difference of consecutive evaluations of `aeval v (sectionLinearPoly K m _)`. -/
theorem eval_aeval_sectionLinearPoly_succ_sub {K : Type u} [Field K] {m : ℕ} {σ : Type*}
    (v : Fin m → MvPolynomial σ K) (w : σ → K) {k : ℕ} (hk : k + 1 < m) :
    MvPolynomial.eval w (aeval v (sectionLinearPoly K m ⟨k + 1, hk⟩)) -
      MvPolynomial.eval w (aeval v (sectionLinearPoly K m ⟨k, by omega⟩)) =
      MvPolynomial.eval w (v ⟨k, by omega⟩) + MvPolynomial.eval w (v ⟨k + 1, hk⟩) := by
  simpa only [eval_aeval_sectionLinearPoly] using
    sectionU_succ_sub hk fun j ↦ MvPolynomial.eval w (v j)

/-- Polynomial PTE identities satisfied by `aeval v (sectionLinearPoly K m i)` when `∑ v_i = 0`. -/
theorem sum_aeval_sectionLinearPoly {K : Type u} [Field K] [CharZero K] {m : ℕ}
    {σ : Type*} {v : Fin m → MvPolynomial σ K} (hv : ∑ i, v i = 0) :
    (∑ i : Fin m, aeval v (sectionLinearPoly K m i) = 0) ∧
      (∑ i : Fin m, aeval v (sectionLinearPoly K m i) * v i = 0) ∧
      (∑ i : Fin m, (3 * aeval v (sectionLinearPoly K m i) ^ 2 * v i + v i ^ 3) = 0) := by
  have hpte : ∀ w : σ → K,
      IsPTEUV (fun i ↦ MvPolynomial.eval w (aeval v (sectionLinearPoly K m i)))
        (fun j ↦ MvPolynomial.eval w (v j)) := fun w ↦ by
    simpa only [eval_aeval_sectionLinearPoly] using
      isPTEUV_sectionU (by rw [← map_sum, hv, map_zero])
  refine ⟨MvPolynomial.funext fun w ↦ ?_, MvPolynomial.funext fun w ↦ ?_,
      MvPolynomial.funext fun w ↦ ?_⟩
  · rw [map_sum, map_zero]; exact (isPTEUV_iff.mp (hpte w)).1
  · rw [map_sum, map_zero]; simpa only [map_mul] using (isPTEUV_iff.mp (hpte w)).2.2.1
  · rw [map_sum, map_zero]
    simpa only [map_add, map_mul, map_pow, map_ofNat] using (isPTEUV_iff.mp (hpte w)).2.2.2

/-- Sum of shifted fiber coordinates `coneT K m i` vanishes. -/
theorem sum_coneT_eq_zero (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm1 : 1 ≤ m) :
    ∑ i : Fin m, coneT K m i = 0 := by
  simp only [coneT, coneS, Finset.sum_sub_distrib, sum_coneU K hm1,
    (sum_aeval_sectionLinearPoly (sum_coneV K hm1)).1, sub_zero]

/-- Rewriting `coneQ K m` in terms of `coneT K m`. -/
theorem coneQ_eq_sum_coneT (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm1 : 1 ≤ m) :
    coneQ K m = ∑ i : Fin m, coneT K m i * coneV K m i := by
  have hu : ∀ i, coneU K m i = coneS K m i + coneT K m i := fun i ↦ by simp [coneT]
  simp only [coneQ, hu, add_mul, Finset.sum_add_distrib, coneS,
    (sum_aeval_sectionLinearPoly (sum_coneV K hm1)).2.1, zero_add]

/-- Rewriting `coneC K m` around the section in terms of `coneS`, `coneT`, and `coneQT`. -/
theorem coneC_eq_coneT (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm1 : 1 ≤ m) :
    coneC K m = 6 * (∑ i : Fin m, coneS K m i * coneT K m i * coneV K m i) + 3 * coneQT K m := by
  have hsplit : ∀ i : Fin m, C 3 * coneU K m i ^ 2 * coneV K m i + coneV K m i ^ 3 =
      (3 * coneS K m i ^ 2 * coneV K m i + coneV K m i ^ 3) +
        6 * (coneS K m i * coneT K m i * coneV K m i) + 3 * (coneT K m i ^ 2 * coneV K m i) :=
    fun i ↦ by
      rw [show coneU K m i = coneS K m i + coneT K m i by simp [coneT],
        show (C (3 : K) : MvPolynomial (coneVar m) K) = 3 from map_ofNat _ _]; ring
  rw [coneC, Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  dsimp only [coneS]
  rw [(sum_aeval_sectionLinearPoly (sum_coneV K hm1)).2.2, zero_add, ← Finset.mul_sum,
    ← Finset.mul_sum, coneQT]

/-- Base coordinates $V_i$ in the $m - 1$ independent variables $X_0, \dots, X_{m-2}$. -/
noncomputable def baseV (K : Type u) [CommRing K] (m : ℕ) (i : Fin m) :
    MvPolynomial (Fin (m - 1)) K :=
  if h : i.1 < m - 1 then X ⟨i.1, h⟩ else -∑ j : Fin (m - 1), X j

/-- Unapplied definition of `baseV`. -/
theorem baseV_def (K : Type u) [CommRing K] (m : ℕ) (i : Fin m) :
    baseV K m i = if h : i.1 < m - 1 then X ⟨i.1, h⟩ else -∑ j : Fin (m - 1), X j := by rfl

/-- Base section coordinates `sectionLinearPoly K m i` evaluated at `baseV K m`. -/
noncomputable def baseS (K : Type u) [Field K] (m : ℕ) (i : Fin m) :
    MvPolynomial (Fin (m - 1)) K := aeval (baseV K m) (sectionLinearPoly K m i)

/-- Unapplied definition of `baseS`. -/
theorem baseS_def (K : Type u) [Field K] (m : ℕ) (i : Fin m) :
    baseS K m i = aeval (baseV K m) (sectionLinearPoly K m i) := by rfl

/-- Test point $(1, 1, 1, 0, \dots, 0)$ in `Fin (m - 1) → K` for nonvanishing checks. -/
noncomputable def testPt3 (K : Type u) [CommRing K] (m : ℕ) (j : Fin (m - 1)) : K :=
  if j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 then 1 else 0

/-- Evaluation of `baseV K m` at `testPt3 K m`. -/
theorem eval_baseV_testPt3 (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    MvPolynomial.eval (testPt3 K m) (baseV K m i) =
      if i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 then 1 else if i.1 = m - 1 then -3 else 0 := by
  have hsum : ∑ j : Fin (m - 1), testPt3 K m j = 3 := by
    rw [sum_eq_triple ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (testPt3 K m) fun j hj0 hj1 hj2 ↦ by
        dsimp only [testPt3]
        rw [ite_eq_right
          (fun h ↦ h.elim (fin_val_ne hj0) fun h' ↦ h'.elim (fin_val_ne hj1) (fin_val_ne hj2))]]
    simp [testPt3]; norm_num
  by_cases hi : i.1 < m - 1; · simp [baseV, hi, testPt3, show i.1 ≠ m - 1 by omega]
  have hlast : i.1 = m - 1 := by have := i.2; omega
  rw [baseV, dite_eq_right hi, map_neg, map_sum]; simp only [eval_X]
  change -(∑ j, testPt3 K m j) = _; rw [hsum, hlast, ite_eq_right (by omega), ite_eq_left rfl]

/-- Specific coordinate values of `baseV K m` at `testPt3 K m` for indices `0, 1, 2, m - 1`. -/
theorem eval_baseV_testPt3_pts (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial.eval (testPt3 K m) (baseV K m ⟨0, by omega⟩) = 1 ∧
    MvPolynomial.eval (testPt3 K m) (baseV K m ⟨1, by omega⟩) = 1 ∧
    MvPolynomial.eval (testPt3 K m) (baseV K m ⟨2, by omega⟩) = 1 ∧
    MvPolynomial.eval (testPt3 K m) (baseV K m ⟨m - 1, by omega⟩) = -3 :=
  ⟨by rw [eval_baseV_testPt3 K hm4]; simp, by rw [eval_baseV_testPt3 K hm4]; simp,
   by rw [eval_baseV_testPt3 K hm4]; simp,
   by rw [eval_baseV_testPt3 K hm4, ite_eq_right (by dsimp; omega), ite_eq_left rfl]⟩

end ConeSectionDefs

end Papers.arxiv_2610_26092

end
