module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2610_33425.Errata
public import Papers.arxiv_2610_33425.NCManifolds
public import Papers.arxiv_2610_33425.RationalMapLowerBound

import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import Mathlib.LinearAlgebra.Vandermonde
import Papers.arxiv_2610_33425.SylvesterBlocks

/-!
# Discriminant-Zero Homogeneous Quadratic Free Polynomials (`Δ = 0`)

Formalizes Theorem 1.3 (iii) of Jiachen Lu, *Noncommutative algebraic sets are not
generically nc manifolds* (`arXiv:2610.33425v1`, Section 1 lines 115–116 and Section 4 lines
456–458) under standard Lean axioms:

1. **Jacobson's commutator-nilpotence lemma** (`isNilpotent_of_commutator_eq_smul_sq`): over `ℂ`,
   `A * B - B * A = κ • (A * A)` with `κ ≠ 0` implies `trace (A ^ m) = 0` for `m ≥ 2`, hence all
   eigenvalues vanish via Vandermonde non-singularity and `A ^ n = 0`.
2. **Small-size commutativity vs. `n = 3` Jordan witness**: under `a * d ≠ b * c` and
   `Δ = (b + c) ^ 2 - 4 * a * d = 0`, all solutions in `ncZeroLocusAt n {homQuadFreePoly a b c d}`
   commute for `a = d = 0` or `n ≤ 2`, while `(a, b, c, d) = (1, 1, -1, 0)` at `n = 3` admits a
   non-commuting Jordan pair.
3. **Exact affine Zariski Krull dimension `n ^ 2` for `a ≠ 0 ∨ d ≠ 0`**: `discZeroCoordEquiv`
   reduces `a ≠ 0` to `U * Y - Y * U = (-2 * a / (b - c)) • (U * U)` (`U` nilpotent); stratifying
   by Jordan normal form of `U` and bounding Jacobian rank via `ratJacobiMatrixAt_conj_apply`
   yields `n ^ 2`, and `swapPairEquiv` extends this to `a ≠ 0 ∨ d ≠ 0`.

## Source correspondence

* Section 1, Theorem 1.3 (iii) (`lines 115–116`) and Section 4, proof of Theorem 1.3
  (`lines 456–458`) of Jiachen Lu, *Noncommutative algebraic sets are not generically nc
  manifolds*, `arXiv:2610.33425v1`.

## Formalization Notes

* Theorem 1.3 (iii) (`line 116`) of `arXiv:2610.33425v1`: under `a * d ≠ b * c` and
  `Δ = 0`, all solutions commute for `n ≤ 2` (and `a = d = 0`), whereas for `n ≥ 3` non-commuting
  solutions exist (`(a, b, c, d) = (1, 1, -1, 0)`, `n = 3`), while the affine Zariski Krull
  dimension remains `n ^ 2` whenever `a ≠ 0 ∨ d ≠ 0`.
-/

public section

open AlgebraicGeometry Matrix Order Set TopologicalSpace Topology

namespace Papers.arxiv_2610_33425

private lemma linearEquiv_image_eq_of_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] V) {S T : Set V} (h : ∀ z, e z ∈ T ↔ z ∈ S) : e '' S = T := by
  ext w
  exact ⟨by rintro ⟨z, hz, rfl⟩; exact (h z).mpr hz,
    fun hw ↦ ⟨e.symm w, by rw [← h, e.apply_symm_apply]; exact hw, e.apply_symm_apply w⟩⟩

/-! ### Jacobson's commutator-nilpotence lemma and small-size commutativity -/

section NilpotenceAndSmallSize

private lemma commutator_pow_eq_nsmul {R : Type*} [Ring R] [Module ℂ R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] {A B : R} {κ : ℂ}
    (hcomm : A * B - B * A = κ • (A * A)) (k : ℕ) :
    A ^ k * B - B * A ^ k = ((k : ℂ) * κ) • A ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : A ^ (k + 1) * B - B * A ^ (k + 1) =
        A * (A ^ k * B - B * A ^ k) + (A * B - B * A) * A ^ k := by rw [pow_succ']; noncomm_ring
    rw [hsplit, ih, hcomm, mul_smul_comm, smul_mul_assoc, ← pow_succ', ← sq, ← pow_add,
      show 2 + k = k + 1 + 1 by omega, ← add_smul]
    congr 1; push_cast; ring

private lemma trace_pow_eq_zero_of_commutator_eq_smul_sq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hcomm : A * B - B * A = κ • (A * A)) {m : ℕ} (hm : 2 ≤ m) : (A ^ m).trace = 0 := by
  have htr : (A ^ (m - 1) * B - B * A ^ (m - 1)).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  rw [commutator_pow_eq_nsmul hcomm (m - 1), Matrix.trace_smul, smul_eq_mul,
    show m - 1 + 1 = m by omega] at htr
  exact (mul_eq_zero.mp htr).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hκ)

private lemma upperTriangular_pow_apply_diag {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (htri : J.IsUpperTriangular) (m : ℕ) (a : Fin n) : (J ^ m) a a = (J a a) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [ih, pow_succ]
    · intro b _ hba; rcases lt_or_gt_of_ne hba with hlt | hgt
      · rw [(htri.pow m) hlt, zero_mul]
      · rw [htri hgt, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma upperTriangular_pow_eq_zero_of_diag_eq_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (htri : J.IsUpperTriangular) (hdiag : ∀ a : Fin n, J a a = 0) : J ^ n = 0 := by
  have hstep : ∀ k : ℕ, ∀ i j : Fin n, (j : ℕ) < (i : ℕ) + k → (J ^ k) i j = 0 := by
    intro k; induction k with
    | zero => intro i j hij; rw [pow_zero]; exact Matrix.one_apply_ne fun h ↦ by subst h; omega
    | succ k ih =>
      intro i j hij; rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hli : (l : ℕ) < (i : ℕ) + k
      · rw [ih i l hli, zero_mul]
      · rcases lt_trichotomy (j : ℕ) (l : ℕ) with hlt | heq | hgt
        · rw [htri (Fin.lt_def.mpr hlt), mul_zero]
        · obtain rfl : j = l := Fin.ext heq; rw [hdiag j, mul_zero]
        · omega
  ext i j; exact hstep n i j (Nat.lt_add_left (i : ℕ) j.2)

private lemma diag_eq_zero_of_sum_pow_eq_zero {n : ℕ} (z : Fin n → ℂ)
    (hsum : ∀ m : ℕ, 2 ≤ m → ∑ a : Fin n, z a ^ m = 0) (a₀ : Fin n) : z a₀ = 0 := by
  classical
  by_contra hza₀
  let S : Finset ℂ := (Finset.univ.image z).erase 0
  have hS_pos : 0 < S.card := Finset.card_pos.mpr
    ⟨z a₀, Finset.mem_erase.mpr ⟨hza₀, Finset.mem_image_of_mem z (Finset.mem_univ a₀)⟩⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  let w : Fin S.card → ℂ := fun j ↦ (e j).1
  have hw_inj : Function.Injective w := fun _ _ h ↦ e.injective (Subtype.ext h)
  have hw_ne : ∀ j : Fin S.card, w j ≠ 0 := fun j ↦ (Finset.mem_erase.mp (e j).2).1
  let mult : Fin S.card → ℕ := fun j ↦ (Finset.univ.filter fun a : Fin n ↦ z a = w j).card
  have hmult_pos (j : Fin S.card) : 0 < mult j := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (e j).2)
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  let vec : Fin S.card → ℂ := fun j ↦ (mult j : ℂ) * w j ^ 2
  have hvmul : (Matrix.vandermonde w)ᵀ *ᵥ vec = 0 := by
    ext k
    have hpart (j : Fin S.card) : w j ^ (k : ℕ) * vec j =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ z a = w j), z a ^ ((k : ℕ) + 2) := by
      have hc : ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ z a = w j), z a ^ ((k : ℕ) + 2) =
          ∑ _a ∈ Finset.univ.filter (fun a : Fin n ↦ z a = w j), w j ^ ((k : ℕ) + 2) :=
        Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]; dsimp only [vec]; ring
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply, hpart]
    rw [← Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ ha₁ ha₂ ↦
      hne (hw_inj ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2))]
    have hunion : Finset.univ.biUnion
          (fun j : Fin S.card ↦ Finset.univ.filter (fun a : Fin n ↦ z a = w j)) =
        Finset.univ.filter (fun a : Fin n ↦ z a ≠ 0) := by
      ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ hw_ne j, fun hza ↦ ?_⟩
      have haS : z a ∈ S :=
        Finset.mem_erase.mpr ⟨hza, Finset.mem_image_of_mem z (Finset.mem_univ a)⟩
      exact ⟨S.equivFin ⟨z a, haS⟩, by change z a = (e (S.equivFin ⟨z a, haS⟩)).1; simp [e]⟩
    rw [hunion]
    have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ ¬z a ≠ 0), z a ^ ((k : ℕ) + 2) = 0 :=
      Finset.sum_eq_zero fun _ ha ↦ by
        rw [not_not.mp (Finset.mem_filter.mp ha).2, zero_pow (by omega)]
    have htot := hsum ((k : ℕ) + 2) (by omega)
    rwa [← Finset.sum_filter_add_sum_filter_not (p := fun a : Fin n ↦ z a ≠ 0),
      h0, add_zero] at htot
  have hdet_ne : ((Matrix.vandermonde w)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hj ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (hw_inj h).symm
  have hvec0 : vec = 0 := by
    have hmul := congrArg (((Matrix.vandermonde w)ᵀ)⁻¹ *ᵥ ·) hvmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (hmult_pos ⟨0, hS_pos⟩).ne')
    (pow_ne_zero 2 (hw_ne ⟨0, hS_pos⟩)) (congrFun hvec0 ⟨0, hS_pos⟩)

private lemma conj_pow_eq {n : ℕ} (P : GL (Fin n) ℂ) (A J : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.val * A * P.inv = J) (m : ℕ) : A ^ m = P.inv * J ^ m * P.val := by
  have hA : A = P.inv * J * P.val := by
    calc A = (P.inv * P.val) * A * (P.inv * P.val) := by simp
      _ = P.inv * (P.val * A * P.inv) * P.val := by simp only [Matrix.mul_assoc]
      _ = P.inv * J * P.val := by rw [hP]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, hA]
    calc P.inv * J ^ m * P.val * (P.inv * J * P.val)
        = P.inv * (J ^ m * (P.val * P.inv) * J) * P.val := by simp only [Matrix.mul_assoc]
      _ = P.inv * J ^ (m + 1) * P.val := by rw [P.val_inv, Matrix.mul_one, ← pow_succ]

private lemma nilpotent_exists_isSimilar_zero_jordan {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsNilpotent A) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (P : GL (Fin n) ℂ),
      (∀ i, 1 ≤ r i) ∧ P.val * A * P.inv = Matrix.jordanNormalMatrix r (fun _ ↦ 0) hsum := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨p, r, μ, hsum, hr, P, hP⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  set J := Matrix.jordanNormalMatrix r μ hsum
  have hJk : J ^ k = 0 := by
    have h := congrArg (fun M ↦ P.val * M * P.inv) hk
    rw [conj_pow_eq P A J hP k] at h
    calc J ^ k = (P.val * P.inv) * J ^ k * (P.val * P.inv) := by simp
      _ = P.val * (P.inv * J ^ k * P.val) * P.inv := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h]; simp
  have htri := Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum
  have hμ_zero : μ = fun _ ↦ 0 := by
    ext i; let idx : Fin n := Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩)
    have hpow0 : (J idx idx) ^ k = 0 := by
      rw [← upperTriangular_pow_apply_diag htri k idx, hJk, Matrix.zero_apply]
    have hJ_idx : J idx idx = μ i := by
      dsimp only [J, idx]
      rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]
    exact eq_zero_of_pow_eq_zero (hJ_idx ▸ hpow0)
  exact ⟨p, r, hsum, P, hr, by dsimp only [J] at hP; rw [hP, hμ_zero]⟩

private lemma nilpotent_pow_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsNilpotent A) :
    A ^ n = 0 := by
  obtain ⟨p, r, hsum, P, _, hP⟩ := nilpotent_exists_isSimilar_zero_jordan hA
  have hJn : (Matrix.jordanNormalMatrix r (fun _ ↦ (0 : ℂ)) hsum) ^ n = 0 :=
    upperTriangular_pow_eq_zero_of_diag_eq_zero
      (Matrix.isUpperTriangular_jordanNormalMatrix r (fun _ ↦ (0 : ℂ)) hsum) fun a ↦ by
        obtain ⟨⟨i, k⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective a
        change Matrix.jordanNormalMatrix r (fun _ ↦ (0 : ℂ)) hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩)) = 0
        rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]
  rw [conj_pow_eq P A _ hP n, hJn, Matrix.mul_zero, Matrix.zero_mul]

private lemma isNilpotent_of_trace_pow_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (htr : ∀ m : ℕ, 2 ≤ m → (A ^ m).trace = 0) : IsNilpotent A := by
  obtain ⟨p, r, μ, hsum, _, P, hP⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  set J := Matrix.jordanNormalMatrix r μ hsum
  have htri := Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum
  have hJ_diag : ∀ a : Fin n, J a a = 0 :=
    diag_eq_zero_of_sum_pow_eq_zero (fun a ↦ J a a) fun m hm ↦ by
      have htr_m : (J ^ m).trace = 0 := by
        have h := htr m hm
        rwa [conj_pow_eq P A J hP m, Matrix.trace_mul_cycle, P.val_inv, Matrix.one_mul] at h
      have htr_sum : (J ^ m).trace = ∑ a : Fin n, (J a a) ^ m :=
        Finset.sum_congr rfl fun a _ ↦ upperTriangular_pow_apply_diag htri m a
      rwa [htr_sum] at htr_m
  refine ⟨n, ?_⟩
  rw [conj_pow_eq P A J hP n, upperTriangular_pow_eq_zero_of_diag_eq_zero htri hJ_diag,
    Matrix.mul_zero, Matrix.zero_mul]

/-- **Jacobson's commutator-nilpotence lemma** over `ℂ`: if `A * B - B * A = κ • (A * A)` with
`κ ≠ 0`, then `A` is nilpotent (`A ^ n = 0`). -/
theorem isNilpotent_of_commutator_eq_smul_sq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    {κ : ℂ} (hκ : κ ≠ 0) (hcomm : A * B - B * A = κ • (A * A)) : IsNilpotent A :=
  isNilpotent_of_trace_pow_eq_zero fun _ hm ↦ trace_pow_eq_zero_of_commutator_eq_smul_sq hκ hcomm hm

private lemma discZero_b_ne_c {a b c d : ℂ} (had : a * d ≠ b * c)
    (hΔ : (b + c) ^ 2 - 4 * a * d = 0) : b ≠ c := by
  rintro rfl; exact had (by linear_combination -(1 / 4 : ℂ) * hΔ)

private lemma discZero_quad_eq_iff {a b c d : ℂ} (ha : a ≠ 0) (had : a * d ≠ b * c)
    (hΔ : (b + c) ^ 2 - 4 * a * d = 0) {n : ℕ} (U Y : Matrix (Fin n) (Fin n) ℂ) :
    let X := U - ((b + c) / (2 * a)) • Y
    a • (X * X) + b • (X * Y) + c • (Y * X) + d • (Y * Y) = 0 ↔
      U * Y - Y * U = (-2 * a / (b - c)) • (U * U) := by
  have hbc : b - c ≠ 0 := sub_ne_zero.mpr (discZero_b_ne_c had hΔ)
  have ha2 : (2 : ℂ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  dsimp only
  have hid :
      a • ((U - ((b + c) / (2 * a)) • Y) * (U - ((b + c) / (2 * a)) • Y)) +
          b • ((U - ((b + c) / (2 * a)) • Y) * Y) +
          c • (Y * (U - ((b + c) / (2 * a)) • Y)) + d • (Y * Y) =
        ((b - c) / 2) • (U * Y - Y * U - (-2 * a / (b - c)) • (U * U)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [ha2, hbc]; linear_combination -(Y i k * Y k j) * hΔ
  rw [hid, smul_eq_zero, or_iff_right (div_ne_zero hbc two_ne_zero), sub_eq_zero]

private lemma commute_shift_iff (μ : ℂ) {n : ℕ} (U Y : Matrix (Fin n) (Fin n) ℂ) :
    Commute (U - μ • Y) Y ↔ Commute U Y :=
  ⟨fun h ↦ by simpa [sub_add_cancel] using h.add_left ((Commute.refl Y).smul_left μ),
   fun h ↦ h.sub_left ((Commute.refl Y).smul_left μ)⟩

/-- When `a ≠ 0`, `a * d ≠ b * c`, and `Δ = (b + c) ^ 2 - 4 * a * d = 0`, every matrix pair
`(x 0, x 1)` in `ncZeroLocusAt n {homQuadFreePoly a b c d}` has nilpotent shifted matrix
`x 0 + ((b + c) / (2 * a)) • x 1`. -/
theorem isNilpotent_shift_of_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero
    {a b c d : ℂ} (ha : a ≠ 0) (had : a * d ≠ b * c) (hΔ : (b + c) ^ 2 - 4 * a * d = 0)
    {n : ℕ+} {x : Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    (hx : x ∈ ncZeroLocusAt n {homQuadFreePoly a b c d}) :
    IsNilpotent (x 0 + ((b + c) / (2 * a)) • x 1) := by
  have h0 : a • (x 0 * x 0) + b • (x 0 * x 1) + c • (x 1 * x 0) + d • (x 1 * x 1) = 0 := by
    simpa [mem_ncZeroLocusAt_iff] using hx (homQuadFreePoly a b c d) (Set.mem_singleton _)
  let U := x 0 + ((b + c) / (2 * a)) • x 1
  have hX : x 0 = U - ((b + c) / (2 * a)) • x 1 := by simp [U]
  have heq := (discZero_quad_eq_iff ha had hΔ U (x 1)).mp (hX ▸ h0)
  have hκ : -2 * a / (b - c) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) ha) (sub_ne_zero.mpr (discZero_b_ne_c had hΔ))
  exact isNilpotent_of_commutator_eq_smul_sq hκ heq

private lemma nilpotent_pow_two_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsNilpotent A) : A * A = 0 := by
  have hAn : A ^ n = 0 := nilpotent_pow_eq_zero hA
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
  · exact Subsingleton.elim _ _
  · rw [pow_one] at hAn; rw [hAn, mul_zero]
  · rw [sq] at hAn; exact hAn

/-- When `a = 0`, `d = 0`, `a * d ≠ b * c`, and `Δ = (b + c) ^ 2 - 4 * a * d = 0`, every
solution `x ∈ ncZeroLocusAt n {homQuadFreePoly 0 b c 0}` commutes for all `n : ℕ+`. -/
theorem commute_of_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero_of_a_eq_zero_d_eq_zero
    {b c : ℂ} (had : (0 : ℂ) * 0 ≠ b * c) (hΔ : (b + c) ^ 2 - 4 * 0 * 0 = 0)
    (n : ℕ+) {x : Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    (hx : x ∈ ncZeroLocusAt n {homQuadFreePoly 0 b c 0}) :
    Commute (x 0) (x 1) := by
  have h0 : (0 : ℂ) • (x 0 * x 0) + b • (x 0 * x 1) + c • (x 1 * x 0) + (0 : ℂ) • (x 1 * x 1) = 0 :=
    by simpa [mem_ncZeroLocusAt_iff] using hx (homQuadFreePoly 0 b c 0) (Set.mem_singleton _)
  have hb : b ≠ 0 := left_ne_zero_of_mul (by simpa using had.symm)
  obtain rfl : c = -b := eq_neg_of_add_eq_zero_right
    (eq_zero_of_pow_eq_zero (by linear_combination hΔ : (b + c) ^ 2 = 0))
  have hcomm_smul : b • (x 0 * x 1 - x 1 * x 0) = 0 := by
    rw [smul_sub, sub_eq_add_neg, ← neg_smul]; simpa using h0
  exact sub_eq_zero.mp ((smul_eq_zero.mp hcomm_smul).resolve_left hb)

/-- For `a * d ≠ b * c`, `Δ = (b + c) ^ 2 - 4 * a * d = 0`, and matrix size `n ≤ 2`, every
solution `x ∈ ncZeroLocusAt n {homQuadFreePoly a b c d}` commutes (`Commute (x 0) (x 1)`). -/
theorem commute_of_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero_of_le_two
    {a b c d : ℂ} (had : a * d ≠ b * c) (hΔ : (b + c) ^ 2 - 4 * a * d = 0)
    {n : ℕ+} (hn : (n : ℕ) ≤ 2) {x : Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    (hx : x ∈ ncZeroLocusAt n {homQuadFreePoly a b c d}) :
    Commute (x 0) (x 1) := by
  have h0 : a • (x 0 * x 0) + b • (x 0 * x 1) + c • (x 1 * x 0) + d • (x 1 * x 1) = 0 := by
    simpa [mem_ncZeroLocusAt_iff] using hx (homQuadFreePoly a b c d) (Set.mem_singleton _)
  by_cases ha : a = 0
  · subst ha; by_cases hd : d = 0
    · subst hd
      exact commute_of_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero_of_a_eq_zero_d_eq_zero
        had hΔ n hx
    · have hb : b ≠ 0 := left_ne_zero_of_mul (by simpa using had.symm)
      obtain rfl : c = -b := eq_neg_of_add_eq_zero_right
        (eq_zero_of_pow_eq_zero (by linear_combination hΔ : (b + c) ^ 2 = 0))
      have hcomm_eq : x 1 * x 0 - x 0 * x 1 = (d / b) • (x 1 * x 1) := by
        have h1 : b • (x 1 * x 0 - x 0 * x 1) = d • (x 1 * x 1) := by
          ext i j; have hij := congr_fun (congr_fun h0 i) j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
            smul_eq_mul] at hij ⊢; linear_combination -hij
        rw [← one_smul ℂ (x 1 * x 0 - x 0 * x 1), ← inv_mul_cancel₀ hb, mul_smul, h1, ← mul_smul,
          div_eq_inv_mul, mul_comm]
      have hY2 : x 1 * x 1 = 0 := nilpotent_pow_two_eq_zero_of_le_two hn
        (isNilpotent_of_commutator_eq_smul_sq (div_ne_zero hd hb) hcomm_eq)
      rw [hY2, smul_zero, sub_eq_zero] at hcomm_eq; exact hcomm_eq.symm
  · have hU2 := nilpotent_pow_two_eq_zero_of_le_two hn
      (isNilpotent_shift_of_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero ha had hΔ hx)
    let U := x 0 + ((b + c) / (2 * a)) • x 1
    have hX : x 0 = U - ((b + c) / (2 * a)) • x 1 := by simp [U]
    have heq := (discZero_quad_eq_iff ha had hΔ U (x 1)).mp (hX ▸ h0)
    rw [hU2, smul_zero, sub_eq_zero] at heq; rw [hX]; exact (commute_shift_iff _ U (x 1)).mpr heq

/-- **Sharp `n = 3` boundary witness for Theorem 1.3 (iii)**: at
`(a, b, c, d) = (1, 1, -1, 0)` (`1 * 0 ≠ 1 * (-1)`, `Δ = 0`), the `3 × 3` Jordan pair
`X = E_{0,1} + E_{1,2}` and `Y = -E_{1,2}` satisfies `X² + X Y - Y X = 0` while
`¬ Commute X Y`. -/
theorem exists_noncommuting_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero_fin_three :
    (1 : ℂ) * 0 ≠ 1 * (-1) ∧
      ((1 + (-1 : ℂ)) ^ 2 - 4 * 1 * 0 = 0) ∧
      ∃ x : Fin 2 → Matrix (Fin (3 : ℕ+)) (Fin (3 : ℕ+)) ℂ,
        x ∈ ncZeroLocusAt (3 : ℕ+) {homQuadFreePoly 1 1 (-1) 0} ∧
          ¬ Commute (x 0) (x 1) ∧
          x ∉ commZeroLocusAt (3 : ℕ+) {homQuadFreePoly 1 1 (-1) 0} := by
  let X : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
  let Y : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦ if i = 1 ∧ j = 2 then -1 else 0
  have hzero : (1 : ℂ) • (X * X) + (1 : ℂ) • (X * Y) + (-1 : ℂ) • (Y * X) + (0 : ℂ) • (Y * Y) = 0 :=
    by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply]
  have hne : X * Y ≠ Y * X := fun heq ↦ by
    have h02 := congr_fun (congr_fun heq 0) 2; simp [X, Y, Matrix.mul_apply] at h02
  refine ⟨by norm_num, by norm_num, ![X, Y], ?_, hne, ?_⟩
  · rw [mem_ncZeroLocusAt_iff]; rintro p (rfl : p = homQuadFreePoly 1 1 (-1) 0)
    rw [freeEval_homQuadFreePoly]; exact hzero
  · intro hmem; rw [mem_commZeroLocusAt_iff] at hmem; exact hne (hmem.2 0 1)

end NilpotenceAndSmallSize

/-! ### Coordinate equivalences and exact affine Zariski Krull dimension `n ^ 2` -/

section DiscZeroDimension

/-- `ℂ`-linear equivalence on `Fin 2 × Fin n × Fin n → ℂ` sending `(U, Y)` to
`(U - ((b + c) / (2 * a)) • Y, Y)`. -/
@[expose]
noncomputable def discZeroCoordEquiv (a b c : ℂ) (n : ℕ) :
    (Fin 2 × Fin n × Fin n → ℂ) ≃ₗ[ℂ] (Fin 2 × Fin n × Fin n → ℂ) where
  toFun z p :=
    if p.1 = 0 then z (0, p.2.1, p.2.2) - ((b + c) / (2 * a)) * z (1, p.2.1, p.2.2)
    else z (1, p.2.1, p.2.2)
  invFun w p :=
    if p.1 = 0 then w (0, p.2.1, p.2.2) + ((b + c) / (2 * a)) * w (1, p.2.1, p.2.2)
    else w (1, p.2.1, p.2.2)
  left_inv z := by funext ⟨k, i, j⟩; fin_cases k <;> simp
  right_inv w := by funext ⟨k, i, j⟩; fin_cases k <;> simp
  map_add' z₁ z₂ := by funext ⟨k, i, j⟩; fin_cases k <;> simp; ring
  map_smul' r z := by funext ⟨k, i, j⟩; fin_cases k <;> simp; ring

/-- Definitional expansion of `discZeroCoordEquiv`. -/
theorem discZeroCoordEquiv_def (a b c : ℂ) (n : ℕ) (z : Fin 2 × Fin n × Fin n → ℂ) :
    discZeroCoordEquiv a b c n z = fun p ↦
      if p.1 = 0 then z (0, p.2.1, p.2.2) - ((b + c) / (2 * a)) * z (1, p.2.1, p.2.2)
      else z (1, p.2.1, p.2.2) := rfl

@[simp, grind =]
theorem discZeroCoordEquiv_apply_zero (a b c : ℂ) (n : ℕ)
    (z : Fin 2 × Fin n × Fin n → ℂ) (i j : Fin n) :
    discZeroCoordEquiv a b c n z (0, i, j) = z (0, i, j) - ((b + c) / (2 * a)) * z (1, i, j) := rfl

@[simp, grind =]
theorem discZeroCoordEquiv_apply_one (a b c : ℂ) (n : ℕ)
    (z : Fin 2 × Fin n × Fin n → ℂ) (i j : Fin n) :
    discZeroCoordEquiv a b c n z (1, i, j) = z (1, i, j) := rfl

private def commutatorSqCoords (n : ℕ) (κ : ℂ) : Set (Fin 2 × Fin n × Fin n → ℂ) :=
  {z | let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (0, i, j)
       let Y : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (1, i, j)
       U * Y - Y * U = κ • (U * U)}

private lemma image_discZeroCoordEquiv_commutatorSqCoords {a b c d : ℂ} (ha : a ≠ 0)
    (had : a * d ≠ b * c) (hΔ : (b + c) ^ 2 - 4 * a * d = 0) (n : ℕ) [NeZero n] :
    discZeroCoordEquiv a b c n '' commutatorSqCoords n (-2 * a / (b - c)) =
      ncZeroCoordsAt n {homQuadFreePoly a b c d} := by
  refine linearEquiv_image_eq_of_iff (discZeroCoordEquiv a b c n) fun z ↦ ?_
  rw [mem_ncZeroCoordsAt_iff]; simp only [Set.mem_singleton_iff, forall_eq, lift_homQuadFreePoly]
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (0, i, j)
  let Y : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (1, i, j)
  have hX : (Matrix.of fun i j : Fin n ↦ discZeroCoordEquiv a b c n z (0, i, j)) =
      U - ((b + c) / (2 * a)) • Y := by ext i j; rfl
  have hY : (Matrix.of fun i j : Fin n ↦ discZeroCoordEquiv a b c n z (1, i, j)) = Y := by
    ext i j; rfl
  rw [hX, hY]; exact discZero_quad_eq_iff ha had hΔ U Y

private def zeroFirstMatSubmodule (n : ℕ) : Submodule ℂ (Fin 2 × Fin n × Fin n → ℂ) where
  carrier := {z | ∀ i j : Fin n, z (0, i, j) = 0}
  zero_mem' _ _ := rfl
  add_mem' hz₁ hz₂ i j := by dsimp at hz₁ hz₂ ⊢; simp [hz₁ i j, hz₂ i j]
  smul_mem' _ _ hz i j := by dsimp at hz ⊢; simp [hz i j]

private lemma finrank_zeroFirstMatSubmodule (n : ℕ) :
    Module.finrank ℂ (zeroFirstMatSubmodule n) = n ^ 2 := by
  let e : zeroFirstMatSubmodule n ≃ₗ[ℂ] (Fin n × Fin n → ℂ) :=
    { toFun := fun z p ↦ z.1 (1, p.1, p.2)
      invFun := fun y ↦ ⟨fun q ↦ if q.1 = 0 then 0 else y (q.2.1, q.2.2), fun _ _ ↦ rfl⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun ⟨k, i, j⟩ ↦ by
        fin_cases k
        · exact (z.2 i j).symm
        · rfl
      right_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]

private lemma le_topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_disc_zero
    {a b c d : ℂ} (ha : a ≠ 0) (hΔ : (b + c) ^ 2 - 4 * a * d = 0) (n : ℕ) [NeZero n] :
    ((n ^ 2 : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ commZeroCoordsAt n {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n))) := by
  let _ := affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n)
  have hsub : discZeroCoordEquiv a b c n '' (zeroFirstMatSubmodule n : Set _) ⊆
      commZeroCoordsAt n {homQuadFreePoly a b c d} := by
    rintro _ ⟨z, hz, rfl⟩; rw [mem_commZeroCoordsAt_iff]
    let Y : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (1, i, j)
    have hX : (Matrix.of fun i j : Fin n ↦ discZeroCoordEquiv a b c n z (0, i, j)) =
        -((b + c) / (2 * a)) • Y := by ext i j; simp [discZeroCoordEquiv_apply_zero, hz i j, Y]
    have hY : (Matrix.of fun i j : Fin n ↦ discZeroCoordEquiv a b c n z (1, i, j)) = Y := by
      ext i j; rfl
    refine ⟨?_, ?_⟩
    · rintro p (rfl : p = homQuadFreePoly a b c d); rw [lift_homQuadFreePoly, hX, hY]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.zero_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      field_simp [mul_ne_zero two_ne_zero ha]; linear_combination -(Y i k * Y k j) * hΔ
    · intro r s; fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · exact Commute.refl _
      · rw [hX, hY]; exact Commute.smul_left (Commute.refl Y) _
      · rw [hX, hY]; exact (Commute.smul_left (Commute.refl Y) _).symm
      · exact Commute.refl _
  have hmono := topologicalKrullDim_subspace_mono hsub
  rwa [topologicalKrullDim_affineZariski_image_linearEquiv,
    topologicalKrullDim_affineZariski_submodule, finrank_zeroFirstMatSubmodule] at hmono

private abbrev NilpJordanIdx (n : ℕ) : Type :=
  Σ p : Fin (n + 1), {r : Fin p → Fin (n + 1) // ∑ i, (r i : ℕ) = n}

private def nilpJordanMat {n : ℕ} (α : NilpJordanIdx n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.jordanNormalMatrix (fun i ↦ (α.2.1 i : ℕ)) (fun _ ↦ 0) α.2.2

private def nilpStratum {n : ℕ} (κ : ℂ) (α : NilpJordanIdx n) :
    Set (Fin 2 × Fin n × Fin n → ℂ) :=
  {z | ∃ (P : GL (Fin n) ℂ) (W : Matrix (Fin n) (Fin n) ℂ),
    nilpJordanMat α * W - W * nilpJordanMat α = κ • (nilpJordanMat α * nilpJordanMat α) ∧
      (Matrix.of fun i j ↦ z (0, i, j)) = P.val * nilpJordanMat α * P.inv ∧
      (Matrix.of fun i j ↦ z (1, i, j)) = P.val * W * P.inv}

private lemma commutatorSqCoords_subset_iUnion_nilpStratum {n : ℕ} {κ : ℂ} (hκ : κ ≠ 0) :
    commutatorSqCoords n κ ⊆ ⋃ α : NilpJordanIdx n, nilpStratum κ α := by
  intro z hz
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (0, i, j)
  let Y : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (1, i, j)
  obtain ⟨p, r, hsum, P, hr, hP⟩ :=
    nilpotent_exists_isSimilar_zero_jordan (isNilpotent_of_commutator_eq_smul_sq hκ hz)
  have hp_le : p ≤ n :=
    by simpa [hsum] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hr i
  have hr_le (i : Fin p) : r i ≤ n :=
    hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  let α : NilpJordanIdx n := ⟨⟨p, Nat.lt_succ_of_le hp_le⟩,
    ⟨fun i ↦ ⟨r i, Nat.lt_succ_of_le (hr_le i)⟩, by simpa using hsum⟩⟩
  have hJα : nilpJordanMat α = Matrix.jordanNormalMatrix r (fun _ ↦ 0) hsum := rfl
  refine Set.mem_iUnion.mpr ⟨α, P⁻¹, P.val * Y * P.inv, ?_, ?_, ?_⟩
  · rw [hJα, ← hP]
    calc (P.val * U * P.inv) * (P.val * Y * P.inv) - (P.val * Y * P.inv) * (P.val * U * P.inv)
        = P.val * (U * Y - Y * U) * P.inv := by
          simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]; congr 2
          · rw [← Matrix.mul_assoc P.inv P.val (Y * P.inv), P.inv_val, Matrix.one_mul]
          · rw [← Matrix.mul_assoc P.inv P.val (U * P.inv), P.inv_val, Matrix.one_mul]
      _ = κ • ((P.val * U * P.inv) * (P.val * U * P.inv)) := by
          rw [hz]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          congr 3; rw [← Matrix.mul_assoc P.inv P.val (U * P.inv), P.inv_val, Matrix.one_mul]
  · rw [hJα, ← hP]; simp [-Units.val_inv_eq_inv_val, Matrix.mul_assoc]
  · simp [-Units.val_inv_eq_inv_val, Matrix.mul_assoc]; rfl

private lemma topologicalKrullDim_zariskiClosure_nilpStratum_le {n : ℕ} {κ : ℂ}
    (α : NilpJordanIdx n) :
    @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure ℂ (nilpStratum κ α)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n))) ≤
      ((n ^ 2 : ℕ) : WithBot ℕ∞) := by
  classical
  let _ := affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n)
  by_cases hemp : (nilpStratum κ α).Nonempty
  · obtain ⟨_, _, W₀, hW₀, _, _⟩ := hemp
    let J := nilpJordanMat α
    let Zsub := twistedSylvesterKer (1 : ℂ) J J
    let c : ℕ := Module.finrank ℂ Zsub
    let b : Module.Basis (Fin c) ℂ Zsub := Module.finBasis ℂ Zsub
    let B : (Fin c → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      Zsub.subtype ∘ₗ b.equivFun.symm.toLinearMap
    have hB_sum (u : Fin c → ℂ) : B u = ∑ l : Fin c, u l • B (Pi.single l 1) := by
      have hu : u = ∑ l : Fin c, u l • Pi.single l (1 : ℂ) := by ext l'; simp [Pi.single_apply]
      conv_lhs => rw [hu, map_sum]; simp only [map_smul]
    let σ := (Fin n × Fin n) ⊕ Fin c
    let Mpoly : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ) :=
      Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
    let Wpoly : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ) :=
      Matrix.of fun i j ↦ MvPolynomial.C (W₀ i j) +
        ∑ l : Fin c, MvPolynomial.C (B (Pi.single l 1) i j) * MvPolynomial.X (Sum.inr l)
    let Pmap : (Fin 2 × Fin n × Fin n) → MvPolynomial σ ℂ := fun p ↦
      if p.1 = 0 then ((Mpoly * J.map MvPolynomial.C * Mpoly.adjugate :
        Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) p.2.1 p.2.2)
      else ((Mpoly * Wpoly * Mpoly.adjugate :
        Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) p.2.1 p.2.2)
    let Dmap : (Fin 2 × Fin n × Fin n) → MvPolynomial σ ℂ := fun _ ↦ Mpoly.det
    let Uopen : Set (σ → ℂ) := {x : σ → ℂ | MvPolynomial.eval x Mpoly.det ≠ 0}
    have hU_open : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) Uopen :=
      isOpen_affineZariski_basicOpen Mpoly.det
    have hU_ne : Uopen.Nonempty := by
      let xId : σ → ℂ := Sum.elim (fun p : Fin n × Fin n ↦ (1 : Matrix _ _ ℂ) p.1 p.2) 0
      have hM_id : (MvPolynomial.eval xId).mapMatrix Mpoly = 1 := by ext i j; simp [Mpoly, xId]
      refine ⟨xId, ?_⟩; change MvPolynomial.eval xId Mpoly.det ≠ 0
      rw [RingHom.map_det (MvPolynomial.eval xId) Mpoly, hM_id, Matrix.det_one]; exact one_ne_zero
    have hW_eval (x : σ → ℂ) :
        (MvPolynomial.eval x).mapMatrix Wpoly = W₀ + B (fun l ↦ x (Sum.inr l)) := by
      rw [hB_sum]; ext i j; simp [Wpoly, Matrix.add_apply, Matrix.sum_apply, mul_comm]
    have hsub_rat : nilpStratum κ α ⊆
        (fun x p ↦ MvPolynomial.eval x (Pmap p) / MvPolynomial.eval x (Dmap p)) '' Uopen := by
      rintro z ⟨P, W, hW, h0, h1⟩
      have hdiff : W - W₀ ∈ Zsub := by
        rw [mem_twistedSylvesterKer_iff, one_smul]
        have hW' : W * J = J * W - κ • (J * J) := by rw [← hW]; abel
        have hW₀' : W₀ * J = J * W₀ - κ • (J * J) := by rw [← hW₀]; abel
        rw [Matrix.sub_mul, hW', hW₀', Matrix.mul_sub]; abel
      let u : Fin c → ℂ := b.equivFun ⟨W - W₀, hdiff⟩
      have hWu : W = W₀ + B u := by
        have hBu : B u = W - W₀ := by
          change (b.equivFun.symm (b.equivFun ⟨W - W₀, hdiff⟩)).1 = W - W₀
          rw [b.equivFun.symm_apply_apply]
        rw [hBu, add_sub_cancel]
      let x : σ → ℂ := Sum.elim (fun q : Fin n × Fin n ↦ P.val q.1 q.2) u
      have hMx : (MvPolynomial.eval x).mapMatrix Mpoly = P.val := by ext i j; simp [Mpoly, x]
      have hxU : x ∈ Uopen := by
        change MvPolynomial.eval x Mpoly.det ≠ 0
        rw [RingHom.map_det (MvPolynomial.eval x) Mpoly, hMx]; exact gl_det_ne_zero P
      have hconj (A : Matrix (Fin n) (Fin n) ℂ) (Ap : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
          (hAp : (MvPolynomial.eval x).mapMatrix Ap = A) (i j : Fin n) :
          MvPolynomial.eval x ((Mpoly * Ap * Mpoly.adjugate) i j) / MvPolynomial.eval x Mpoly.det =
            (P.val * A * P.inv) i j := by
        have hm :=
          congr_fun (congr_fun (map_conj_adj_div (MvPolynomial.eval x) Mpoly Ap P hMx.symm) i) j
        change ((MvPolynomial.eval x).mapMatrix (Mpoly * Ap * Mpoly.adjugate)) i j /
          MvPolynomial.eval x Mpoly.det = _
        rw [hm, hAp, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hxU]
      refine ⟨x, hxU, funext fun ⟨k, i, j⟩ ↦ ?_⟩; fin_cases k
      · simp only [Pmap, Dmap, Fin.zero_eta, Fin.isValue, ↓reduceIte]
        rw [hconj J (J.map MvPolynomial.C) (by ext a b'; simp) i j]
        exact (congr_fun (congr_fun h0 i) j).symm
      · simp only [Pmap, Dmap, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        rw [hconj W Wpoly (by rw [hW_eval, hWu]; rfl) i j]
        exact (congr_fun (congr_fun h1 i) j).symm
    have hrank_le : ∀ x ∈ Uopen, (ratJacobiMatrixAt Pmap Dmap x).rank ≤ n ^ 2 := by
      intro x hxU
      let Mx : Matrix (Fin n) (Fin n) ℂ := (MvPolynomial.eval x).mapMatrix Mpoly
      have hMx_det : Mx.det ≠ 0 := by rwa [← RingHom.map_det (MvPolynomial.eval x) Mpoly]
      let uMx : GL (Fin n) ℂ := Matrix.nonsingInvUnit Mx (isUnit_iff_ne_zero.mpr hMx_det)
      let Wx : Matrix (Fin n) (Fin n) ℂ := (MvPolynomial.eval x).mapMatrix Wpoly
      have hWx_comm : J * Wx - Wx * J = κ • (J * J) := by
        dsimp only [Wx]; rw [hW_eval]
        have hBcomm : B (fun l ↦ x (Sum.inr l)) * J = J * B (fun l ↦ x (Sum.inr l)) :=
          (mem_twistedSylvesterKer_iff.mp (b.equivFun.symm _).2).trans (one_smul _ _)
        rw [Matrix.mul_add, Matrix.add_mul, ← sub_add_sub_comm, hW₀, hBcomm, sub_self, add_zero]
      have hJac_apply (v : σ → ℂ) (p : Fin 2 × Fin n × Fin n) :
          (ratJacobiMatrixAt Pmap Dmap x *ᵥ v) p =
            let δM : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ v (Sum.inl (i, j))
            let H : Matrix (Fin n) (Fin n) ℂ := uMx.inv * δM
            let δW : Matrix (Fin n) (Fin n) ℂ := B (fun l ↦ v (Sum.inr l))
            if p.1 = 0 then (uMx.val * (H * J - J * H) * uMx.inv) p.2.1 p.2.2
            else (uMx.val * (H * Wx - Wx * H + δW) * uMx.inv) p.2.1 p.2.2 := by
        dsimp only; rw [Matrix.mulVec, dotProduct]
        have hδM_sum : (Matrix.of fun i j ↦ v (Sum.inl (i, j))) =
            ∑ s : σ, v s • (MvPolynomial.eval x).mapMatrix (Mpoly.map (MvPolynomial.pderiv s)) := by
          ext i j
          simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Mpoly, smul_eq_mul]
          rw [Finset.sum_eq_single (Sum.inl (i, j))] <;> simp +contextual
        have hδW_sum : B (fun l ↦ v (Sum.inr l)) =
            ∑ s : σ, v s • (MvPolynomial.eval x).mapMatrix (Wpoly.map (MvPolynomial.pderiv s)) := by
          rw [hB_sum]; ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          have hent (s : σ) :
              (MvPolynomial.eval x).mapMatrix (Wpoly.map (MvPolynomial.pderiv s)) i j =
                ∑ l : Fin c, B (Pi.single l 1) i j * (if Sum.inr l = s then 1 else 0) := by
            dsimp only [Wpoly]
            simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add,
              MvPolynomial.derivation_C, map_sum, Derivation.leibniz, MvPolynomial.pderiv_X,
              smul_eq_mul, mul_zero, add_zero, zero_add, mul_ite, mul_one, Pi.single_apply]
            exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
          simp_rw [hent, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_eq_single (Sum.inr l)] <;> simp +contextual [eq_comm]
        obtain ⟨k, i, j⟩ := p; fin_cases k
        · have hentry (s : σ) := ratJacobiMatrixAt_conj_apply Mpoly (J.map MvPolynomial.C)
            Pmap Dmap (0, i, j) i j (by simp [Pmap]) rfl hxU s
          have hJ_s (s : σ) : (MvPolynomial.eval x).mapMatrix
              ((J.map MvPolynomial.C).map (MvPolynomial.pderiv s)) = 0 := by ext a b'; simp
          have hJ_x : (MvPolynomial.eval x).mapMatrix (J.map MvPolynomial.C) = J :=
            by ext a b'; simp
          dsimp only at hentry ⊢; simp_rw [hJ_s, hJ_x, add_zero] at hentry
          change ∑ s : σ, ratJacobiMatrixAt Pmap Dmap x (0, i, j) s * v s = _
          simp_rw [hentry]; rw [hδM_sum]
          simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.mul_sum, Matrix.sum_mul,
            Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply,
            Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, mul_comm (v _)]
          rw [Finset.sum_sub_distrib]
        · have hentry (s : σ) := ratJacobiMatrixAt_conj_apply Mpoly Wpoly Pmap Dmap
            (1, i, j) i j (by simp [Pmap]) rfl hxU s
          dsimp only at hentry ⊢
          change ∑ s : σ, ratJacobiMatrixAt Pmap Dmap x (1, i, j) s * v s = _
          simp_rw [hentry]; rw [hδM_sum, hδW_sum]
          simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.mul_sum,
            Matrix.sum_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, add_mul, sub_mul, mul_comm (v _)]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcomm_mem (H : Zsub) : H.1 * Wx - Wx * H.1 ∈ Zsub := by
        have hHJ : H.1 * J = J * H.1 := (mem_twistedSylvesterKer_iff.mp H.2).trans (one_smul _ _)
        have hWxJ : Wx * J = J * Wx - κ • (J * J) := by rw [← hWx_comm]; abel
        rw [mem_twistedSylvesterKer_iff, one_smul, Matrix.sub_mul, Matrix.mul_assoc,
          Matrix.mul_assoc, hHJ, hWxJ, ← Matrix.mul_assoc Wx J H.1, hWxJ]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [← Matrix.mul_assoc H.1 J Wx, hHJ, Matrix.mul_assoc J H.1 Wx,
          ← Matrix.mul_assoc H.1 J J, hHJ, Matrix.mul_assoc J H.1 J, hHJ,
          ← Matrix.mul_assoc J J H.1, Matrix.mul_assoc J Wx H.1]; abel
      let cEl (H : Zsub) : Zsub := ⟨H.1 * Wx - Wx * H.1, hcomm_mem H⟩
      let kerMap : Zsub →ₗ[ℂ] LinearMap.ker (ratJacobiMatrixAt Pmap Dmap x).mulVecLin :=
        { toFun := fun H ↦
            ⟨Sum.elim (fun p : Fin n × Fin n ↦ (uMx.val * H.1) p.1 p.2) (-b.equivFun (cEl H)), by
              rw [LinearMap.mem_ker]; change ratJacobiMatrixAt Pmap Dmap x *ᵥ _ = 0
              ext p; rw [hJac_apply, Pi.zero_apply]
              have hδM : (Matrix.of fun i j ↦ (uMx.val * H.1) i j) = uMx.val * H.1 :=
                by ext i j; rfl
              have hH_rec : uMx.inv * (uMx.val * H.1) = H.1 := by
                rw [← Matrix.mul_assoc, uMx.inv_val, Matrix.one_mul]
              have hHJ : H.1 * J = J * H.1 :=
                (mem_twistedSylvesterKer_iff.mp H.2).trans (one_smul _ _)
              have hδW : B (-b.equivFun (cEl H)) = -(cEl H).1 := by
                rw [map_neg]; congr 1; exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)
              dsimp only [Sum.elim_inl, Sum.elim_inr]
              rw [hδM, hH_rec, hδW]; split_ifs <;> simp [cEl, hHJ]⟩
          map_add' := fun H₁ H₂ ↦ Subtype.ext <| funext fun s ↦ by
            rcases s with ⟨i, j⟩ | l
            · simp [Matrix.mul_add]
            · have hadd : cEl (H₁ + H₂) = cEl H₁ + cEl H₂ := Subtype.ext (by
                simp only [cEl, Submodule.coe_add, Matrix.add_mul, Matrix.mul_add]; abel)
              change -(b.equivFun (cEl (H₁ + H₂))) l =
                -(b.equivFun (cEl H₁)) l + -(b.equivFun (cEl H₂)) l
              rw [hadd, map_add, Pi.add_apply, neg_add]
          map_smul' := fun r H ↦ Subtype.ext <| funext fun s ↦ by
            rcases s with ⟨i, j⟩ | l
            · simp
            · have hsub : cEl (r • H) = r • cEl H := Subtype.ext (by
                simp only [cEl, SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
              change -(b.equivFun (cEl (r • H))) l = r * -(b.equivFun (cEl H)) l
              rw [hsub, map_smul, Pi.smul_apply, smul_eq_mul, mul_neg] }
      have hker_inj : Function.Injective kerMap := fun H₁ H₂ heq ↦ Subtype.ext <| by
        have hmat : uMx.val * H₁.1 = uMx.val * H₂.1 :=
          Matrix.ext fun i j ↦ congrArg (fun y ↦ y.1 (Sum.inl (i, j))) heq
        calc H₁.1 = (uMx.inv * uMx.val) * H₁.1 := by rw [uMx.inv_val, Matrix.one_mul]
          _ = (uMx.inv * uMx.val) * H₂.1 := by rw [Matrix.mul_assoc, hmat, Matrix.mul_assoc]
          _ = H₂.1 := by rw [uMx.inv_val, Matrix.one_mul]
      have hker_le := LinearMap.finrank_le_finrank_of_injective hker_inj
      have hrn := LinearMap.finrank_range_add_finrank_ker (ratJacobiMatrixAt Pmap Dmap x).mulVecLin
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, ← sq] at hrn
      have hrank_eq : Module.finrank ℂ (LinearMap.range (ratJacobiMatrixAt Pmap Dmap x).mulVecLin) =
          (ratJacobiMatrixAt Pmap Dmap x).rank := rfl
      omega
    exact (topologicalKrullDim_subspace_mono
      ((MvPolynomial.zariskiClosure ℂ).monotone hsub_rat)).trans
      (topologicalKrullDim_zariskiClosure_image_rat_le hU_open hU_ne Pmap Dmap
        (fun _ hx _ ↦ hx) hrank_le)
  · rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp]
    have hcl : MvPolynomial.zariskiClosure ℂ (∅ : Set (Fin 2 × Fin n × Fin n → ℂ)) =
        ∅ := (closure_affineZariski_eq_zariskiClosure (∅ : Set _)).symm.trans closure_empty
    have hempty :
        IsEmpty (IrreducibleCloseds {y // y ∈ MvPolynomial.zariskiClosure ℂ (∅ : Set _)}) :=
      ⟨fun s ↦ s.2.1.nonempty.elim fun y ↦ by have hy := y.2; rw [hcl] at hy; exact hy⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]; exact bot_le

/-- **Exact Zariski Krull dimension `n ^ 2` in Theorem 1.3 (iii) (`a ≠ 0`)**:
when `a ≠ 0`, `a * d ≠ b * c`, and `Δ = (b + c) ^ 2 - 4 * a * d = 0`,
`ncZeroCoordsAt n {homQuadFreePoly a b c d}` has affine Zariski Krull dimension `n ^ 2`. -/
theorem topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_disc_zero
    {a b c d : ℂ} (ha : a ≠ 0) (had : a * d ≠ b * c)
    (hΔ : (b + c) ^ 2 - 4 * a * d = 0) (n : ℕ) [NeZero n] :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt n {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n))) =
      ((n ^ 2 : ℕ) : WithBot ℕ∞) := by
  let _ := affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n)
  refine le_antisymm ?_ ?_
  · rw [← image_discZeroCoordEquiv_commutatorSqCoords ha had hΔ n,
      topologicalKrullDim_affineZariski_image_linearEquiv]
    have hκ : -2 * a / (b - c) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) ha) (sub_ne_zero.mpr (discZero_b_ne_c had hΔ))
    exact (topologicalKrullDim_iUnion_le_zariskiClosure
      (commutatorSqCoords_subset_iUnion_nilpStratum hκ)).trans
      (iSup_le fun α ↦ topologicalKrullDim_zariskiClosure_nilpStratum_le α)
  · exact (le_topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_disc_zero ha hΔ n).trans
      (topologicalKrullDim_subspace_mono fun _ hz ↦ (mem_commZeroCoordsAt_iff.mp hz).1)

/-- **Exact Zariski Krull dimension `n ^ 2` in Theorem 1.3 (iii) (`a ≠ 0`,
commutative locus)**: when `a ≠ 0`, `a * d ≠ b * c`, and `Δ = (b + c) ^ 2 - 4 * a * d = 0`,
`commZeroCoordsAt n {homQuadFreePoly a b c d}` has affine Zariski Krull dimension `n ^ 2`. -/
theorem topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_disc_zero
    {a b c d : ℂ} (ha : a ≠ 0) (had : a * d ≠ b * c)
    (hΔ : (b + c) ^ 2 - 4 * a * d = 0) (n : ℕ) [NeZero n] :
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt n {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n))) =
      ((n ^ 2 : ℕ) : WithBot ℕ∞) := by
  let _ := affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n)
  refine le_antisymm ?_ ?_
  · rw [← topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_disc_zero ha had hΔ n]
    exact topologicalKrullDim_subspace_mono fun _ hz ↦ (mem_commZeroCoordsAt_iff.mp hz).1
  · exact le_topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_disc_zero ha hΔ n

/-! ### Swap reduction `(X, Y) ↔ (Y, X)` and combined `a ≠ 0 ∨ d ≠ 0` theorems -/

/-- `ℂ`-linear equivalence on `Fin 2 × Fin n × Fin n → ℂ` swapping the two matrix coordinates
`(X, Y) ↦ (Y, X)`. -/
@[expose]
def swapPairEquiv (n : ℕ) : (Fin 2 × Fin n × Fin n → ℂ) ≃ₗ[ℂ] (Fin 2 × Fin n × Fin n → ℂ) where
  toFun z p := if p.1 = 0 then z (1, p.2.1, p.2.2) else z (0, p.2.1, p.2.2)
  invFun w p := if p.1 = 0 then w (1, p.2.1, p.2.2) else w (0, p.2.1, p.2.2)
  left_inv z := by funext ⟨k, i, j⟩; fin_cases k <;> rfl
  right_inv w := by funext ⟨k, i, j⟩; fin_cases k <;> rfl
  map_add' z₁ z₂ := by funext ⟨k, i, j⟩; fin_cases k <;> rfl
  map_smul' r z := by funext ⟨k, i, j⟩; fin_cases k <;> rfl

/-- Definitional expansion of `swapPairEquiv`. -/
theorem swapPairEquiv_def (n : ℕ) (z : Fin 2 × Fin n × Fin n → ℂ) : swapPairEquiv n z =
    fun p ↦ if p.1 = 0 then z (1, p.2.1, p.2.2) else z (0, p.2.1, p.2.2) := rfl

@[simp, grind =]
theorem swapPairEquiv_apply_zero (n : ℕ) (z : Fin 2 × Fin n × Fin n → ℂ) (i j : Fin n) :
    swapPairEquiv n z (0, i, j) = z (1, i, j) := rfl

@[simp, grind =]
theorem swapPairEquiv_apply_one (n : ℕ) (z : Fin 2 × Fin n × Fin n → ℂ) (i j : Fin n) :
    swapPairEquiv n z (1, i, j) = z (0, i, j) := rfl

private lemma swapPairEquiv_mem_ncZeroCoordsAt_iff (a b c d : ℂ) (n : ℕ) [NeZero n]
    (z : Fin 2 × Fin n × Fin n → ℂ) :
    swapPairEquiv n z ∈ ncZeroCoordsAt n {homQuadFreePoly d c b a} ↔
      z ∈ ncZeroCoordsAt n {homQuadFreePoly a b c d} := by
  rw [mem_ncZeroCoordsAt_iff, mem_ncZeroCoordsAt_iff]
  simp only [Set.mem_singleton_iff, forall_eq, lift_homQuadFreePoly]
  let X : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (0, i, j)
  let Y : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (1, i, j)
  have h0 : (Matrix.of fun i j : Fin n ↦ swapPairEquiv n z (0, i, j)) = Y := by ext i j; rfl
  have h1 : (Matrix.of fun i j : Fin n ↦ swapPairEquiv n z (1, i, j)) = X := by ext i j; rfl
  rw [h0, h1, show d • (Y * Y) + c • (Y * X) + b • (X * Y) + a • (X * X) =
    a • (X * X) + b • (X * Y) + c • (Y * X) + d • (Y * Y) by abel]

/-- `swapPairEquiv n` maps `ncZeroCoordsAt n {homQuadFreePoly a b c d}` onto
`ncZeroCoordsAt n {homQuadFreePoly d c b a}`. -/
theorem image_swapPairEquiv_ncZeroCoordsAt_homQuadFreePoly (a b c d : ℂ) (n : ℕ) [NeZero n] :
    swapPairEquiv n '' ncZeroCoordsAt n {homQuadFreePoly a b c d} =
      ncZeroCoordsAt n {homQuadFreePoly d c b a} :=
  linearEquiv_image_eq_of_iff (swapPairEquiv n) (swapPairEquiv_mem_ncZeroCoordsAt_iff a b c d n)

/-- `swapPairEquiv n` maps `commZeroCoordsAt n {homQuadFreePoly a b c d}` onto
`commZeroCoordsAt n {homQuadFreePoly d c b a}`. -/
theorem image_swapPairEquiv_commZeroCoordsAt_homQuadFreePoly (a b c d : ℂ) (n : ℕ) [NeZero n] :
    swapPairEquiv n '' commZeroCoordsAt n {homQuadFreePoly a b c d} =
      commZeroCoordsAt n {homQuadFreePoly d c b a} := by
  refine linearEquiv_image_eq_of_iff (swapPairEquiv n) fun z ↦ ?_
  rw [mem_commZeroCoordsAt_iff, mem_commZeroCoordsAt_iff]
  refine and_congr (swapPairEquiv_mem_ncZeroCoordsAt_iff a b c d n z) ?_
  let X : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (0, i, j)
  let Y : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (1, i, j)
  have h0 : (Matrix.of fun i j : Fin n ↦ swapPairEquiv n z (0, i, j)) = Y := by ext i j; rfl
  have h1 : (Matrix.of fun i j : Fin n ↦ swapPairEquiv n z (1, i, j)) = X := by ext i j; rfl
  refine ⟨fun hcomm r s ↦ ?_, fun hcomm r s ↦ ?_⟩
  · have h01 : Commute Y X := by have h := hcomm 0 1; rwa [h0, h1] at h
    fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    all_goals first | exact Commute.refl _ | exact h01 | exact h01.symm
  · fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h0, h1]
    all_goals first | exact Commute.refl _ | exact hcomm 0 1 | exact (hcomm 0 1).symm

/-- **Exact Zariski Krull dimension `n ^ 2` in Theorem 1.3 (iii) (`a ≠ 0 ∨ d ≠ 0`)**:
when `a ≠ 0 ∨ d ≠ 0`, `a * d ≠ b * c`, and `Δ = (b + c) ^ 2 - 4 * a * d = 0`,
`ncZeroCoordsAt n {homQuadFreePoly a b c d}` has affine Zariski Krull dimension `n ^ 2`. -/
theorem topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_disc_zero_of_ne_zero
    {a b c d : ℂ} (ha_or_hd : a ≠ 0 ∨ d ≠ 0) (had : a * d ≠ b * c)
    (hΔ : (b + c) ^ 2 - 4 * a * d = 0) (n : ℕ) [NeZero n] :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt n {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n))) =
      ((n ^ 2 : ℕ) : WithBot ℕ∞) := by
  rcases ha_or_hd with ha | hd
  · exact topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_disc_zero ha had hΔ n
  · rw [← image_swapPairEquiv_ncZeroCoordsAt_homQuadFreePoly d c b a n,
      topologicalKrullDim_affineZariski_image_linearEquiv]
    exact topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_disc_zero
      hd (fun h ↦ had (by linear_combination h)) (by linear_combination hΔ) n

/-- **Exact Zariski Krull dimension `n ^ 2` in Theorem 1.3 (iii) (`a ≠ 0 ∨ d ≠ 0`,
commutative locus)**: when `a ≠ 0 ∨ d ≠ 0`, `a * d ≠ b * c`, and
`Δ = (b + c) ^ 2 - 4 * a * d = 0`, `commZeroCoordsAt n {homQuadFreePoly a b c d}` has affine
Zariski Krull dimension `n ^ 2`. -/
theorem topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_disc_zero_of_ne_zero
    {a b c d : ℂ} (ha_or_hd : a ≠ 0 ∨ d ≠ 0) (had : a * d ≠ b * c)
    (hΔ : (b + c) ^ 2 - 4 * a * d = 0) (n : ℕ) [NeZero n] :
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt n {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n))) =
      ((n ^ 2 : ℕ) : WithBot ℕ∞) := by
  rcases ha_or_hd with ha | hd
  · exact topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_disc_zero ha had hΔ n
  · rw [← image_swapPairEquiv_commZeroCoordsAt_homQuadFreePoly d c b a n,
      topologicalKrullDim_affineZariski_image_linearEquiv]
    exact topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_disc_zero
      hd (fun h ↦ had (by linear_combination h)) (by linear_combination hΔ) n

end DiscZeroDimension

attribute [nolint defsWithUnderscore] discZeroCoordEquiv swapPairEquiv

end Papers.arxiv_2610_33425
