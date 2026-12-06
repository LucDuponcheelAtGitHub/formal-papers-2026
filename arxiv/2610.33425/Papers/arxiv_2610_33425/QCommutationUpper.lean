module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2610_33425.Errata
public import Papers.arxiv_2610_33425.JordanSkeleton
public import Papers.arxiv_2610_33425.NCManifolds

import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Papers.arxiv_2610_33425.RationalMapDim
import Papers.arxiv_2610_33425.SequenceInequalities
import Papers.arxiv_2610_33425.SylvesterBlocks

/-!
# Orbit-Stratum Covering and Zariski Dimension Upper Bounds for `q`-Commuting Matrices

This module proves the finite orbit-stratum covering theorems, combinatorial dimension
inequalities, and Zariski Krull dimension upper bounds for the noncommutative `q`-commuting matrix
variety `ncZeroCoordsAt d {qCommutatorPoly q}` under standard Lean axioms, corresponding to
Section 4 (`lines 281–425`) of Jiachen Lu, *Noncommutative algebraic sets are not generically nc
manifolds* (`arXiv:2610.33425v1`):

* `NonemptyOrbitStratum` and `PrimitiveRootOrbitStratum`: combinatorial Jordan-orbit strata with
  nonempty orbits and modular chain-exponent bounds when `q^n = 1`.
* `ncZeroCoordsAt_qCommutatorPoly_subset_iUnion_stratum` and
  `ncZeroCoordsAt_qCommutatorPoly_subset_iUnion_primitiveRootStratum`: finite rational-map
  covering of `ncZeroCoordsAt d {qCommutatorPoly q}` by orbit strata.
* `stratum_dim_bound_of_isPrimitiveRoot` and `stratum_dim_bound_of_not_isRootOfUnity`: the
  combinatorial stratum inequalities `m + dim(q-commutant) ≤ dim(commutant) + ⌊d / n⌋` and
  `m + dim(q-commutant) ≤ dim(commutant)`.
* `ncZeroCoordsAt_qCommutatorPoly_dim_le_of_isPrimitiveRoot` and
  `ncZeroCoordsAt_qCommutatorPoly_dim_le_of_not_isRootOfUnity`: the resulting Zariski Krull
  dimension upper bounds `d^2 + ⌊d / n⌋` and `d^2`.
* `zeroFirstSubmodule`, `zeroFirstSubmodule_finrank`,
  `zeroFirstSubmodule_subset_ncZeroCoordsAt`, and `zeroFirstSubmodule_subset_commZeroCoordsAt`:
  the `d^2`-dimensional linear subspace `{(0, Y) | Y ∈ M_d(ℂ)}` contained in both zero loci.
-/

public section

open AlgebraicGeometry Finset Matrix MvPolynomial Order Set TopologicalSpace Topology

namespace Papers.arxiv_2610_33425

/-! ### 1. Orbit-Stratum Covering and Combinatorial Dimension Bounds -/

section OrbitCover

/-- Combinatorial Jordan-orbit strata in which every orbit index `i : Fin S.m` has at least one
assigned Jordan block. -/
abbrev NonemptyOrbitStratum (d : ℕ) : Type :=
  {S : JordanOrbitStratum d // ∀ i : Fin S.m, ∃ a s, S.tag a = some (i, s)}

/-- Orbit strata whose chain exponents are bounded strictly below `n` (used when `q^n = 1`). -/
abbrev PrimitiveRootOrbitStratum (d n : ℕ) : Type :=
  {S : NonemptyOrbitStratum d // ∀ a i s, S.1.tag a = some (i, s) → (s : ℕ) < n}

private lemma det_ne_zero_of_mul_eq_one {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) (h : A * B = 1) : A.det ≠ 0 := by
  intro h0; have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact one_ne_zero h1.symm

private lemma mat_inv_eq_of_mul_eq_one {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) (hAB : A * B = 1) : A⁻¹ = B := by
  have hdet := isUnit_iff_ne_zero.mpr (det_ne_zero_of_mul_eq_one A B hAB)
  calc A⁻¹ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
    _ = B := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

/-- Every point `z ∈ ncZeroCoordsAt d {qCommutatorPoly q}` (`q ≠ 0`, `[NeZero d]`) lies in the
image of `stratumOpenDomain q S.1` under the rational parametrization of some
`S : NonemptyOrbitStratum d`. -/
theorem ncZeroCoordsAt_qCommutatorPoly_subset_iUnion_stratum {d : ℕ} [NeZero d]
    {q : ℂ} (hq : q ≠ 0) :
    ncZeroCoordsAt d {qCommutatorPoly q} ⊆
      ⋃ S : NonemptyOrbitStratum d,
        (fun x idx ↦ MvPolynomial.aeval x (stratumRatNum hq S.1 idx) /
          MvPolynomial.aeval x (stratumRatDen q S.1 idx)) '' stratumOpenDomain q S.1 := by
  intro z hz
  let XY := (matPairEquivFun ℂ d).symm z
  have hqcomm : XY.1 * XY.2 - q • (XY.2 * XY.1) = 0 := by
    have hz0 := (mem_ncZeroCoordsAt_iff.mp hz) (qCommutatorPoly q) (Set.mem_singleton _)
    rw [lift_qCommutatorPoly] at hz0
    convert hz0 using 1; ext i j
    simp [XY, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply]
  obtain ⟨p, r, μ, hsum, hr_pos, uP, hPY⟩ := Matrix.exists_isSimilar_jordanNormalMatrix XY.2
  have hp : p ≤ d := by
    calc p = ∑ _a : Fin p, 1 := by simp
      _ ≤ ∑ a : Fin p, r a := Finset.sum_le_sum fun a _ ↦ hr_pos a
      _ = d := hsum
  let P₀ : Matrix (Fin d) (Fin d) ℂ := (uP : Matrix (Fin d) (Fin d) ℂ)
  let P₀_inv : Matrix (Fin d) (Fin d) ℂ :=
    ((uP⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ)
  have hP_mul_inv : P₀ * P₀_inv = 1 := by exact_mod_cast Units.mul_inv uP
  have hinv_mul_P : P₀_inv * P₀ = 1 := by exact_mod_cast Units.inv_mul uP
  have hinv_eq : P₀⁻¹ = P₀_inv := mat_inv_eq_of_mul_eq_one P₀ P₀_inv hP_mul_inv
  let J₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.jordanNormalMatrix r μ hsum
  have hPY' : P₀ * XY.2 * P₀_inv = J₀ := by
    simpa [P₀, P₀_inv, J₀] using hPY
  have hY_eq : XY.2 = P₀⁻¹ * J₀ * P₀ := by
    rw [hinv_eq]
    calc XY.2 = (P₀_inv * P₀) * XY.2 * (P₀_inv * P₀) := by
          rw [hinv_mul_P, Matrix.one_mul, Matrix.mul_one]
      _ = P₀_inv * (P₀ * XY.2 * P₀_inv) * P₀ := by simp only [Matrix.mul_assoc]
      _ = P₀_inv * J₀ * P₀ := by rw [hPY']
  obtain ⟨S, lam₀, hS_ne, hlam₀, hJ_tag⟩ := exists_orbitTag_of_eig hp r hr_pos hsum hq μ
  let Q₀ : Matrix (Fin d) (Fin d) ℂ := P₀ * XY.1 * P₀⁻¹
  have hQ₀_mem : Q₀ ∈ twistedSylvesterKer q J₀ J₀ := by
    rw [mem_twistedSylvesterKer_iff]
    have hXY : XY.1 * XY.2 = q • (XY.2 * XY.1) := sub_eq_zero.mp hqcomm
    have hPP : P₀ * P₀⁻¹ = 1 := by rw [hinv_eq]; exact hP_mul_inv
    have hYP : XY.2 * P₀⁻¹ = P₀⁻¹ * J₀ := by
      rw [hY_eq, Matrix.mul_assoc (P₀⁻¹ * J₀) P₀ P₀⁻¹, hPP, Matrix.mul_one]
    have hPY2 : P₀ * XY.2 = J₀ * P₀ := by
      rw [hY_eq, ← Matrix.mul_assoc P₀ (P₀⁻¹ * J₀), ← Matrix.mul_assoc P₀ P₀⁻¹,
        hPP, Matrix.one_mul]
    calc Q₀ * J₀ = P₀ * (XY.1 * XY.2) * P₀⁻¹ := by simp [Q₀, Matrix.mul_assoc, hYP]
      _ = q • ((P₀ * XY.2) * XY.1 * P₀⁻¹) := by rw [hXY]; simp [Matrix.mul_assoc]
      _ = q • (J₀ * Q₀) := by rw [hPY2]; simp [Q₀, Matrix.mul_assoc]
  dsimp only [J₀] at hQ₀_mem; rw [← hJ_tag] at hQ₀_mem
  obtain ⟨w₀, hw₀⟩ := (stratumQMat_mem_and_surj hq S hlam₀).2 Q₀
    (mem_twistedSylvesterKer_iff.mp hQ₀_mem)
  let x₀ : stratumParamVar q S → ℂ :=
    Sum.elim (fun ij ↦ P₀⁻¹ ij.1 ij.2) (Sum.elim lam₀ w₀)
  have hP_eq : (Matrix.of fun i j ↦ x₀ (Sum.inl (i, j))) = P₀⁻¹ := by ext i j; rfl
  have hx₀ : x₀ ∈ stratumOpenDomain q S :=
    ⟨by rw [hP_eq, hinv_eq]; exact det_ne_zero_of_mul_eq_one P₀_inv P₀ hinv_mul_P, hlam₀⟩
  refine Set.mem_iUnion.mpr ⟨⟨S, hS_ne⟩, ⟨x₀, hx₀, ?_⟩⟩
  have hev := (eval_stratumRat_eq hq S hx₀).2
  dsimp only [x₀] at hev
  simp only [Sum.elim_inl, Sum.elim_inr] at hev
  have hmat : (Matrix.of fun i j ↦ P₀⁻¹ i j) = P₀⁻¹ := by ext i j; rfl
  rw [hmat, hw₀, hJ_tag] at hev
  have hinv_inv : (P₀⁻¹)⁻¹ = P₀ := by
    rw [hinv_eq]; exact mat_inv_eq_of_mul_eq_one P₀_inv P₀ hinv_mul_P
  have hX_rec : P₀⁻¹ * Q₀ * P₀ = XY.1 := by
    have hinvP : P₀⁻¹ * P₀ = 1 := by rw [hinv_eq]; exact hinv_mul_P
    simp [Q₀, Matrix.mul_assoc, hinvP]
  refine hev.trans ?_
  rw [hinv_inv, hX_rec, ← hY_eq]; exact (matPairEquivFun ℂ d).apply_symm_apply z

private lemma pow_eq_pow_iff_modEq_of_isPrimitiveRoot {q : ℂ} {n : ℕ}
    (hq : IsPrimitiveRoot q n) (hn : 0 < n) (a b : ℕ) :
    q ^ a = q ^ b ↔ a % n = b % n := by
  have hq0 : q ≠ 0 := hq.ne_zero hn.ne'
  suffices h : ∀ u v : ℕ, u ≤ v → (q ^ u = q ^ v ↔ u % n = v % n) by
    rcases le_total a b with hab | hba
    · exact h a b hab
    · exact (eq_comm.trans (h b a hba)).trans eq_comm
  intro u v huv
  have hsub : q ^ v = q ^ u * q ^ (v - u) := by rw [← pow_add]; congr 1; omega
  rw [hsub]; constructor
  · intro heq
    obtain ⟨k, hk⟩ := (hq.pow_eq_one_iff_dvd (v - u)).mp
      (mul_left_cancel₀ (pow_ne_zero u hq0) (by rw [mul_one]; exact heq.symm))
    have hv : v = u + n * k := by omega
    rw [hv, Nat.add_mul_mod_self_left]
  · intro hmod
    have hu_div := Nat.div_add_mod u n; have hv_div := Nat.div_add_mod v n
    obtain ⟨k, hk⟩ : n ∣ v - u := ⟨v / n - u / n, by rw [Nat.mul_sub]; omega⟩
    rw [hk, pow_mul, hq.pow_eq_one, one_pow, mul_one]

/-- When `IsPrimitiveRoot q n` (`0 < n`), every point in `ncZeroCoordsAt d {qCommutatorPoly q}`
is covered by an orbit stratum whose chain exponents are strictly less than `n`. -/
theorem ncZeroCoordsAt_qCommutatorPoly_subset_iUnion_primitiveRootStratum {d n : ℕ} [NeZero d]
    {q : ℂ} (hq : IsPrimitiveRoot q n) (hn : 0 < n) :
    ncZeroCoordsAt d {qCommutatorPoly q} ⊆
      ⋃ S : PrimitiveRootOrbitStratum d n,
        (fun x idx ↦ MvPolynomial.aeval x (stratumRatNum (hq.ne_zero hn.ne') S.1.1 idx) /
          MvPolynomial.aeval x (stratumRatDen q S.1.1 idx)) '' stratumOpenDomain q S.1.1 := by
  have hq0 : q ≠ 0 := hq.ne_zero hn.ne'
  intro z hz
  obtain ⟨S, x₀, hx₀, hzx⟩ := Set.mem_iUnion.mp
    (ncZeroCoordsAt_qCommutatorPoly_subset_iUnion_stratum (d := d) hq0 hz)
  by_cases hpn : S.1.p ≤ n
  · refine Set.mem_iUnion.mpr ⟨⟨S, fun a i s hs ↦ lt_of_lt_of_le s.isLt hpn⟩, ⟨x₀, hx₀, hzx⟩⟩
  · push Not at hpn
    let tag' : Fin S.1.p → Option (Fin S.1.m × Fin S.1.p) := fun a ↦
      S.1.tag a |>.map fun ⟨i, s⟩ ↦ (i, ⟨(s : ℕ) % n, (Nat.mod_lt _ hn).trans hpn⟩)
    let S' : JordanOrbitStratum d :=
      ⟨S.1.p, S.1.hp, S.1.r, S.1.hr_pos, S.1.hsum, S.1.m, S.1.hm, tag'⟩
    have hS'_ne : ∀ i : Fin S'.m, ∃ a s, S'.tag a = some (i, s) := by
      intro i; obtain ⟨a, s, ha⟩ := S.2 i
      exact ⟨a, ⟨(s : ℕ) % n, (Nat.mod_lt _ hn).trans hpn⟩, by simp [S', tag', ha]⟩
    have hS'_lt : ∀ a i s, S'.tag a = some (i, s) → (s : ℕ) < n := by
      intro a i s ha
      obtain ⟨⟨i', s'⟩, _, hpair⟩ := Option.map_eq_some_iff.mp ha
      cases hpair
      exact Nat.mod_lt _ hn
    let lam₀ : Fin S'.m → ℂ := fun i ↦ x₀ (Sum.inr (Sum.inl i))
    have hlam₀ : lam₀ ∈ stratumGenericDomain q S' := by
      refine ⟨hx₀.2.1, ?_, ?_⟩
      · intro a b i₁ s₁ i₂ s₂ ha hb hne heq
        dsimp only [S', tag'] at ha hb
        rcases hta : S.1.tag a with _ | ⟨i₁', s₁'⟩ <;>
          rcases htb : S.1.tag b with _ | ⟨i₂', s₂'⟩ <;>
          simp only [hta, htb, Option.map_none, Option.map_some, reduceCtorEq,
            Option.some.injEq, Prod.mk.injEq] at ha hb
        rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
        rw [(pow_eq_pow_iff_modEq_of_isPrimitiveRoot hq hn _ _).mpr (Nat.mod_mod _ _),
          (pow_eq_pow_iff_modEq_of_isPrimitiveRoot hq hn _ _).mpr (Nat.mod_mod _ _)] at heq
        exact hx₀.2.2.1 a b i₁' s₁' i₂' s₂' hta htb
          (fun hp ↦ by cases hp; exact hne rfl) heq
      · intro a b i₁ s₁ i₂ s₂ ha hb hne heq
        dsimp only [S', tag'] at ha hb
        rcases hta : S.1.tag a with _ | ⟨i₁', s₁'⟩ <;>
          rcases htb : S.1.tag b with _ | ⟨i₂', s₂'⟩ <;>
          simp only [hta, htb, Option.map_none, Option.map_some, reduceCtorEq,
            Option.some.injEq, Prod.mk.injEq] at ha hb
        rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
        rw [(pow_eq_pow_iff_modEq_of_isPrimitiveRoot hq hn _ _).mpr (Nat.mod_mod _ _),
          (pow_eq_pow_iff_modEq_of_isPrimitiveRoot hq hn _ _).mpr (Nat.mod_add_mod _ _ _)] at heq
        exact hx₀.2.2.2 a b i₁' s₁' i₂' s₂' hta htb hne heq
    have heig_eq : eigOfTag q S'.tag lam₀ = eigOfTag q S.1.tag lam₀ := by
      ext a
      rcases hta : S.1.tag a with _ | ⟨i, s⟩
      · have hta' : S'.tag a = none := by simp [S', tag', hta]
        rw [eigOfTag_none q S'.tag lam₀ hta', eigOfTag_none q S.1.tag lam₀ hta]
      · have hta' : S'.tag a = some (i, ⟨(s : ℕ) % n, (Nat.mod_lt _ hn).trans hpn⟩) := by
          simp [S', tag', hta]
        rw [eigOfTag_some q S'.tag lam₀ hta', eigOfTag_some q S.1.tag lam₀ hta]
        dsimp only
        rw [(pow_eq_pow_iff_modEq_of_isPrimitiveRoot hq hn _ _).mpr (Nat.mod_mod _ _)]
    let P₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ x₀ (Sum.inl (i, j))
    let J₀ : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.jordanNormalMatrix S.1.r (eigOfTag q S.1.tag lam₀) S.1.hsum
    let Q₀ : Matrix (Fin d) (Fin d) ℂ :=
      stratumQMat hq0 S.1 (fun u ↦ x₀ (Sum.inr (Sum.inr u)))
    have hQ₀_mem : Q₀ ∈ twistedSylvesterKer q J₀ J₀ :=
      mem_twistedSylvesterKer_iff.mpr ((stratumQMat_mem_and_surj hq0 S.1 hx₀.2).1 _)
    have hJ_eq : Matrix.jordanNormalMatrix S'.r (eigOfTag q S'.tag lam₀) S'.hsum = J₀ := by
      dsimp only [J₀, S']; rw [heig_eq]
    rw [← hJ_eq] at hQ₀_mem
    obtain ⟨w₀', hw₀'⟩ := (stratumQMat_mem_and_surj hq0 S' hlam₀).2 Q₀
      (mem_twistedSylvesterKer_iff.mp hQ₀_mem)
    let x₀' : stratumParamVar q S' → ℂ := Sum.elim (fun ij ↦ P₀ ij.1 ij.2) (Sum.elim lam₀ w₀')
    have hx₀' : x₀' ∈ stratumOpenDomain q S' := ⟨hx₀.1, hlam₀⟩
    refine Set.mem_iUnion.mpr ⟨⟨⟨S', hS'_ne⟩, hS'_lt⟩, ⟨x₀', hx₀', ?_⟩⟩
    have hev1 := (eval_stratumRat_eq hq0 S.1 hx₀).2
    have hev2 := (eval_stratumRat_eq hq0 S' hx₀').2
    dsimp only [x₀'] at hev2
    simp only [Sum.elim_inl, Sum.elim_inr] at hev2
    have hmat2 : (Matrix.of fun i j ↦ P₀ i j) = P₀ := by ext i j; rfl
    rw [hmat2, hw₀', hJ_eq] at hev2
    exact hev2.trans (hev1.symm.trans hzx)

private lemma stratumCommDim_eq_sum_blocks {d : ℕ} (S : JordanOrbitStratum d) :
    stratumCommDim S =
      (∑ a ∈ Finset.univ.filter fun a ↦ S.tag a = none,
        ∑ b ∈ Finset.univ.filter fun a ↦ S.tag a = none, min (S.r a) (S.r b)) +
      ∑ i : Fin S.m, ∑ s : Fin S.p,
        ∑ a ∈ Finset.univ.filter fun a ↦ S.tag a = some (i, s),
          ∑ b ∈ Finset.univ.filter fun a ↦ S.tag a = some (i, s), min (S.r a) (S.r b) := by
  classical
  rw [stratumCommDim_def]
  simp only [← Finset.sum_filter]
  have hcomm_iff : ∀ a b : Fin S.p, isCommBlockPair S a b ↔ S.tag a = S.tag b := fun _ _ ↦ Iff.rfl
  have hsplit : ∀ a : Fin S.p,
      (∑ b ∈ Finset.univ.filter (fun b ↦ isCommBlockPair S a b), min (S.r a) (S.r b)) =
        (if S.tag a = none then
          ∑ b ∈ Finset.univ.filter (fun b ↦ S.tag b = none), min (S.r a) (S.r b) else 0) +
        ∑ i : Fin S.m, ∑ s : Fin S.p,
          if S.tag a = some (i, s) then
            ∑ b ∈ Finset.univ.filter (fun b ↦ S.tag b = some (i, s)), min (S.r a) (S.r b)
          else 0 := by
    intro a; rcases ha : S.tag a with _ | ⟨i₀, s₀⟩
    · have hfilt : Finset.univ.filter (fun b ↦ isCommBlockPair S a b) =
          Finset.univ.filter (fun b ↦ S.tag b = none) := by
        ext b; simp [hcomm_iff, ha, eq_comm]
      rw [hfilt]; simp
    · have hfilt : Finset.univ.filter (fun b ↦ isCommBlockPair S a b) =
          Finset.univ.filter (fun b ↦ S.tag b = some (i₀, s₀)) := by
        ext b; simp [hcomm_iff, ha, eq_comm]
      rw [hfilt]
      simp only [reduceCtorEq, ↓reduceIte, zero_add, Option.some.injEq, Prod.mk.injEq]
      rw [Finset.sum_eq_single i₀ _ (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
        Finset.sum_eq_single s₀ _ (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
      · simp
      · intro s _ hs; simp only [hs.symm, true_and, ↓reduceIte]
      · intro i _ hi
        exact Finset.sum_eq_zero fun s _ ↦ by simp only [hi.symm, false_and, ↓reduceIte]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · simp only [← Finset.sum_filter]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Finset.sum_filter]

private lemma stratumQCommDim_eq_sum_blocks {d : ℕ} (q : ℂ) (S : JordanOrbitStratum d) :
    stratumQCommDim q S =
      (∑ a ∈ Finset.univ.filter fun a ↦ S.tag a = none,
        ∑ b ∈ Finset.univ.filter fun a ↦ S.tag a = none, min (S.r a) (S.r b)) +
      ∑ i : Fin S.m, ∑ s₁ : Fin S.p, ∑ s₂ : Fin S.p,
        if q ^ (s₂ : ℕ) = q ^ ((s₁ : ℕ) + 1) then
          ∑ a ∈ Finset.univ.filter fun a ↦ S.tag a = some (i, s₁),
            ∑ b ∈ Finset.univ.filter fun a ↦ S.tag a = some (i, s₂), min (S.r a) (S.r b)
        else 0 := by
  classical
  rw [stratumQCommDim_def]
  simp only [← Finset.sum_filter]
  have hqcomm_iff : ∀ a b : Fin S.p, isQCommBlockPair q S a b ↔
      (S.tag a = none ∧ S.tag b = none) ∨
        ∃ (i : Fin S.m) (s₁ s₂ : Fin S.p),
          S.tag a = some (i, s₁) ∧ S.tag b = some (i, s₂) ∧ q ^ (s₂ : ℕ) = q ^ ((s₁ : ℕ) + 1) :=
    fun _ _ ↦ Iff.rfl
  have hsplit : ∀ a : Fin S.p,
      (∑ b ∈ Finset.univ.filter (fun b ↦ isQCommBlockPair q S a b), min (S.r a) (S.r b)) =
        (if S.tag a = none then
          ∑ b ∈ Finset.univ.filter (fun b ↦ S.tag b = none), min (S.r a) (S.r b) else 0) +
        ∑ i : Fin S.m, ∑ s₁ : Fin S.p, ∑ s₂ : Fin S.p,
          if S.tag a = some (i, s₁) then
            if q ^ (s₂ : ℕ) = q ^ ((s₁ : ℕ) + 1) then
              ∑ b ∈ Finset.univ.filter (fun b ↦ S.tag b = some (i, s₂)), min (S.r a) (S.r b)
            else 0
          else 0 := by
    intro a; rcases ha : S.tag a with _ | ⟨i₀, s₀⟩
    · have hfilt : Finset.univ.filter (fun b ↦ isQCommBlockPair q S a b) =
          Finset.univ.filter (fun b ↦ S.tag b = none) := by
        ext b; simp [hqcomm_iff, ha, eq_comm]
      rw [hfilt]; simp
    · have hfilt : Finset.univ.filter (fun b ↦ isQCommBlockPair q S a b) =
          Finset.univ.filter (fun b ↦
            ∃ s₂ : Fin S.p, S.tag b = some (i₀, s₂) ∧ q ^ (s₂ : ℕ) = q ^ ((s₀ : ℕ) + 1)) := by
        ext b; simp [hqcomm_iff, ha]
      rw [hfilt]
      simp only [reduceCtorEq, ↓reduceIte, zero_add, Option.some.injEq, Prod.mk.injEq]
      rw [Finset.sum_eq_single i₀ _ (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
        Finset.sum_eq_single s₀ _ (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
      · simp only [and_self, ↓reduceIte, Finset.sum_filter]
        have hrhs :
            (∑ x : Fin S.p,
              if q ^ (x : ℕ) = q ^ ((s₀ : ℕ) + 1) then
                ∑ b : Fin S.p, if S.tag b = some (i₀, x) then min (S.r a) (S.r b) else 0
              else 0) =
            ∑ b : Fin S.p,
              if ∃ s₂ : Fin S.p, S.tag b = some (i₀, s₂) ∧ q ^ (s₂ : ℕ) = q ^ ((s₀ : ℕ) + 1) then
                min (S.r a) (S.r b)
              else 0 := by
          have hpush : ∀ x : Fin S.p,
              (if q ^ (x : ℕ) = q ^ ((s₀ : ℕ) + 1) then
                ∑ b : Fin S.p, if S.tag b = some (i₀, x) then min (S.r a) (S.r b) else 0
              else 0) =
              ∑ b : Fin S.p,
                if S.tag b = some (i₀, x) ∧ q ^ (x : ℕ) = q ^ ((s₀ : ℕ) + 1) then
                  min (S.r a) (S.r b)
                else 0 := by
            intro x; split_ifs with hqx <;> simp [hqx]
          simp_rw [hpush]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rcases S.tag b with _ | ⟨ib, sb⟩
          · simp
          · simp only [Option.some.injEq, Prod.mk.injEq]
            by_cases hib : ib = i₀
            · subst hib; rw [Finset.sum_eq_single sb]
              · simp
              · intro s₂ _ hs₂; simp only [hs₂.symm, true_and, false_and, ↓reduceIte]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            · simp [hib]
        exact hrhs.symm
      · intro s₁ _ hs₁; simp only [hs₁.symm, true_and, ↓reduceIte, Finset.sum_const_zero]
      · intro i _ hi
        exact Finset.sum_eq_zero fun s₁ _ ↦
          Finset.sum_eq_zero fun s₂ _ ↦ by simp only [hi.symm, false_and, ↓reduceIte]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · simp only [← Finset.sum_filter]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.sum_comm]; simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    by_cases hp : q ^ (s₂ : ℕ) = q ^ ((s₁ : ℕ) + 1) <;> simp [hp]

private lemma sum_fin_eq_sum_fin_of_lt {p n : ℕ} (F : Fin p → ℕ) (G : Fin n → ℕ)
    (hF : ∀ s : Fin p, F s ≠ 0 → (s : ℕ) < n)
    (hG : ∀ r : Fin n, G r ≠ 0 → (r : ℕ) < p)
    (hFG : ∀ (s : Fin p) (r : Fin n), (s : ℕ) = r.1 → F s = G r) :
    (∑ s : Fin p, F s) = ∑ r : Fin n, G r :=
  Finset.sum_bij_ne_zero (fun s _ hne ↦ ⟨(s : ℕ), hF s hne⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun r _ hr ↦ ⟨⟨r.1, hG r hr⟩, Finset.mem_univ _,
      fun hf0 ↦ hr (by rw [← hFG ⟨r.1, hG r hr⟩ r rfl]; exact hf0), Fin.ext rfl⟩)
    (fun s _ _ ↦ hFG s _ rfl)

/-- **Cyclic orbit-stratum dimension inequality (Section 4, lines 395–421)**:
when `q` is a primitive `n`-th root of unity (`0 < n`), every
`S : PrimitiveRootOrbitStratum d n` satisfies
`S.1.1.m + stratumQCommDim q S.1.1 ≤ stratumCommDim S.1.1 + d / n`. -/
theorem stratum_dim_bound_of_isPrimitiveRoot {d n : ℕ} {q : ℂ}
    (hq : IsPrimitiveRoot q n) (hn : 0 < n) (S : PrimitiveRootOrbitStratum d n) :
    S.1.1.m + stratumQCommDim q S.1.1 ≤ stratumCommDim S.1.1 + d / n := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let Z : Finset (Fin S.1.1.p) := Finset.univ.filter fun a ↦ S.1.1.tag a = none
  let Bp : Fin S.1.1.m → Fin S.1.1.p → Finset (Fin S.1.1.p) := fun orb exp ↦
    Finset.univ.filter fun a ↦ S.1.1.tag a = some (orb, exp)
  let B : Fin S.1.1.m → Fin n → Finset (Fin S.1.1.p) := fun orb idx ↦
    Finset.univ.filter fun a ↦
      ∃ s : Fin S.1.1.p, S.1.1.tag a = some (orb, s) ∧ (s : ℕ) = idx.1
  have hBp_lt : ∀ (i : Fin S.1.1.m) (s : Fin S.1.1.p), (Bp i s).Nonempty → (s : ℕ) < n :=
    fun i s ⟨a, ha⟩ ↦ S.2 a i s (Finset.mem_filter.mp ha).2
  have hB_lt : ∀ (i : Fin S.1.1.m) (r : Fin n), (B i r).Nonempty → (r : ℕ) < S.1.1.p :=
    fun _ _ ⟨_, ha⟩ ↦ by
      obtain ⟨s, _, hv⟩ := (Finset.mem_filter.mp ha).2
      exact hv ▸ s.isLt
  have hBp_eq : ∀ (i : Fin S.1.1.m) (s : Fin S.1.1.p) (r : Fin n),
      (s : ℕ) = r.1 → Bp i s = B i r := by
    intro i s r hr; ext a; simp only [Bp, B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ht ↦ ⟨s, ht, hr⟩,
      fun ⟨s', ht, hv⟩ ↦ by rw [ht]; congr 2; exact Fin.ext (hv.trans hr.symm)⟩
  have hQ_decomp : stratumQCommDim q S.1.1 =
      (∑ a ∈ Z, ∑ b ∈ Z, min (S.1.1.r a) (S.1.1.r b)) +
        ∑ i : Fin S.1.1.m, ∑ r : Fin n,
          ∑ a ∈ B i r, ∑ b ∈ B i (r + 1), min (S.1.1.r a) (S.1.1.r b) := by
    rw [stratumQCommDim_eq_sum_blocks q S.1.1]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ sum_fin_eq_sum_fin_of_lt _ _
      (fun s₁ hne ↦ by
        obtain ⟨s₂, _, hs₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        split_ifs at hs₂ with hqeq
        · exact hBp_lt i s₁
            (Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hs₂ (by simp [Bp, hemp]))
        · exact False.elim (hs₂ rfl))
      (fun r hr ↦ hB_lt i r (Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hr (by simp [B, hemp])))
      (fun s₁ r₁ hr₁ ↦ ?_)
    have hr₁_next : ((r₁ + 1 : Fin n) : ℕ) = ((s₁ : ℕ) + 1) % n := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hr₁]
    let G : Fin n → ℕ := fun r₂ ↦
      if r₂ = r₁ + 1 then ∑ a ∈ B i r₁, ∑ b ∈ B i r₂, min (S.1.1.r a) (S.1.1.r b) else 0
    refine (sum_fin_eq_sum_fin_of_lt _ G
      (fun s₂ hne ↦ by
        split_ifs at hne with hqeq
        · exact hBp_lt i s₂ (Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
            hne (Finset.sum_eq_zero fun _ _ ↦ by simp [Bp, hemp]))
        · exact False.elim (hne rfl))
      (fun r₂ hr₂ ↦ by
        dsimp only [G] at hr₂
        split_ifs at hr₂ with hr2eq
        · exact hB_lt i r₂ (Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
            hr₂ (Finset.sum_eq_zero fun _ _ ↦ by simp [B, hemp]))
        · exact False.elim (hr₂ rfl))
      (fun s₂ r₂ hr₂ ↦ ?_)).trans (by simp [G])
    dsimp only [G]
    have hiff : q ^ (s₂ : ℕ) = q ^ ((s₁ : ℕ) + 1) ↔ r₂ = r₁ + 1 := by
      rw [pow_eq_pow_iff_modEq_of_isPrimitiveRoot hq hn, Nat.mod_eq_of_lt (hr₂ ▸ r₂.isLt),
        hr₂, ← hr₁_next, Fin.ext_iff]
    split_ifs with h1 h2 h2
    · change (∑ a ∈ Bp i s₁, ∑ b ∈ Bp i s₂, min (S.1.1.r a) (S.1.1.r b)) = _
      rw [hBp_eq i s₁ r₁ hr₁, hBp_eq i s₂ r₂ hr₂]
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · rfl
  have hC_eq : stratumCommDim S.1.1 =
      (∑ a ∈ Z, ∑ b ∈ Z, min (S.1.1.r a) (S.1.1.r b)) +
        ∑ i : Fin S.1.1.m, ∑ r : Fin n,
          ∑ a ∈ B i r, ∑ b ∈ B i r, min (S.1.1.r a) (S.1.1.r b) := by
    rw [stratumCommDim_eq_sum_blocks S.1.1]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ sum_fin_eq_sum_fin_of_lt _ _
      (fun s hne ↦
        hBp_lt i s (Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hne (by simp [Bp, hemp])))
      (fun r hr ↦ hB_lt i r (Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hr (by simp [B, hemp])))
      (fun s r hr ↦ by
        change (∑ a ∈ Bp i s, ∑ b ∈ Bp i s, min (S.1.1.r a) (S.1.1.r b)) = _
        rw [hBp_eq i s r hr])
  let isFull : Fin S.1.1.m → Prop := fun i ↦ ∀ r : Fin n, (B i r).Nonempty
  have horbit_bound : ∀ i : Fin S.1.1.m,
      (if isFull i then 0 else 1) +
        (∑ r : Fin n, ∑ a ∈ B i r, ∑ b ∈ B i (r + 1), min (S.1.1.r a) (S.1.1.r b)) ≤
        ∑ r : Fin n, ∑ a ∈ B i r, ∑ b ∈ B i r, min (S.1.1.r a) (S.1.1.r b) := by
    intro i
    let kSeq : Fin n → ℕ := fun r ↦ (B i r).card
    let eSeq : ∀ r : Fin n, Fin (kSeq r) ≃ B i r := fun r ↦
      (Fintype.equivFinOfCardEq (by simp [kSeq])).symm
    let mSeq : ∀ r : Fin n, Fin (kSeq r) → ℕ := fun r idx ↦ S.1.1.r (eSeq r idx).1
    have hreidx : ∀ r₁ r₂ : Fin n,
        (∑ a ∈ B i r₁, ∑ b ∈ B i r₂, min (S.1.1.r a) (S.1.1.r b)) =
          ∑ u : Fin (kSeq r₁), ∑ v : Fin (kSeq r₂), min (mSeq r₁ u) (mSeq r₂ v) := fun r₁ r₂ ↦ by
      rw [← Finset.sum_coe_sort (B i r₁), ← Equiv.sum_comp (eSeq r₁)]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [← Finset.sum_coe_sort (B i r₂), ← Equiv.sum_comp (eSeq r₂)]
    simp_rw [hreidx]
    by_cases hfull : isFull i
    · simp only [hfull, ↓reduceIte, zero_add]; exact sum_cycle_min_le_sum_self kSeq mSeq
    · simp only [hfull, ↓reduceIte]
      have hempty : ∃ r₀ : Fin n, kSeq r₀ = 0 := by
        dsimp only [isFull] at hfull; push Not at hfull
        obtain ⟨r₀, hr₀⟩ := hfull; exact ⟨r₀, Finset.card_eq_zero.mpr hr₀⟩
      obtain ⟨a₁, s₁, ha₁⟩ := S.1.2 i
      let r₁ : Fin n := ⟨(s₁ : ℕ), S.2 a₁ i s₁ ha₁⟩
      have ha₁B : a₁ ∈ B i r₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, ⟨s₁, ha₁, rfl⟩⟩
      have hpos : ∃ (r : Fin n) (u : Fin (kSeq r)), 0 < mSeq r u :=
        ⟨r₁, (eSeq r₁).symm ⟨a₁, ha₁B⟩, by
          dsimp only [mSeq]; rw [Equiv.apply_symm_apply]; exact S.1.1.hr_pos a₁⟩
      have hdrop := sum_cycle_min_lt_sum_self_of_exists_empty kSeq mSeq hempty hpos; omega
  have hfull_rows : (Finset.univ.filter isFull).card * n ≤ d := by
    have hdisj : ∀ i₁ ∈ Finset.univ.filter isFull, ∀ i₂ ∈ Finset.univ.filter isFull, i₁ ≠ i₂ →
        Disjoint (Finset.biUnion Finset.univ (B i₁)) (Finset.biUnion Finset.univ (B i₂)) := by
      intro i₁ _ i₂ _ hne; rw [Finset.disjoint_left]; intro a ha1 ha2
      obtain ⟨_, _, haB1⟩ := Finset.mem_biUnion.mp ha1
      obtain ⟨_, _, haB2⟩ := Finset.mem_biUnion.mp ha2
      obtain ⟨_, ht1, _⟩ := (Finset.mem_filter.mp haB1).2
      obtain ⟨_, ht2, _⟩ := (Finset.mem_filter.mp haB2).2
      rw [ht1] at ht2; injection ht2 with hpair; exact hne (congrArg Prod.fst hpair)
    calc (Finset.univ.filter isFull).card * n
        = ∑ _ ∈ Finset.univ.filter isFull, n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.filter isFull, ∑ r : Fin n, ∑ a ∈ B i r, S.1.1.r a := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hfi : isFull i := (Finset.mem_filter.mp hi).2
          calc n = ∑ _ : Fin n, 1 := by simp
            _ ≤ ∑ r : Fin n, ∑ a ∈ B i r, S.1.1.r a :=
                Finset.sum_le_sum fun r _ ↦ let ⟨a, ha⟩ := hfi r
                  (S.1.1.hr_pos a).trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha)
      _ = ∑ i ∈ Finset.univ.filter isFull, ∑ a ∈ Finset.biUnion Finset.univ (B i), S.1.1.r a := by
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_biUnion fun r₁ _ r₂ _ hr ↦ ?_).symm
          change Disjoint (B i r₁) (B i r₂); rw [Finset.disjoint_left]; intro a ha1 ha2
          obtain ⟨_, ht1, hv1⟩ := (Finset.mem_filter.mp ha1).2
          obtain ⟨_, ht2, hv2⟩ := (Finset.mem_filter.mp ha2).2
          rw [ht1] at ht2; injection ht2 with hpair; cases hpair
          exact hr (Fin.ext (hv1.symm.trans hv2))
      _ = ∑ a ∈ (Finset.univ.filter isFull).biUnion (fun i ↦ Finset.biUnion Finset.univ (B i)),
            S.1.1.r a := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ a : Fin S.1.1.p, S.1.1.r a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
      _ = d := S.1.1.hsum
  have hfull_le : (Finset.univ.filter isFull).card ≤ d / n :=
    (Nat.le_div_iff_mul_le hn).mpr hfull_rows
  have hm_split : S.1.1.m =
      (Finset.univ.filter isFull).card + ∑ i : Fin S.1.1.m, if isFull i then 0 else 1 := by
    calc S.1.1.m = ∑ _ : Fin S.1.1.m, 1 := by simp
      _ = (Finset.univ.filter isFull).card + ∑ i : Fin S.1.1.m, if isFull i then 0 else 1 := by
          rw [Finset.card_filter, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hQ_decomp, hC_eq]
  have hsum_orb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ horbit_bound i
  rw [Finset.sum_add_distrib] at hsum_orb; omega

/-- **Acyclic orbit-stratum dimension inequality (Section 4, lines 422–425)**:
when `q ≠ 0` is not a root of unity (`∀ k > 0, q ^ k ≠ 1`), every `S : NonemptyOrbitStratum d`
satisfies `S.1.m + stratumQCommDim q S.1 ≤ stratumCommDim S.1`. -/
theorem stratum_dim_bound_of_not_isRootOfUnity {d : ℕ} {q : ℂ} (hq : q ≠ 0)
    (hnru : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (S : NonemptyOrbitStratum d) :
    S.1.m + stratumQCommDim q S.1 ≤ stratumCommDim S.1 := by
  classical
  have hpow_inj : ∀ a b : ℕ, q ^ a = q ^ b ↔ a = b := by
    intro a b; refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hsub : q ^ b = q ^ a * q ^ (b - a) := by rw [← pow_add]; congr 1; omega
      rw [hsub] at heq
      exact False.elim (hnru (b - a) (by omega)
        (mul_left_cancel₀ (pow_ne_zero a hq) (by rw [mul_one]; exact heq.symm)))
    · rfl
    · have hsub : q ^ a = q ^ b * q ^ (a - b) := by rw [← pow_add]; congr 1; omega
      rw [hsub] at heq
      exact False.elim (hnru (a - b) (by omega)
        (mul_left_cancel₀ (pow_ne_zero b hq) (by rw [mul_one]; exact heq)))
  let B : Fin S.1.m → Fin S.1.p → Finset (Fin S.1.p) := fun orb exp ↦
    Finset.univ.filter fun a ↦ S.1.tag a = some (orb, exp)
  have hQ_decomp : stratumQCommDim q S.1 =
      (∑ a ∈ Finset.univ.filter fun a ↦ S.1.tag a = none,
        ∑ b ∈ Finset.univ.filter fun a ↦ S.1.tag a = none, min (S.1.r a) (S.1.r b)) +
      ∑ i : Fin S.1.m, ∑ s : Fin S.1.p,
        if hs : (s : ℕ) + 1 < S.1.p then
          ∑ a ∈ B i s, ∑ b ∈ B i ⟨(s : ℕ) + 1, hs⟩, min (S.1.r a) (S.1.r b)
        else 0 := by
    rw [stratumQCommDim_eq_sum_blocks q S.1]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
    by_cases hs : (s₁ : ℕ) + 1 < S.1.p
    · simp only [hs, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨(s₁ : ℕ) + 1, hs⟩]
      · simp [B]
      · intro s₂ _ hs₂
        have hne : q ^ (s₂ : ℕ) ≠ q ^ ((s₁ : ℕ) + 1) := by
          rw [ne_eq, hpow_inj]; intro hv; exact hs₂ (Fin.ext hv)
        simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · simp only [hs, ↓reduceDIte]; refine Finset.sum_eq_zero fun s₂ _ ↦ ?_
      have hne : q ^ (s₂ : ℕ) ≠ q ^ ((s₁ : ℕ) + 1) := by
        rw [ne_eq, hpow_inj]; intro hv; exact hs (hv ▸ s₂.isLt)
      simp [hne]
  have hC_eq : stratumCommDim S.1 =
      (∑ a ∈ Finset.univ.filter fun a ↦ S.1.tag a = none,
        ∑ b ∈ Finset.univ.filter fun a ↦ S.1.tag a = none, min (S.1.r a) (S.1.r b)) +
      ∑ i : Fin S.1.m, ∑ s : Fin S.1.p,
        ∑ a ∈ B i s, ∑ b ∈ B i s, min (S.1.r a) (S.1.r b) :=
    stratumCommDim_eq_sum_blocks S.1
  have horbit_drop : ∀ i : Fin S.1.m,
      (∑ s : Fin S.1.p,
          if hs : (s : ℕ) + 1 < S.1.p then
            ∑ a ∈ B i s, ∑ b ∈ B i ⟨(s : ℕ) + 1, hs⟩, min (S.1.r a) (S.1.r b)
          else 0) + 1 ≤
        ∑ s : Fin S.1.p, ∑ a ∈ B i s, ∑ b ∈ B i s, min (S.1.r a) (S.1.r b) := by
    intro i
    let kSeq : Fin S.1.p → ℕ := fun s ↦ (B i s).card
    let eSeq : ∀ s : Fin S.1.p, Fin (kSeq s) ≃ B i s := fun s ↦
      (Fintype.equivFinOfCardEq (by simp [kSeq])).symm
    let mSeq : ∀ s : Fin S.1.p, Fin (kSeq s) → ℕ := fun s idx ↦ S.1.r (eSeq s idx).1
    have hreidx : ∀ s₁ s₂ : Fin S.1.p,
        (∑ a ∈ B i s₁, ∑ b ∈ B i s₂, min (S.1.r a) (S.1.r b)) =
          ∑ u : Fin (kSeq s₁), ∑ v : Fin (kSeq s₂), min (mSeq s₁ u) (mSeq s₂ v) := fun s₁ s₂ ↦ by
      rw [← Finset.sum_coe_sort (B i s₁), ← Equiv.sum_comp (eSeq s₁)]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [← Finset.sum_coe_sort (B i s₂), ← Equiv.sum_comp (eSeq s₂)]
    simp_rw [hreidx]
    obtain ⟨a₁, s₁, ha₁⟩ := S.2 i
    have ha₁B : a₁ ∈ B i s₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, ha₁⟩
    exact sum_chain_min_lt_sum_self kSeq mSeq
      ⟨s₁, (eSeq s₁).symm ⟨a₁, ha₁B⟩, by
        dsimp only [mSeq]; rw [Equiv.apply_symm_apply]; exact S.1.hr_pos a₁⟩
  rw [hQ_decomp, hC_eq]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ horbit_drop i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  omega

private lemma topologicalKrullDim_zariskiClosure_empty {σ : Type*} :
    @topologicalKrullDim {y : σ → ℂ // y ∈ MvPolynomial.zariskiClosure ℂ (∅ : Set (σ → ℂ))}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ σ)) = ⊥ := by
  let _ : TopologicalSpace (σ → ℂ) := affineZariskiTopology ℂ σ
  rw [← closure_affineZariski_eq_zariskiClosure, closure_empty]
  have : IsEmpty (IrreducibleCloseds {y : σ → ℂ // y ∈ (∅ : Set (σ → ℂ))}) :=
    ⟨fun s ↦ let ⟨y, _⟩ := s.isIrreducible.nonempty; y.2⟩
  exact Order.krullDim_eq_bot

private lemma topologicalKrullDim_zariskiClosure_stratumImage_le_of_bound {d k : ℕ}
    {q : ℂ} (hq : q ≠ 0) (S : JordanOrbitStratum d)
    (hb : S.m + stratumQCommDim q S ≤ stratumCommDim S + k) :
    @topologicalKrullDim {z // z ∈ MvPolynomial.zariskiClosure ℂ
          ((fun x idx ↦ MvPolynomial.aeval x (stratumRatNum hq S idx) /
            MvPolynomial.aeval x (stratumRatDen q S idx)) '' stratumOpenDomain q S)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) ≤
      ((d ^ 2 + k : ℕ) : WithBot ℕ∞) := by
  by_cases hne : (stratumOpenDomain q S).Nonempty
  · refine (topologicalKrullDim_zariskiClosure_stratumImage_le hq S hne).trans ?_
    exact_mod_cast (by omega : d ^ 2 + S.m + stratumQCommDim q S - stratumCommDim S ≤ d ^ 2 + k)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.image_empty, topologicalKrullDim_zariskiClosure_empty]; exact bot_le

/-- Upper bound on the Zariski Krull dimension of `ncZeroCoordsAt d {qCommutatorPoly q}` when
`q` is a primitive `n`-th root of unity (`0 < n`, including `q = 1, n = 1`). -/
theorem ncZeroCoordsAt_qCommutatorPoly_dim_le_of_isPrimitiveRoot {d n : ℕ} [NeZero d]
    {q : ℂ} (hq : IsPrimitiveRoot q n) (hn : 0 < n) :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d {qCommutatorPoly q}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) ≤
      ((d ^ 2 + d / n : ℕ) : WithBot ℕ∞) :=
  (topologicalKrullDim_iUnion_le_zariskiClosure
    (ncZeroCoordsAt_qCommutatorPoly_subset_iUnion_primitiveRootStratum (d := d) hq hn)).trans
    (iSup_le fun S ↦ topologicalKrullDim_zariskiClosure_stratumImage_le_of_bound
      (hq.ne_zero hn.ne') S.1.1 (stratum_dim_bound_of_isPrimitiveRoot hq hn S))

/-- Upper bound on the Zariski Krull dimension of `ncZeroCoordsAt d {qCommutatorPoly q}` when
`q ≠ 0` is not a root of unity. -/
theorem ncZeroCoordsAt_qCommutatorPoly_dim_le_of_not_isRootOfUnity {d : ℕ} [NeZero d]
    {q : ℂ} (hq : q ≠ 0) (hnru : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d {qCommutatorPoly q}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) ≤
      ((d ^ 2 : ℕ) : WithBot ℕ∞) := by
  have hbound :
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d {qCommutatorPoly q}}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))) ≤
        ((d ^ 2 + 0 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_iUnion_le_zariskiClosure
      (ncZeroCoordsAt_qCommutatorPoly_subset_iUnion_stratum (d := d) hq)).trans
      (iSup_le fun S ↦ topologicalKrullDim_zariskiClosure_stratumImage_le_of_bound hq S.1
        (by rw [add_zero]; exact stratum_dim_bound_of_not_isRootOfUnity hq hnru S))
  rwa [add_zero] at hbound

end OrbitCover

/-! ### 2. Vanishing-First-Coordinate Subspace Lower-Bound Witness -/

section ZeroFirstSubspace

/-- Linear subspace `{(0, Y) | Y ∈ M_d(ℂ)} ⊆ M_d(ℂ)²` of matrix pairs with vanishing first
coordinate. -/
def zeroFirstSubmodule (d : ℕ) : Submodule ℂ (Fin 2 × Fin d × Fin d → ℂ) where
  carrier := {z | ∀ i j : Fin d, z (0, i, j) = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i j := by simp [ha i j, hb i j]
  smul_mem' _ _ ha i j := by simp [ha i j]

/-- Definitional characterization of membership in `zeroFirstSubmodule d`. -/
@[simp, grind =]
theorem mem_zeroFirstSubmodule_iff {d : ℕ} {z : Fin 2 × Fin d × Fin d → ℂ} :
    z ∈ zeroFirstSubmodule d ↔ ∀ i j : Fin d, z (0, i, j) = 0 :=
  Iff.rfl

/-- The `ℂ`-linear dimension of `zeroFirstSubmodule d` is `d ^ 2`. -/
theorem zeroFirstSubmodule_finrank (d : ℕ) :
    Module.finrank ℂ (zeroFirstSubmodule d) = d ^ 2 := by
  let e : zeroFirstSubmodule d ≃ₗ[ℂ] (Fin d × Fin d → ℂ) :=
    { toFun := fun z p ↦ z.1 (1, p.1, p.2)
      invFun := fun f ↦ ⟨fun idx ↦ if idx.1 = 0 then 0 else f idx.2, fun i j ↦ by simp⟩
      left_inv := fun z ↦ by
        ext ⟨r, i, j⟩; fin_cases r
        · exact (z.2 i j).symm
        · rfl
      right_inv := fun f ↦ by ext ⟨i, j⟩; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]

/-- Every pair `(0, Y)` satisfies `0 * Y - q • (Y * 0) = 0`, so `zeroFirstSubmodule d` lies inside
`ncZeroCoordsAt d {qCommutatorPoly q}`. -/
theorem zeroFirstSubmodule_subset_ncZeroCoordsAt {d : ℕ} [NeZero d] (q : ℂ) :
    (zeroFirstSubmodule d : Set (Fin 2 × Fin d × Fin d → ℂ)) ⊆
      ncZeroCoordsAt d {qCommutatorPoly q} := by
  intro z hz; rw [mem_ncZeroCoordsAt_iff]; intro p hp
  rw [Set.mem_singleton_iff.mp hp, lift_qCommutatorPoly]
  have h0 : (Matrix.of fun i j : Fin d ↦ z ((0 : Fin 2), i, j)) = 0 := by ext i j; exact hz i j
  simp [h0]

/-- Every pair `(0, Y)` consists of commuting matrices satisfying `0 * Y - q • (Y * 0) = 0`, so
`zeroFirstSubmodule d` lies inside `commZeroCoordsAt d {qCommutatorPoly q}`. -/
theorem zeroFirstSubmodule_subset_commZeroCoordsAt {d : ℕ} [NeZero d] (q : ℂ) :
    (zeroFirstSubmodule d : Set (Fin 2 × Fin d × Fin d → ℂ)) ⊆
      commZeroCoordsAt d {qCommutatorPoly q} := by
  intro z hz; rw [mem_commZeroCoordsAt_iff]
  have h0 : (Matrix.of fun i j : Fin d ↦ z ((0 : Fin 2), i, j)) = 0 := by ext i j; exact hz i j
  exact ⟨fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp, lift_qCommutatorPoly]; simp [h0],
    fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [h0, Commute, SemiconjBy]⟩

end ZeroFirstSubspace

attribute [nolint defsWithUnderscore]
  NonemptyOrbitStratum PrimitiveRootOrbitStratum zeroFirstSubmodule

end Papers.arxiv_2610_33425
