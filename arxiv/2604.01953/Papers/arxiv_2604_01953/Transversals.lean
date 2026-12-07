module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiaqi Liao, Guiying Yan, "An Erdős-Ko-Rado result for some principal series representations",
arXiv:2604.01953 (v2), https://arxiv.org/abs/2604.01953. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2604_01953.Defs
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Borel Transversals and Equivariant Coordinate Equivalences for $V_{m, 0}$

This module formalizes the $B$-transversal and fixed-space coordinate tools from Section 4.2 of the
paper:

1. **Lower-triangular unipotents and Weyl element**: `lowerUnipotent`, `weylSwap`, and their basic
   matrix and Borel-membership properties.
2. **$B$-transversals**: `IsBorelTransversal`, `transversalT1`, `transversalT2`, and proofs that
   both $T_1$ and $T_2$ are $B$-transversals of $\mathrm{GL}_2(q)$ of cardinality $q + 1$.
3. **Transversal and cyclic-orbit linear equivalences**: `transversalLinearEquiv`,
   `t1LinearEquiv`, `fixedLineSubmodule`, and `cyclicMulFixedSubmodule` computing dimensions of
   spaces of functions satisfying multiplicative shift equations over finite cyclic groups.

## Main declarations

- `Papers.«arxiv-2604.01953».lowerUnipotent`, `Papers.«arxiv-2604.01953».weylSwap`,
  `Papers.«arxiv-2604.01953».IsBorelTransversal`, `Papers.«arxiv-2604.01953».transversalT1`,
  `Papers.«arxiv-2604.01953».transversalT2`,
  `Papers.«arxiv-2604.01953».isBorelTransversal_transversalT1`,
  `Papers.«arxiv-2604.01953».isBorelTransversal_transversalT2`.
- `Papers.«arxiv-2604.01953».transversalLinearEquiv`, `Papers.«arxiv-2604.01953».t1LinearEquiv`,
  `Papers.«arxiv-2604.01953».fixedLineSubmodule`,
  `Papers.«arxiv-2604.01953».finrank_fixedLineSubmodule`,
  `Papers.«arxiv-2604.01953».cyclicMulFixedSubmodule`,
  `Papers.«arxiv-2604.01953».finrank_cyclicMulFixedSubmodule`.

## Source correspondence

- `EPS260402.tex` (`arXiv:2604.01953v2`):
  - Section 4.2, unnumbered Lemma (`$T_1$ and $T_2$ are both $B$-transversals`, lines 340–363).
  - Section 4.2, coordinate setup for Lemma `\label{eta_lemma}` (lines 383–447).
-/

@[expose] public section

namespace Papers.arxiv_2604_01953

section Transversals

/-- Lower-triangular unipotent element `L(x) = Matrix.of ![![1, 0], ![x, 1]]`. -/
def lowerUnipotent {F : Type*} [Field F] (x : F) : GL (Fin 2) F where
  val := Matrix.of ![![1, 0], ![x, 1]]
  inv := Matrix.of ![![1, 0], ![-x, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem coe_lowerUnipotent {F : Type*} [Field F] (x : F) :
    (lowerUnipotent x : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![1, 0], ![x, 1]] :=
  rfl

@[simp]
theorem lowerUnipotent_zero {F : Type*} [Field F] :
    (lowerUnipotent (0 : F) : GL (Fin 2) F) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_lowerUnipotent]

@[simp]
theorem lowerUnipotent_add {F : Type*} [Field F] (x y : F) :
    lowerUnipotent (x + y) = lowerUnipotent x * lowerUnipotent y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_lowerUnipotent, Matrix.mul_apply,
    Fin.sum_univ_two, add_comm]

@[simp]
theorem lowerUnipotent_inv {F : Type*} [Field F] (x : F) :
    (lowerUnipotent x)⁻¹ = lowerUnipotent (-x) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← lowerUnipotent_add, neg_add_cancel, lowerUnipotent_zero]

theorem lowerUnipotent_injective {F : Type*} [Field F] :
    Function.Injective (lowerUnipotent (F := F)) := by
  intro x y h
  have h10 := congrArg (fun M : GL (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F) 1 0) h
  simpa [coe_lowerUnipotent] using h10

theorem lowerUnipotent_mem_gl2Borel_iff {F : Type*} [Field F] (x : F) :
    lowerUnipotent x ∈ TauCeti.GL2Borel F ↔ x = 0 := by
  rw [TauCeti.GL2Borel.mem_iff, coe_lowerUnipotent]
  simp

/-- The Weyl swap matrix `w₀ = Matrix.of ![![0, 1], ![1, 0]]`. -/
abbrev weylSwap (F : Type*) [Field F] : GL (Fin 2) F :=
  TauCeti.GL2WeylElement F

theorem coe_weylSwap {F : Type*} [Field F] :
    (weylSwap F : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![0, 1], ![1, 0]] :=
  TauCeti.coe_gl2WeylElement F

theorem lowerUnipotent_mul_weylSwap_notMem_gl2Borel {F : Type*} [Field F] (x : F) :
    lowerUnipotent x * weylSwap F ∉ TauCeti.GL2Borel F := by
  rw [TauCeti.GL2Borel.mem_iff]
  simp [coe_lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two]

theorem weylSwap_ne_lowerUnipotent {F : Type*} [Field F] (x : F) :
    weylSwap F ≠ lowerUnipotent x := by
  intro h
  have h00 := congrArg (fun M : GL (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 0) h
  simp [coe_lowerUnipotent] at h00

/-- A subset `T : Set (GL (Fin 2) F)` is a `B`-transversal if distinct elements of `T` lie in
distinct right cosets `B * t` and every group element factors as `b * t` (`b ∈ B`, `t ∈ T`). -/
def IsBorelTransversal (F : Type*) [Field F] (T : Set (GL (Fin 2) F)) : Prop :=
  (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → t₁ * t₂⁻¹ ∉ TauCeti.GL2Borel F) ∧
    ∀ g : GL (Fin 2) F, ∃ b ∈ TauCeti.GL2Borel F, ∃ t ∈ T, g = b * t

/-- Definitional expansion of `IsBorelTransversal`. -/
theorem isBorelTransversal_def (F : Type*) [Field F] (T : Set (GL (Fin 2) F)) :
    IsBorelTransversal F T ↔
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → t₁ * t₂⁻¹ ∉ TauCeti.GL2Borel F) ∧
        ∀ g : GL (Fin 2) F, ∃ b ∈ TauCeti.GL2Borel F, ∃ t ∈ T, g = b * t :=
  Iff.rfl

/-- Explicit uniqueness of the `B`-coset factorization for a `B`-transversal. -/
theorem IsBorelTransversal.unique {F : Type*} [Field F] {T : Set (GL (Fin 2) F)}
    (hT : IsBorelTransversal F T) {b₁ b₂ : GL (Fin 2) F} (hb₁ : b₁ ∈ TauCeti.GL2Borel F)
    (hb₂ : b₂ ∈ TauCeti.GL2Borel F) {t₁ t₂ : GL (Fin 2) F} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (heq : b₁ * t₁ = b₂ * t₂) :
    b₁ = b₂ ∧ t₁ = t₂ := by
  have ht_eq : t₁ = t₂ := by
    by_contra hne
    have hmem : t₁ * t₂⁻¹ ∈ TauCeti.GL2Borel F := by
      have hmul : t₁ * t₂⁻¹ = b₁⁻¹ * b₂ := by
        calc
          t₁ * t₂⁻¹ = b₁⁻¹ * (b₁ * t₁) * t₂⁻¹ := by group
          _ = b₁⁻¹ * (b₂ * t₂) * t₂⁻¹ := by rw [heq]
          _ = b₁⁻¹ * b₂ := by group
      rw [hmul]
      exact (TauCeti.GL2Borel F).mul_mem ((TauCeti.GL2Borel F).inv_mem hb₁) hb₂
    exact hT.1 t₁ ht₁ t₂ ht₂ hne hmem
  subst ht_eq
  exact ⟨mul_right_cancel heq, rfl⟩

/-- Every `B`-transversal over a finite field has cardinality `|F| + 1`. -/
theorem IsBorelTransversal.ncard_eq {F : Type*} [Field F] [Fintype F] {T : Set (GL (Fin 2) F)}
    (hT : IsBorelTransversal F T) : T.ncard = Fintype.card F + 1 := by
  classical
  let μ : TauCeti.GL2Borel F × T → GL (Fin 2) F := fun p ↦ (p.1 : GL (Fin 2) F) * p.2.1
  have hbij : Function.Bijective μ := by
    constructor
    · rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h
      obtain ⟨hb, ht⟩ := hT.unique b₁.2 b₂.2 t₁.2 t₂.2 h
      exact Prod.ext (Subtype.ext hb) (Subtype.ext ht)
    · intro g
      obtain ⟨b, hb, t, ht, rfl⟩ := hT.2 g
      exact ⟨(⟨b, hb⟩, ⟨t, ht⟩), rfl⟩
  have hcard : Nat.card (TauCeti.GL2Borel F) * Nat.card T = Nat.card (GL (Fin 2) F) := by
    rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective μ hbij)]
  have hmul := Subgroup.card_mul_index (TauCeti.GL2Borel F)
  rw [TauCeti.GL2Borel.index_eq] at hmul
  have hpos : 0 < Nat.card (TauCeti.GL2Borel F) := Nat.card_pos
  have hnat : Nat.card T = Fintype.card F + 1 :=
    Nat.eq_of_mul_eq_mul_left hpos (hcard.trans hmul.symm)
  rwa [Nat.card_coe_set_eq] at hnat

/-- The first standard `B`-transversal `T₁ = {![1, 0; x, 1] | x ∈ F} ∪ {![0, 1; 1, 0]}`. -/
def transversalT1 (F : Type*) [Field F] : Set (GL (Fin 2) F) :=
  Set.range (lowerUnipotent (F := F)) ∪ {weylSwap F}

@[simp]
theorem mem_transversalT1_iff {F : Type*} [Field F] (g : GL (Fin 2) F) :
    g ∈ transversalT1 F ↔ (∃ x : F, g = lowerUnipotent x) ∨ g = weylSwap F := by
  simp [transversalT1, eq_comm, or_comm]

theorem lowerUnipotent_mem_transversalT1 {F : Type*} [Field F] (x : F) :
    lowerUnipotent x ∈ transversalT1 F :=
  Or.inl ⟨x, rfl⟩

theorem weylSwap_mem_transversalT1 {F : Type*} [Field F] : weylSwap F ∈ transversalT1 F :=
  Or.inr rfl

/-- `transversalT1 F` is a `B`-transversal of `GL (Fin 2) F` (over any field `F`). -/
theorem isBorelTransversal_transversalT1 (F : Type*) [Field F] :
    IsBorelTransversal F (transversalT1 F) := by
  refine ⟨?_, ?_⟩
  · rintro t₁ (⟨x₁, rfl⟩ | rfl) t₂ (⟨x₂, rfl⟩ | rfl) hne
    · rw [lowerUnipotent_inv, ← lowerUnipotent_add, lowerUnipotent_mem_gl2Borel_iff]
      intro h0
      exact hne (congrArg lowerUnipotent (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)))
    · rw [TauCeti.gl2WeylElement_inv]
      exact lowerUnipotent_mul_weylSwap_notMem_gl2Borel x₁
    · rw [lowerUnipotent_inv, TauCeti.GL2Borel.mem_iff]
      simp [coe_lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two]
    · exact (hne rfl).elim
  · intro g
    let gmat : Matrix (Fin 2) (Fin 2) F := (g : Matrix (Fin 2) (Fin 2) F)
    by_cases h11 : gmat 1 1 = 0
    · have h10 : gmat 1 0 ≠ 0 := by
        intro h10
        have hdet : gmat.det = 0 := by
          rw [Matrix.det_fin_two, h10, h11, mul_zero, mul_zero, sub_zero]
        exact g.det_ne_zero (by simpa [gmat] using hdet)
      have h01 : gmat 0 1 ≠ 0 := by
        intro h01
        have hdet : gmat.det = 0 := by
          rw [Matrix.det_fin_two, h01, h11, zero_mul, mul_zero, sub_zero]
        exact g.det_ne_zero (by simpa [gmat] using hdet)
      let a : Fˣ := Units.mk0 (gmat 0 1) h01
      let d : Fˣ := Units.mk0 (gmat 1 0) h10
      refine ⟨TauCeti.GL2Borel.mk a d (gmat 0 0), TauCeti.GL2Borel.mk_mem a d (gmat 0 0),
        weylSwap F, weylSwap_mem_transversalT1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gmat, a, d, TauCeti.GL2Borel.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, h11]
    · let x : F := gmat 1 0 * (gmat 1 1)⁻¹
      let d : Fˣ := Units.mk0 (gmat 1 1) h11
      let detF : F := gmat.det
      have hdet_ne : detF ≠ 0 := by simpa [detF, gmat] using g.det_ne_zero
      let a : Fˣ := Units.mk0 (detF * (gmat 1 1)⁻¹) (mul_ne_zero hdet_ne (inv_ne_zero h11))
      let u : F := gmat 0 1
      refine ⟨TauCeti.GL2Borel.mk a d u, TauCeti.GL2Borel.mk_mem a d u,
        lowerUnipotent x, lowerUnipotent_mem_transversalT1 x, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Units.val_mul, TauCeti.GL2Borel.coe_mk, coe_lowerUnipotent, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Units.val_mk0, a, d, u, x, detF, Matrix.det_fin_two]
        change gmat 0 0 =
          (gmat 0 0 * gmat 1 1 - gmat 0 1 * gmat 1 0) * (gmat 1 1)⁻¹ * 1 +
            gmat 0 1 * (gmat 1 0 * (gmat 1 1)⁻¹)
        field_simp [h11]
        ring
      · simp [gmat, a, d, u, x, TauCeti.GL2Borel.coe_mk, coe_lowerUnipotent, Matrix.mul_apply,
          Fin.sum_univ_two]
      · simp only [Units.val_mul, TauCeti.GL2Borel.coe_mk, coe_lowerUnipotent, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Units.val_mk0, a, d, u, x]
        change gmat 1 0 = 0 * 1 + gmat 1 1 * (gmat 1 0 * (gmat 1 1)⁻¹)
        rw [zero_mul, zero_add]
        field_simp [h11]
      · simp [gmat, a, d, u, x, TauCeti.GL2Borel.coe_mk, coe_lowerUnipotent, Matrix.mul_apply,
          Fin.sum_univ_two]

/-- The second standard `B`-transversal `T₂ = {Θ(ω^i) | 0 ≤ i ≤ q}` when `|F| = q`. -/
def transversalT2 (F : Type*) [Field F] [Fintype F] (ε : Fˣ) (ω : (Kq F ε)ˣ) :
    Set (GL (Fin 2) F) :=
  (fun i : Fin (Fintype.card F + 1) ↦ thetaHom ε (ω ^ (i : ℕ))) '' Set.univ

@[simp]
theorem mem_transversalT2_iff (F : Type*) [Field F] [Fintype F] (ε : Fˣ) (ω : (Kq F ε)ˣ)
    (g : GL (Fin 2) F) :
    g ∈ transversalT2 F ε ω ↔ ∃ i : Fin (Fintype.card F + 1), thetaHom ε (ω ^ (i : ℕ)) = g := by
  simp [transversalT2]

/-- `transversalT2 F ε ω` is a `B`-transversal of `GL (Fin 2) F` whenever `ω` generates
`(Kq F ε)ˣ`. -/
theorem isBorelTransversal_transversalT2 (F : Type*) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) :
    IsBorelTransversal F (transversalT2 F ε ω) := by
  classical
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hpair : ∀ t₁ ∈ transversalT2 F ε ω, ∀ t₂ ∈ transversalT2 F ε ω,
      t₁ ≠ t₂ → t₁ * t₂⁻¹ ∉ TauCeti.GL2Borel F := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hne hmem
    have hij : i ≠ j := fun h ↦ hne (congrArg (fun k : Fin _ ↦ thetaHom ε (ω ^ (k : ℕ))) h)
    have hpow : thetaHom ε (ω ^ ((i : ℤ) - (j : ℤ))) ∈ TauCeti.GL2Borel F := by
      simpa only [map_zpow, zpow_sub, zpow_natCast, map_mul, map_inv] using hmem
    rw [thetaHom_mem_gl2Borel_iff] at hpow
    have hfix : ((ω ^ ((i : ℤ) - (j : ℤ)) : (Kq F ε)ˣ) : Kq F ε) ^ Fintype.card F =
        ((ω ^ ((i : ℤ) - (j : ℤ)) : (Kq F ε)ˣ) : Kq F ε) :=
      (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap
        (K := F) (L := Kq F ε) _).mpr hpow
    have hu_fix : (ω ^ ((i : ℤ) - (j : ℤ))) ^ Fintype.card F = ω ^ ((i : ℤ) - (j : ℤ)) :=
      Units.ext (by simpa [Units.val_pow_eq_pow_val] using hfix)
    have hpow1 : ω ^ (((Fintype.card F : ℤ) - 1) * ((i : ℤ) - (j : ℤ))) = 1 := by
      have h2 := congrArg (· * (ω ^ ((i : ℤ) - (j : ℤ)))⁻¹) hu_fix
      rw [mul_inv_cancel, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add] at h2
      rwa [show ((i : ℤ) - (j : ℤ)) * (Fintype.card F : ℤ) + -((i : ℤ) - (j : ℤ)) =
        ((Fintype.card F : ℤ) - 1) * ((i : ℤ) - (j : ℤ)) by ring] at h2
    have hdvd : (orderOf ω : ℤ) ∣ ((Fintype.card F : ℤ) - 1) * ((i : ℤ) - (j : ℤ)) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hpow1
    rw [orderOf_generator_kq_units hω] at hdvd
    have hsq : ((Fintype.card F ^ 2 - 1 : ℕ) : ℤ) =
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) + 1) := by
      have hsq1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
      zify [hsq1, show 1 ≤ Fintype.card F by omega]
      ring
    rw [hsq] at hdvd
    have hpos : (Fintype.card F : ℤ) - 1 ≠ 0 := by omega
    have hdvd2 : ((Fintype.card F : ℤ) + 1) ∣ (i : ℤ) - (j : ℤ) :=
      (mul_dvd_mul_iff_left hpos).mp hdvd
    have hlt1 : (i : ℤ) < Fintype.card F + 1 := by exact_mod_cast i.2
    have hlt2 : (j : ℤ) < Fintype.card F + 1 := by exact_mod_cast j.2
    have h01 : (0 : ℤ) ≤ i := Int.natCast_nonneg _
    have h02 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
    obtain ⟨k, hk⟩ := hdvd2
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    exact hij (Fin.ext (by omega))
  refine ⟨hpair, ?_⟩
  have hinj_T2 : Function.Injective (fun i : Fin (Fintype.card F + 1) ↦
      thetaHom ε (ω ^ (i : ℕ))) := by
    intro i j heq
    by_contra hij
    have hmem : (fun i : Fin (Fintype.card F + 1) ↦ thetaHom ε (ω ^ (i : ℕ))) i *
        ((fun i : Fin (Fintype.card F + 1) ↦ thetaHom ε (ω ^ (i : ℕ))) j)⁻¹ ∈
        TauCeti.GL2Borel F := by
      rw [heq, mul_inv_cancel]
      exact (TauCeti.GL2Borel F).one_mem
    have hne : thetaHom ε (ω ^ (i : ℕ)) ≠ thetaHom ε (ω ^ (j : ℕ)) := by
      intro h0
      have hw : ω ^ (i : ℕ) = ω ^ (j : ℕ) := thetaHom_injective ε h0
      have hsub : ω ^ ((i : ℤ) - (j : ℤ)) = 1 := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, hw, mul_inv_cancel]
      have hdvd : (orderOf ω : ℤ) ∣ (i : ℤ) - (j : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr hsub
      rw [orderOf_generator_kq_units hω] at hdvd
      have hlt1 : (i : ℤ) < Fintype.card F + 1 := by exact_mod_cast i.2
      have hlt2 : (j : ℤ) < Fintype.card F + 1 := by exact_mod_cast j.2
      have h01 : (0 : ℤ) ≤ i := Int.natCast_nonneg _
      have h02 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
      have hltq : (Fintype.card F + 1 : ℤ) ≤ (Fintype.card F ^ 2 - 1 : ℕ) := by
        have hsq1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
        zify [hsq1]
        nlinarith
      obtain ⟨k, hk⟩ := hdvd
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      exact hij (Fin.ext (by omega))
    exact hpair _ ⟨i, Set.mem_univ _, rfl⟩ _ ⟨j, Set.mem_univ _, rfl⟩ hne hmem
  have hcard_T2 : Fintype.card (transversalT2 F ε ω) = Fintype.card F + 1 := by
    have hset : transversalT2 F ε ω =
        Set.range (fun i : Fin (Fintype.card F + 1) ↦ thetaHom ε (ω ^ (i : ℕ))) := by
      ext g; simp [transversalT2]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hset,
      Set.ncard_range_of_injective hinj_T2, Nat.card_fin]
  let μ : TauCeti.GL2Borel F × transversalT2 F ε ω → GL (Fin 2) F :=
    fun p ↦ (p.1 : GL (Fin 2) F) * p.2.1
  have hinj_μ : Function.Injective μ := by
    rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h
    have h' : (b₁ : GL (Fin 2) F) * t₁.1 = (b₂ : GL (Fin 2) F) * t₂.1 := h
    have ht_eq : t₁.1 = t₂.1 := by
      by_contra hne
      have hmem : t₁.1 * t₂.1⁻¹ ∈ TauCeti.GL2Borel F := by
        have hmul : t₁.1 * t₂.1⁻¹ = (b₁ : GL (Fin 2) F)⁻¹ * (b₂ : GL (Fin 2) F) := by
          calc
            t₁.1 * t₂.1⁻¹ = (b₁ : GL (Fin 2) F)⁻¹ * ((b₁ : GL (Fin 2) F) * t₁.1) * t₂.1⁻¹ := by
              group
            _ = (b₁ : GL (Fin 2) F)⁻¹ * ((b₂ : GL (Fin 2) F) * t₂.1) * t₂.1⁻¹ := by rw [h']
            _ = (b₁ : GL (Fin 2) F)⁻¹ * (b₂ : GL (Fin 2) F) := by group
        rw [hmul]
        exact (TauCeti.GL2Borel F).mul_mem ((TauCeti.GL2Borel F).inv_mem b₁.2) b₂.2
      exact hpair t₁.1 t₁.2 t₂.1 t₂.2 hne hmem
    have ht_sub : t₁ = t₂ := Subtype.ext ht_eq
    subst ht_sub
    exact Prod.ext (Subtype.ext (mul_right_cancel h')) rfl
  have hcard_eq : Fintype.card (TauCeti.GL2Borel F × transversalT2 F ε ω) =
      Fintype.card (GL (Fin 2) F) := by
    rw [Fintype.card_prod, hcard_T2, ← Nat.card_eq_fintype_card (α := TauCeti.GL2Borel F),
      ← Nat.card_eq_fintype_card (α := GL (Fin 2) F)]
    have hmul := Subgroup.card_mul_index (TauCeti.GL2Borel F)
    rwa [TauCeti.GL2Borel.index_eq] at hmul
  have hsurj := ((Fintype.bijective_iff_injective_and_card μ).mpr ⟨hinj_μ, hcard_eq⟩).2
  intro g
  obtain ⟨⟨b, t⟩, rfl⟩ := hsurj g
  exact ⟨b.1, b.2, t.1, t.2, rfl⟩

end Transversals

section CoordinateEquivs

/-- Restriction isomorphism identifying `principalSeriesSubspace F hε m 0` with `ℂ`-valued
functions on any `B`-transversal `T`. -/
noncomputable def transversalLinearEquiv (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m : ℤ) {T : Set (GL (Fin 2) F)}
    (hT : IsBorelTransversal F T) :
    principalSeriesSubspace F hε m 0 ≃ₗ[ℂ] (T → ℂ) := by
  classical
  have hex : ∀ g : GL (Fin 2) F,
      ∃ p : TauCeti.GL2Borel F × T, g = (p.1 : GL (Fin 2) F) * p.2.1 := fun g ↦ by
    obtain ⟨b, hb, t, ht, h⟩ := hT.2 g
    exact ⟨(⟨b, hb⟩, ⟨t, ht⟩), h⟩
  let B_fn : GL (Fin 2) F → TauCeti.GL2Borel F := fun g ↦ (hex g).choose.1
  let T_fn : GL (Fin 2) F → T := fun g ↦ (hex g).choose.2
  have hBT : ∀ g : GL (Fin 2) F, g = (B_fn g : GL (Fin 2) F) * (T_fn g).1 :=
    fun g ↦ (hex g).choose_spec
  have hBT_unique : ∀ (b : TauCeti.GL2Borel F) (t : T),
      B_fn ((b : GL (Fin 2) F) * t.1) = b ∧ T_fn ((b : GL (Fin 2) F) * t.1) = t := by
    intro b t
    obtain ⟨hb, ht⟩ := hT.unique (B_fn _).2 b.2 (T_fn _).2 t.2 (hBT _).symm
    exact ⟨Subtype.ext hb, Subtype.ext ht⟩
  refine
    { toFun := fun f t ↦ (f : GL (Fin 2) F → ℂ) t.1
      invFun := fun c ↦
        ⟨fun g ↦ (TauCeti.GL2Borel.linearChar (muChar F hε m) (muChar F hε 0) (B_fn g) : ℂ) *
          c (T_fn g), by
          rw [mem_principalSeriesSubspace_iff]
          intro b x
          have hmul : (b : GL (Fin 2) F) * x =
              ((b * B_fn x : TauCeti.GL2Borel F) : GL (Fin 2) F) * (T_fn x).1 := by
            conv_lhs => rw [hBT x]
            rw [Subgroup.coe_mul, mul_assoc]
          obtain ⟨hB_eq, hT_eq⟩ := hBT_unique (b * B_fn x) (T_fn x)
          simp only [hmul, hB_eq, hT_eq, map_mul, Units.val_mul, mul_assoc]⟩
      left_inv := fun f ↦ by
        ext g
        conv_rhs => rw [hBT g]
        rw [(mem_principalSeriesSubspace_iff F hε m 0).mp f.2]
      right_inv := fun c ↦ by
        ext t
        obtain ⟨hB1, hT1⟩ := hBT_unique 1 t
        rw [OneMemClass.coe_one, one_mul] at hB1 hT1
        simp only [hB1, hT1, map_one, Units.val_one, one_mul]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem transversalLinearEquiv_apply (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m : ℤ) {T : Set (GL (Fin 2) F)}
    (hT : IsBorelTransversal F T) (f : principalSeriesSubspace F hε m 0) (t : T) :
    transversalLinearEquiv F hε m hT f t = (f : GL (Fin 2) F → ℂ) t.1 :=
  rfl

/-- Coordinate linear equivalence identifying `principalSeriesSubspace F hε m 0` with `(F → ℂ) × ℂ`
by evaluation on the standard `B`-transversal `transversalT1 F`. -/
noncomputable def t1LinearEquiv (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m : ℤ) :
    principalSeriesSubspace F hε m 0 ≃ₗ[ℂ] ((F → ℂ) × ℂ) :=
  let e1 := transversalLinearEquiv F hε m (isBorelTransversal_transversalT1 F)
  let e2 : (transversalT1 F → ℂ) ≃ₗ[ℂ] ((F → ℂ) × ℂ) :=
    { toFun := fun φ ↦
        (fun x ↦ φ ⟨lowerUnipotent x, lowerUnipotent_mem_transversalT1 x⟩,
         φ ⟨weylSwap F, weylSwap_mem_transversalT1⟩)
      invFun := fun p g ↦ by
        classical
        exact if hg : ∃ x : F, g.1 = lowerUnipotent x then p.1 hg.choose else p.2
      left_inv := fun φ ↦ by
        ext ⟨g, hg⟩
        classical
        dsimp only
        split_ifs with h
        · congr 1; exact Subtype.ext h.choose_spec.symm
        · obtain (⟨x, rfl⟩ | rfl) := (mem_transversalT1_iff g).mp hg
          · exact absurd ⟨x, rfl⟩ h
          · rfl
      right_inv := fun ⟨v, c⟩ ↦ by
        classical
        ext x
        · dsimp only
          split_ifs with h
          · congr 1
            exact lowerUnipotent_injective h.choose_spec.symm
          · exact absurd ⟨x, rfl⟩ h
        · dsimp only
          split_ifs with h
          · exact absurd h.choose_spec (weylSwap_ne_lowerUnipotent h.choose)
          · rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  e1.trans e2

@[simp]
theorem t1LinearEquiv_apply_fst (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m : ℤ)
    (f : principalSeriesSubspace F hε m 0) (x : F) :
    (t1LinearEquiv F hε m f).1 x = (f : GL (Fin 2) F → ℂ) (lowerUnipotent x) :=
  rfl

@[simp]
theorem t1LinearEquiv_apply_snd (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m : ℤ)
    (f : principalSeriesSubspace F hε m 0) :
    (t1LinearEquiv F hε m f).2 = (f : GL (Fin 2) F → ℂ) (weylSwap F) :=
  rfl

/-- One-dimensional solution space `{c ∈ ℂ | c = u * c}` for `u : ℂˣ`. -/
def fixedLineSubmodule (u : ℂˣ) : Submodule ℂ ℂ where
  carrier := {c | c = (u : ℂ) * c}
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; linear_combination ha + hb
  zero_mem' := by simp
  smul_mem' a c hc := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hc ⊢
    linear_combination a * hc

@[simp]
theorem mem_fixedLineSubmodule (u : ℂˣ) (c : ℂ) :
    c ∈ fixedLineSubmodule u ↔ c = (u : ℂ) * c :=
  Iff.rfl

/-- Dimension of `fixedLineSubmodule u`: `1` if `u = 1` and `0` otherwise. -/
theorem finrank_fixedLineSubmodule (u : ℂˣ) :
    Module.finrank ℂ (fixedLineSubmodule u) = one u := by
  by_cases hu : u = 1
  · subst hu
    have htop : fixedLineSubmodule 1 = ⊤ := by ext c; simp [fixedLineSubmodule]
    rw [htop, finrank_top, Module.finrank_self, one_one]
  · have hne : (u : ℂ) ≠ 1 := mt (fun h ↦ Units.ext h) hu
    have hbot : fixedLineSubmodule u = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      change c = (u : ℂ) * c at hc
      have hmul : ((u : ℂ) - 1) * c = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    rw [hbot, finrank_bot, one_of_ne_one hu]

/-- Solution space `{φ : G → ℂ | ∀ t, φ t = c * φ (t * a)}` under right-translation by `a`. -/
def cyclicMulFixedSubmodule {G : Type*} [Group G] (a : G) (c : ℂˣ) :
    Submodule ℂ (G → ℂ) where
  carrier := {φ | ∀ t : G, φ t = (c : ℂ) * φ (t * a)}
  add_mem' hf hg t := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hf hg ⊢
    linear_combination hf t + hg t
  zero_mem' _ := by simp
  smul_mem' r φ hφ t := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hφ ⊢
    linear_combination r * hφ t

@[simp]
theorem mem_cyclicMulFixedSubmodule {G : Type*} [Group G] (a : G) (c : ℂˣ) (φ : G → ℂ) :
    φ ∈ cyclicMulFixedSubmodule a c ↔ ∀ t : G, φ t = (c : ℂ) * φ (t * a) :=
  Iff.rfl

/-- Dimension of `cyclicMulFixedSubmodule a c` over a finite cyclic group `G`:
`gcd(log_g(a), |G|) * one(c ^ (|G| / gcd(log_g(a), |G|)))`. -/
theorem finrank_cyclicMulFixedSubmodule {G : Type*} [CommGroup G] [Fintype G]
    (g_gen : G) (hg_gen : ∀ x : G, x ∈ Subgroup.zpowers g_gen) (a : G) (c : ℂˣ) :
    Module.finrank ℂ (cyclicMulFixedSubmodule a c) =
      Nat.gcd (TauCeti.cyclicLog g_gen hg_gen a) (Fintype.card G) *
        one (c ^ (Fintype.card G /
          Nat.gcd (TauCeti.cyclicLog g_gen hg_gen a) (Fintype.card G))) := by
  classical
  let H : Subgroup G := Subgroup.zpowers a
  let d := orderOf a
  let q := Fintype.card G
  have hord_eq : d = q / Nat.gcd (TauCeti.cyclicLog g_gen hg_gen a) q := by
    have ha_pow : a = g_gen ^ TauCeti.cyclicLog g_gen hg_gen a :=
      (TauCeti.pow_cyclicLog g_gen hg_gen a).symm
    have hord_g : orderOf g_gen = q := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg_gen, Nat.card_eq_fintype_card]
    change orderOf a = q / Nat.gcd (TauCeti.cyclicLog g_gen hg_gen a) q
    conv_lhs => rw [ha_pow, orderOf_pow, hord_g, Nat.gcd_comm]
  have hd_pos : 0 < d := orderOf_pos a
  have hcard_H : Fintype.card H = d := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
  have hcard_quot : Fintype.card (G ⧸ H) = Nat.gcd (TauCeti.cyclicLog g_gen hg_gen a) q := by
    have hmul := Subgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card (α := H), hcard_H, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card (α := G ⧸ H), Nat.card_eq_fintype_card (α := G)] at hmul
    have hdvd : Nat.gcd (TauCeti.cyclicLog g_gen hg_gen a) q ∣ q := Nat.gcd_dvd_right _ _
    have hprod : d * Nat.gcd (TauCeti.cyclicLog g_gen hg_gen a) q = q := by
      rw [hord_eq]; exact Nat.div_mul_cancel hdvd
    exact Nat.eq_of_mul_eq_mul_left hd_pos (hmul.trans hprod.symm)
  by_cases hcd : c ^ d = 1
  · let s : G ⧸ H → G := Quotient.out
    have hs_mk : ∀ t : G, (s (QuotientGroup.mk t))⁻¹ * t ∈ H := fun t ↦ by
      have heq : (QuotientGroup.mk (s (QuotientGroup.mk t)) : G ⧸ H) = QuotientGroup.mk t :=
        QuotientGroup.out_eq' _
      exact QuotientGroup.eq.mp heq
    have hs_mul_a : ∀ t : G, s (QuotientGroup.mk (t * a)) = s (QuotientGroup.mk t) := fun t ↦ by
      congr 1
      rw [QuotientGroup.eq]
      have hmul : (t * a)⁻¹ * t = a⁻¹ := by group
      rw [hmul]
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers a)
    have ha_pow_inv : ∀ x ∈ H, ∃ n : ℕ, x = a ^ n := fun x hx ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hk_mod : k = (k % (d : ℤ)) + (d : ℤ) * (k / (d : ℤ)) :=
        (Int.emod_add_mul_ediv k d).symm
      have hnonneg : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hd_pos.ne')
      refine ⟨(k % (d : ℤ)).toNat, hk.symm.trans ?_⟩
      conv_lhs => rw [hk_mod, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
        one_zpow, mul_one]
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
    let χ_fun : H → ℂˣ := fun h ↦ c⁻¹ ^ (ha_pow_inv h.1 h.2).choose
    have hχ_spec : ∀ (h : H) (n : ℕ), h.1 = a ^ n → χ_fun h = c⁻¹ ^ n := by
      intro h n hn
      have heq : a ^ (ha_pow_inv h.1 h.2).choose = a ^ n :=
        (ha_pow_inv h.1 h.2).choose_spec.symm.trans hn
      have hmod : (ha_pow_inv h.1 h.2).choose ≡ n [MOD d] := pow_eq_pow_iff_modEq.mp heq
      have hcd_inv : (c⁻¹) ^ d = 1 := by rw [inv_pow, hcd, inv_one]
      have hord_dvd : orderOf (c⁻¹) ∣ d := orderOf_dvd_of_pow_eq_one hcd_inv
      exact pow_eq_pow_iff_modEq.mpr (hmod.of_dvd hord_dvd)
    have hχ_mul_a : ∀ (h : H), χ_fun (h * ⟨a, Subgroup.mem_zpowers a⟩) = χ_fun h * c⁻¹ := by
      intro h
      obtain ⟨n, hn⟩ := ha_pow_inv h.1 h.2
      have hmul : (h * ⟨a, Subgroup.mem_zpowers a⟩).1 = a ^ (n + 1) := by
        simp [hn, pow_succ]
      rw [hχ_spec h n hn, hχ_spec _ (n + 1) hmul, pow_succ]
    have hχ_one : χ_fun 1 = 1 := by
      rw [hχ_spec 1 0 (by simp), pow_zero]
    have hφ_pow : ∀ (φ : cyclicMulFixedSubmodule a c) (t : G) (n : ℕ),
        φ.1 (t * a ^ n) = ((c⁻¹ ^ n : ℂˣ) : ℂ) * φ.1 t := by
      intro φ t n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := φ.2 (t * a ^ n)
        have hmul : t * a ^ (n + 1) = t * a ^ n * a := by rw [pow_succ, mul_assoc]
        have heq : φ.1 (t * a ^ (n + 1)) = ((c⁻¹ : ℂˣ) : ℂ) * φ.1 (t * a ^ n) := by
          rw [hmul]
          calc
            φ.1 (t * a ^ n * a) = ((c⁻¹ : ℂˣ) : ℂ) * ((c : ℂ) * φ.1 (t * a ^ n * a)) := by
              rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
            _ = ((c⁻¹ : ℂˣ) : ℂ) * φ.1 (t * a ^ n) := by rw [← hstep]
        rw [heq, ih, pow_succ', Units.val_mul, mul_assoc]
    have hL_inv_mem : ∀ ψ : (G ⧸ H) → ℂ,
        (fun t ↦ (χ_fun ⟨(s (QuotientGroup.mk t))⁻¹ * t, hs_mk t⟩ : ℂ) *
          ψ (QuotientGroup.mk t)) ∈ cyclicMulFixedSubmodule a c := by
      intro ψ
      rw [mem_cyclicMulFixedSubmodule]
      intro t
      have heq_s := hs_mul_a t
      have hq : (QuotientGroup.mk (t * a) : G ⧸ H) = QuotientGroup.mk t := by
        rw [QuotientGroup.eq]
        have hmul : (t * a)⁻¹ * t = a⁻¹ := by group
        rw [hmul]
        exact Subgroup.inv_mem _ (Subgroup.mem_zpowers a)
      have hprod_elt : (⟨(s (QuotientGroup.mk (t * a)))⁻¹ * (t * a), hs_mk (t * a)⟩ : H) =
          ⟨(s (QuotientGroup.mk t))⁻¹ * t, hs_mk t⟩ * ⟨a, Subgroup.mem_zpowers a⟩ := by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, heq_s, mul_assoc]
      rw [hprod_elt, hq, hχ_mul_a, Units.val_mul]
      calc
        (χ_fun ⟨(s (QuotientGroup.mk t))⁻¹ * t, hs_mk t⟩ : ℂ) * ψ (QuotientGroup.mk t)
            = ((c : ℂ) * ((c⁻¹ : ℂˣ) : ℂ)) *
              ((χ_fun ⟨(s (QuotientGroup.mk t))⁻¹ * t, hs_mk t⟩ : ℂ) *
                ψ (QuotientGroup.mk t)) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        _ = (c : ℂ) *
              (((χ_fun ⟨(s (QuotientGroup.mk t))⁻¹ * t, hs_mk t⟩ : ℂ) *
                ((c⁻¹ : ℂˣ) : ℂ)) * ψ (QuotientGroup.mk t)) := by ring
    let L : cyclicMulFixedSubmodule a c ≃ₗ[ℂ] ((G ⧸ H) → ℂ) :=
      { toFun := fun φ q ↦ φ.1 (s q)
        invFun := fun ψ ↦
          ⟨fun t ↦ (χ_fun ⟨(s (QuotientGroup.mk t))⁻¹ * t, hs_mk t⟩ : ℂ) *
            ψ (QuotientGroup.mk t), hL_inv_mem ψ⟩
        left_inv := fun φ ↦ Subtype.ext (funext fun t ↦ by
          dsimp only
          obtain ⟨n, hn⟩ := ha_pow_inv ((s (QuotientGroup.mk t))⁻¹ * t) (hs_mk t)
          have ht_eq : t = s (QuotientGroup.mk t) * a ^ n := by
            rw [← hn]; group
          rw [hχ_spec _ n hn]
          conv_rhs => rw [ht_eq, hφ_pow φ (s (QuotientGroup.mk t)) n])
        right_inv := fun ψ ↦ funext fun q ↦ by
          dsimp only
          have hq : QuotientGroup.mk (s q) = q := QuotientGroup.out_eq' q
          have h1 : (⟨(s (QuotientGroup.mk (s q)))⁻¹ * s q, hs_mk (s q)⟩ : H) = 1 := by
            apply Subtype.ext
            simp [hq]
          rw [h1, hχ_one, Units.val_one, one_mul, hq]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hone : one (c ^ d) = 1 := by simp [hcd]
    rw [LinearEquiv.finrank_eq L, Module.finrank_pi, hcard_quot, ← hord_eq, hone, mul_one]
  · have hc_ne : (c ^ d : ℂˣ) ≠ 1 := hcd
    have hc_val_ne : ((c : ℂ) ^ d) - 1 ≠ 0 := by
      intro h; apply hc_ne; apply Units.ext; simpa using sub_eq_zero.mp h
    have hbot : cyclicMulFixedSubmodule a c = ⊥ := by
      rw [eq_bot_iff]
      intro φ hφ
      ext t
      have hiter : ∀ n : ℕ, ∀ u : G, φ u = (c : ℂ) ^ n * φ (u * a ^ n) := by
        intro n u
        induction n generalizing u with
        | zero => simp
        | succ n ih =>
          rw [ih u, hφ (u * a ^ n), pow_succ']
          simp only [pow_succ, ← mul_assoc]
          ring
      have hd := hiter d t
      rw [pow_orderOf_eq_one, mul_one] at hd
      have hmul : ((c : ℂ) ^ d - 1) * φ t = 0 := by linear_combination -hd
      exact (mul_eq_zero.mp hmul).resolve_left hc_val_ne
    rw [hbot, finrank_bot, ← hord_eq, one_of_ne_one hcd, mul_zero]

end CoordinateEquivs

end Papers.arxiv_2604_01953
