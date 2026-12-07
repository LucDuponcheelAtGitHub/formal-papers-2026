module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiaqi Liao, Guiying Yan, "An Erdős-Ko-Rado result for some principal series representations",
arXiv:2604.01953 (v2), https://arxiv.org/abs/2604.01953. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2604_01953.Transversals
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Fixed-Space Dimensions, Derangements, and the Subgroup $H$

This module formalizes Section 4.2 of the paper on top of the $B$-transversal and coordinate
equivalences in `Papers.«arxiv-2604.01953».Transversals`:

1. **Fixed-space dimension formula (`eta_lemma`)**: evaluation of
   $\eta(g) = \dim_{\mathbb{C}} \{f \in V_{m, 0} \mid g \cdot f = f\}$ on each of the four
   conjugacy normal forms $c_1(x)$, $c_2(x)$, $c_3(x, y)$, and $c_4(z)$ via the right-regular
   orbit equations on $T_1$ and $T_2$.
2. **Derangement characterization (`derangements`)**: equivalence $\eta(g) = 0$ on $c_1, c_2, c_3,
   c_4$ in terms of divisibility by the odd prime $\ell$ with $q - 1 = \ell \cdot m$ and
   $\ell \nmid m$.
3. **$1$-intersecting subgroup $H$**: $\eta(g) \ge 1$ for every $g \in H$ and hence
   $|H| = |\mathrm{GL}_2(q)| / \ell$ attains the cross-$1$-intersecting lower bound.

## Main declarations

- `Papers.«arxiv-2604.01953».eta_c1`, `Papers.«arxiv-2604.01953».eta_c2`,
  `Papers.«arxiv-2604.01953».eta_c3`, `Papers.«arxiv-2604.01953».eta_c4`.
- `Papers.«arxiv-2604.01953».eta_c1_eq_zero_iff`,
  `Papers.«arxiv-2604.01953».eta_c2_eq_zero_iff`,
  `Papers.«arxiv-2604.01953».eta_c3_eq_zero_iff`,
  `Papers.«arxiv-2604.01953».eta_c4_eq_zero_iff`.
- `Papers.«arxiv-2604.01953».one_le_eta_of_mem_detKerSubgroup`,
  `Papers.«arxiv-2604.01953».crossIntersecting_detKerSubgroup`.

## Source correspondence

- `EPS260402.tex` (`arXiv:2604.01953v2`):
  - Section 4.2, Lemma `\label{eta_lemma}` (lines 369–447).
  - Section 4.2, Corollary `\label{derangements}` (lines 451–492).
  - Section 4.2, unnumbered Corollary (`$H$ is $1$-intersecting`, lines 494–512).
-/

@[expose] public section

namespace Papers.arxiv_2604_01953

section EtaComputation

open scoped BigOperators

private lemma c2_mul_lowerUnipotent (F : Type*) [Field F] (x : Fˣ) (t : F) :
    lowerUnipotent t * c2 x =
      TauCeti.GL2Borel.mk x x 0 * lowerUnipotent (t + (x : F)⁻¹) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_lowerUnipotent, coe_c2, TauCeti.GL2Borel.coe_mk, Matrix.mul_apply,
      Fin.sum_univ_two, mul_add]
  ring

private lemma c2_mul_weylSwap (F : Type*) [Field F] (x : Fˣ) :
    weylSwap F * c2 x = TauCeti.GL2Borel.mk x x 1 * weylSwap F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_c2, TauCeti.GL2Borel.coe_mk, Matrix.mul_apply, Fin.sum_univ_two]

private lemma c3_mul_lowerUnipotent (F : Type*) [Field F] (x y : Fˣ) (t : F) :
    lowerUnipotent t * c3 x y =
      TauCeti.GL2Borel.mk x y 0 * lowerUnipotent (t * (x : F) * (y : F)⁻¹) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_lowerUnipotent, coe_c3, TauCeti.GL2Borel.coe_mk, Matrix.mul_apply,
      Fin.sum_univ_two]
  field_simp [y.ne_zero]

private lemma c3_mul_weylSwap (F : Type*) [Field F] (x y : Fˣ) :
    weylSwap F * c3 x y = TauCeti.GL2Borel.mk y x 0 * weylSwap F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_c3, TauCeti.GL2Borel.coe_mk, Matrix.mul_apply, Fin.sum_univ_two]

/-- Evaluation of `eta` on the central class `c1 x`:
`η(c1 x) = (q + 1) * one (μ_m x)`. -/
theorem eta_c1 (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m : ℤ) (x : Fˣ) :
    eta (principalSeriesRep F hε m 0) (c1 x) = (Fintype.card F + 1) * one (muChar F hε m x) := by
  classical
  have hact : ∀ f : principalSeriesSubspace F hε m 0,
      principalSeriesRep F hε m 0 (c1 x) f = (muChar F hε m x : ℂ) • f := by
    intro f
    ext y
    rw [coe_principalSeriesRep_apply, c1_def]
    have hcomm : y * Matrix.GeneralLinearGroup.scalar (Fin 2) x =
        Matrix.GeneralLinearGroup.scalar (Fin 2) x * y :=
      (Matrix.GeneralLinearGroup.scalar_commute x y).symm
    rw [hcomm]
    have hmem : Matrix.GeneralLinearGroup.scalar (Fin 2) x = TauCeti.GL2Borel.mk x x 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, TauCeti.GL2Borel.coe_mk]
    rw [hmem, principalSeriesSubspace_zero_mk_mul]
    rfl
  by_cases hx : muChar F hε m x = 1
  · have hker : LinearMap.ker (principalSeriesRep F hε m 0 (c1 x) - LinearMap.id) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      simp [LinearMap.mem_ker, hact f, hx]
    rw [eta_def, hker, finrank_top, finrank_principalSeriesSubspace, hx, one_one, mul_one]
  · have hne : (muChar F hε m x : ℂ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (fun h ↦ Units.ext h) hx)
    have hker : LinearMap.ker (principalSeriesRep F hε m 0 (c1 x) - LinearMap.id) = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hact f] at hf
      have h0 : ((muChar F hε m x : ℂ) - 1) • f = 0 := by
        ext y
        simpa [sub_smul] using congrFun (congrArg (fun φ : principalSeriesSubspace F hε m 0 ↦
          (φ : GL (Fin 2) F → ℂ)) hf) y
      exact (smul_eq_zero.mp h0).resolve_left hne
    rw [eta_def, hker, finrank_bot, one_of_ne_one hx, mul_zero]

/-- Evaluation of `eta` on the Jordan-block class `c2 x`:
`η(c2 x) = (q / p + 1) * one (μ_m x)`, where `p = ringChar F`. -/
theorem eta_c2 (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m : ℤ) (x : Fˣ) :
    eta (principalSeriesRep F hε m 0) (c2 x) =
      (Fintype.card F / ringChar F + 1) * one (muChar F hε m x) := by
  classical
  set p := ringChar F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have hp_pos : 0 < p := hp_prime.pos
  have hp_dvd_q : p ∣ Fintype.card F :=
    (CharP.cast_eq_zero_iff F p (Fintype.card F)).mp (FiniteField.cast_card_eq_zero F)
  have hp_cop : Nat.Coprime p (Fintype.card F - 1) := by
    refine hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have h1 : p ∣ 1 := by
      have := Nat.dvd_sub hp_dvd_q hdvd
      rwa [Nat.sub_sub_self hq1] at this
    exact hp_prime.not_dvd_one h1
  have hpow_p_one_iff : muChar F hε m (x ^ p) = 1 ↔ muChar F hε m x = 1 := by
    rw [map_pow, ← Units.val_eq_one, Units.val_pow_eq_pow_val, ← Units.val_eq_one]
    constructor
    · intro hp1
      have hord_dvd : orderOf (muChar F hε m x) ∣ p :=
        orderOf_dvd_of_pow_eq_one (Units.ext hp1)
      have hord_dvd_q1 : orderOf (muChar F hε m x) ∣ Fintype.card F - 1 := by
        have hx_pow : x ^ (Fintype.card F - 1) = 1 := by
          rw [← Fintype.card_units]; exact pow_card_eq_one
        have hmu : (muChar F hε m x) ^ (Fintype.card F - 1) = 1 := by
          rw [← map_pow, hx_pow, map_one]
        exact orderOf_dvd_of_pow_eq_one hmu
      have hord_1 : orderOf (muChar F hε m x) = 1 :=
        Nat.eq_one_of_dvd_coprimes hp_cop hord_dvd hord_dvd_q1
      exact congrArg Units.val (orderOf_eq_one_iff.mp hord_1)
    · intro hx1; simp [hx1]
  let E := t1LinearEquiv F hε m
  have hfixed_iff : ∀ f : principalSeriesSubspace F hε m 0,
      principalSeriesRep F hε m 0 (c2 x) f = f ↔
        (∀ t : F, (E f).1 t = (muChar F hε m x : ℂ) * (E f).1 (t + (x : F)⁻¹)) ∧
          (E f).2 = (muChar F hε m x : ℂ) * (E f).2 := by
    intro f
    constructor
    · intro hf
      refine ⟨fun t ↦ ?_, ?_⟩
      · have h1 := congrFun (congrArg (fun φ : principalSeriesSubspace F hε m 0 ↦
            (φ : GL (Fin 2) F → ℂ)) hf) (lowerUnipotent t)
        rw [coe_principalSeriesRep_apply, c2_mul_lowerUnipotent,
          principalSeriesSubspace_zero_mk_mul] at h1
        exact h1.symm
      · have h1 := congrFun (congrArg (fun φ : principalSeriesSubspace F hε m 0 ↦
            (φ : GL (Fin 2) F → ℂ)) hf) (weylSwap F)
        rw [coe_principalSeriesRep_apply, c2_mul_weylSwap,
          principalSeriesSubspace_zero_mk_mul] at h1
        exact h1.symm
    · rintro ⟨ht, hw⟩
      apply E.injective
      ext t
      · change (f : GL (Fin 2) F → ℂ) (lowerUnipotent t * c2 x) =
          (f : GL (Fin 2) F → ℂ) (lowerUnipotent t)
        rw [c2_mul_lowerUnipotent, principalSeriesSubspace_zero_mk_mul]
        exact (ht t).symm
      · change (f : GL (Fin 2) F → ℂ) (weylSwap F * c2 x) =
          (f : GL (Fin 2) F → ℂ) (weylSwap F)
        rw [c2_mul_weylSwap, principalSeriesSubspace_zero_mk_mul]
        exact hw.symm
  let K := LinearMap.ker (principalSeriesRep F hε m 0 (c2 x) - LinearMap.id)
  have hker_mem : ∀ f, f ∈ K ↔ principalSeriesRep F hε m 0 (c2 x) f = f := fun f ↦ by
    simp [K, sub_eq_zero]
  by_cases hx : muChar F hε m x = 1
  · let Hstep : AddSubgroup F := AddSubgroup.zmultiples ((x : F)⁻¹)
    have hadd_ord : addOrderOf ((x : F)⁻¹) = p := by
      refine (addOrderOf_eq_iff hp_pos).mpr ⟨by simp [nsmul_eq_mul, p, CharP.cast_eq_zero],
        fun k hk_lt hk_pos hk0 ↦ ?_⟩
      rw [nsmul_eq_mul] at hk0
      have hk_ne : (k : F) ≠ 0 := by
        intro h0
        have hdvd : p ∣ k := (CharP.cast_eq_zero_iff F p k).mp h0
        exact absurd (Nat.le_of_dvd hk_pos hdvd) (not_le_of_gt hk_lt)
      exact inv_ne_zero x.ne_zero ((mul_eq_zero.mp hk0).resolve_left hk_ne)
    have hcard_Hstep : Fintype.card Hstep = p := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, hadd_ord]
    have hcard_quot : Fintype.card (F ⧸ Hstep) = Fintype.card F / p := by
      have hmul := AddSubgroup.card_mul_index Hstep
      rw [Nat.card_eq_fintype_card, hcard_Hstep, AddSubgroup.index_eq_card,
        Nat.card_eq_fintype_card (α := F), Nat.card_eq_fintype_card (α := F ⧸ Hstep)] at hmul
      have hdiv := Nat.div_mul_cancel hp_dvd_q
      nlinarith
    have hstep_inv : ∀ (f : K) (a b : F),
        (QuotientAddGroup.leftRel Hstep).r a b → (E f.1).1 a = (E f.1).1 b := by
      intro f a b hab
      rw [QuotientAddGroup.leftRel_apply] at hab
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hab
      have hstep : ∀ (n : ℕ) (u : F), (E f.1).1 (u + n • (x : F)⁻¹) = (E f.1).1 u := by
        intro n u
        induction n with
        | zero => simp
        | succ n ih =>
          rw [succ_nsmul, ← add_assoc]
          have hf := ((hfixed_iff f.1).mp ((hker_mem f.1).mp f.2)).1 (u + n • (x : F)⁻¹)
          simp only [hx, Units.val_one, one_mul] at hf
          rw [← hf, ih]
      have hstepZ : ∀ (k : ℤ) (u : F), (E f.1).1 (u + k • (x : F)⁻¹) = (E f.1).1 u := by
        intro k u
        have : NeZero p := ⟨hp_pos.ne'⟩
        have hn : k • (x : F)⁻¹ = (k : ZMod p).val • (x : F)⁻¹ := by
          have hdvd : (p : ℤ) ∣ k - ((k : ZMod p).val : ℤ) := by
            rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
            simp
          obtain ⟨q, hq⟩ := hdvd
          have hdiff : (k - ((k : ZMod p).val : ℤ)) • (x : F)⁻¹ = 0 := by
            rw [zsmul_eq_mul, hq, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul,
              zero_mul]
          rw [← natCast_zsmul, zsmul_eq_mul, zsmul_eq_mul]
          rw [zsmul_eq_mul] at hdiff
          push_cast at hdiff
          rw [sub_mul] at hdiff
          push_cast
          exact sub_eq_zero.mp hdiff
        rw [hn]
        exact hstep (k : ZMod p).val u
      have hb_eq : b = a + (-a + b) := by abel
      have hmem : -a + b = k • (x : F)⁻¹ := hk.symm
      conv_rhs => rw [hb_eq, hmem]
      exact (hstepZ k a).symm
    let L : K ≃ₗ[ℂ] ((F ⧸ Hstep) → ℂ) × ℂ :=
      { toFun := fun f ↦
          (Quotient.lift (E f.1).1 (fun a b hab ↦ hstep_inv f a b hab), (E f.1).2)
        invFun := fun q ↦
          ⟨E.symm (fun t ↦ q.1 (QuotientAddGroup.mk t), q.2), by
            rw [hker_mem, hfixed_iff]
            simp only [LinearEquiv.apply_symm_apply, hx, Units.val_one, one_mul, and_true]
            intro t
            have hmk : QuotientAddGroup.mk (t + (x : F)⁻¹) =
                (QuotientAddGroup.mk t : F ⧸ Hstep) := by
              rw [QuotientAddGroup.eq, neg_add_eq_sub, sub_add_cancel_left]
              exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples _)
            rw [hmk]⟩
        left_inv := fun f ↦ Subtype.ext (E.injective (by
          dsimp only
          rw [LinearEquiv.apply_symm_apply]
          ext t <;> rfl))
        right_inv := fun ⟨g, c⟩ ↦ by
          ext q
          · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
            change (E (E.symm _)).1 t = g (QuotientAddGroup.mk t)
            simp
          · change (E (E.symm _)).2 = c
            simp
        map_add' := fun f₁ f₂ ↦ by
          ext q
          · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
            change (E (f₁.1 + f₂.1)).1 t = (E f₁.1).1 t + (E f₂.1).1 t
            simp
          · change (E (f₁.1 + f₂.1)).2 = (E f₁.1).2 + (E f₂.1).2
            simp
        map_smul' := fun c f ↦ by
          ext q
          · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
            change (E (c • f.1)).1 t = c * (E f.1).1 t
            simp
          · change (E (c • f.1)).2 = c * (E f.1).2
            simp }
    rw [eta_def, LinearEquiv.finrank_eq L, Module.finrank_prod, Module.finrank_pi,
      Module.finrank_self, hcard_quot, hx, one_one, mul_one]
  · have hne : (muChar F hε m x : ℂ) ≠ 1 := mt (fun h ↦ Units.ext h) hx
    have hx_p_ne : (muChar F hε m (x ^ p) : ℂ) ≠ 1 := by
      intro h
      exact hx (hpow_p_one_iff.mp (Units.ext h))
    have hker : K = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      obtain ⟨ht, hw⟩ := (hfixed_iff f).mp ((hker_mem f).mp hf)
      have hw0 : (E f).2 = 0 := by
        have hmul : ((muChar F hε m x : ℂ) - 1) * (E f).2 = 0 := by linear_combination -hw
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
      have ht_pow : ∀ (n : ℕ) (u : F),
          (E f).1 u = (muChar F hε m x : ℂ) ^ n * (E f).1 (u + n • (x : F)⁻¹) := by
        intro n u
        induction n generalizing u with
        | zero => simp
        | succ n ih =>
          rw [ih u, ht (u + n • (x : F)⁻¹), succ_nsmul, ← add_assoc, pow_succ]
          ring
      have ht0 : ∀ u : F, (E f).1 u = 0 := by
        intro u
        have hstep := ht_pow p u
        have hp_zero : p • (x : F)⁻¹ = 0 := by simp [nsmul_eq_mul, p, CharP.cast_eq_zero]
        rw [hp_zero, add_zero, ← Units.val_pow_eq_pow_val, ← map_pow] at hstep
        have hmul : ((muChar F hε m (x ^ p) : ℂ) - 1) * (E f).1 u = 0 := by
          linear_combination -hstep
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx_p_ne)
      apply E.injective
      ext t
      · exact ht0 t
      · exact hw0
    change Module.finrank ℂ K = (Fintype.card F / p + 1) * one (muChar F hε m x)
    rw [hker, finrank_bot, one_of_ne_one hx, mul_zero]

/-- Evaluation of `eta` on the split semisimple class `c3 x y`:
`η(c3 x y) = one (μ_m x) + one (μ_m y) + gcd(log_ε(x / y), q - 1) * one (μ_m(x ^ o₁(x, y)))`. -/
theorem eta_c3 (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (m : ℤ) (x y : Fˣ) :
    eta (principalSeriesRep F hε m 0) (c3 x y) =
      one (muChar F hε m x) + one (muChar F hε m y) +
        Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (Fintype.card F - 1) *
          one (muChar F hε m (x ^ o1 hε x y)) := by
  classical
  let E := t1LinearEquiv F hε m
  let E3 : principalSeriesSubspace F hε m 0 ≃ₗ[ℂ] ℂ × (Fˣ → ℂ) × ℂ :=
    E.trans
      { toFun := fun p ↦ (p.1 0, fun u : Fˣ ↦ p.1 u, p.2)
        invFun := fun q ↦ (fun t ↦ if ht : t = 0 then q.1 else q.2.1 (Units.mk0 t ht), q.2.2)
        left_inv := fun ⟨v, c⟩ ↦ by
          ext t
          · dsimp only
            split_ifs with ht
            · subst ht; rfl
            · rfl
          · rfl
        right_inv := fun ⟨c0, g, cw⟩ ↦ by
          ext u
          · simp
          · dsimp only
            split_ifs with hu0
            · exact absurd hu0 u.ne_zero
            · congr 1; exact Units.ext rfl
          · rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hE3_0 : ∀ f : principalSeriesSubspace F hε m 0,
      (E3 f).1 = (f : GL (Fin 2) F → ℂ) (lowerUnipotent 0) :=
    fun f ↦ t1LinearEquiv_apply_fst F hε m f 0
  have hE3_u : ∀ (f : principalSeriesSubspace F hε m 0) (u : Fˣ),
      (E3 f).2.1 u = (f : GL (Fin 2) F → ℂ) (lowerUnipotent (u : F)) :=
    fun f u ↦ t1LinearEquiv_apply_fst F hε m f (u : F)
  have hE3_w : ∀ f : principalSeriesSubspace F hε m 0,
      (E3 f).2.2 = (f : GL (Fin 2) F → ℂ) (weylSwap F) :=
    fun f ↦ t1LinearEquiv_apply_snd F hε m f
  have hfixed_iff : ∀ f : principalSeriesSubspace F hε m 0,
      principalSeriesRep F hε m 0 (c3 x y) f = f ↔
        (E3 f).1 = (muChar F hε m x : ℂ) * (E3 f).1 ∧
          (∀ u : Fˣ, (E3 f).2.1 u = (muChar F hε m x : ℂ) * (E3 f).2.1 (u * (x / y))) ∧
          (E3 f).2.2 = (muChar F hε m y : ℂ) * (E3 f).2.2 := by
    intro f
    constructor
    · intro hf
      refine ⟨?_, fun u ↦ ?_, ?_⟩
      · have h1 := congrFun (congrArg (fun φ : principalSeriesSubspace F hε m 0 ↦
            (φ : GL (Fin 2) F → ℂ)) hf) (lowerUnipotent 0)
        rw [coe_principalSeriesRep_apply, c3_mul_lowerUnipotent, zero_mul, zero_mul,
          principalSeriesSubspace_zero_mk_mul] at h1
        rw [hE3_0]
        exact h1.symm
      · have h1 := congrFun (congrArg (fun φ : principalSeriesSubspace F hε m 0 ↦
            (φ : GL (Fin 2) F → ℂ)) hf) (lowerUnipotent (u : F))
        rw [coe_principalSeriesRep_apply, c3_mul_lowerUnipotent,
          principalSeriesSubspace_zero_mk_mul] at h1
        rw [hE3_u, hE3_u]
        simpa only [Units.val_mul, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val,
          div_eq_mul_inv, mul_assoc] using h1.symm
      · have h1 := congrFun (congrArg (fun φ : principalSeriesSubspace F hε m 0 ↦
            (φ : GL (Fin 2) F → ℂ)) hf) (weylSwap F)
        rw [coe_principalSeriesRep_apply, c3_mul_weylSwap,
          principalSeriesSubspace_zero_mk_mul] at h1
        rw [hE3_w]
        exact h1.symm
    · rintro ⟨h0, hu, hw⟩
      apply E.injective
      ext t
      · change (f : GL (Fin 2) F → ℂ) (lowerUnipotent t * c3 x y) =
          (f : GL (Fin 2) F → ℂ) (lowerUnipotent t)
        rw [c3_mul_lowerUnipotent, principalSeriesSubspace_zero_mk_mul]
        rcases eq_or_ne t 0 with rfl | ht0
        · rw [hE3_0] at h0
          simpa only [zero_mul] using h0.symm
        · have h' := hu (Units.mk0 t ht0)
          rw [hE3_u, hE3_u] at h'
          simpa only [Units.val_mk0, Units.val_mul, Units.val_div_eq_div_val,
            Units.val_inv_eq_inv_val, div_eq_mul_inv, mul_assoc] using h'.symm
      · change (f : GL (Fin 2) F → ℂ) (weylSwap F * c3 x y) =
          (f : GL (Fin 2) F → ℂ) (weylSwap F)
        rw [c3_mul_weylSwap, principalSeriesSubspace_zero_mk_mul]
        rw [hE3_w] at hw
        exact hw.symm
  let K := LinearMap.ker (principalSeriesRep F hε m 0 (c3 x y) - LinearMap.id)
  let S0 := fixedLineSubmodule (muChar F hε m x)
  let S1 := cyclicMulFixedSubmodule (x / y) (muChar F hε m x)
  let S2 := fixedLineSubmodule (muChar F hε m y)
  let L : K ≃ₗ[ℂ] S0 × S1 × S2 :=
    { toFun := fun f ↦
        (⟨(E3 f.1).1, ((hfixed_iff f.1).mp (sub_eq_zero.mp f.2)).1⟩,
         ⟨(E3 f.1).2.1, ((hfixed_iff f.1).mp (sub_eq_zero.mp f.2)).2.1⟩,
         ⟨(E3 f.1).2.2, ((hfixed_iff f.1).mp (sub_eq_zero.mp f.2)).2.2⟩)
      invFun := fun q ↦
        ⟨E3.symm (q.1.1, q.2.1.1, q.2.2.1), by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, hfixed_iff]
          simp only [LinearEquiv.apply_symm_apply]
          exact ⟨q.1.2, q.2.1.2, q.2.2.2⟩⟩
      left_inv := fun f ↦ Subtype.ext (E3.injective (by simp))
      right_inv := fun ⟨a, b, c⟩ ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcyc := finrank_cyclicMulFixedSubmodule ε hε (x / y) (muChar F hε m x)
  rw [Fintype.card_units, ← o1_def hε x y, ← map_pow] at hcyc
  rw [eta_def, LinearEquiv.finrank_eq L, Module.finrank_prod, Module.finrank_prod,
    finrank_fixedLineSubmodule, hcyc, finrank_fixedLineSubmodule]
  ring

/-- Evaluation of `eta` on the elliptic-torus element `c4 ε z`:
`η(c4 ε z) = gcd(log_ω(z), q + 1) * one (μ_m(ε ^ o₂(z)))`. -/
theorem eta_c4 (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    (m : ℤ) (z : (Kq F ε)ˣ) :
    eta (principalSeriesRep F hε m 0) (c4 ε z) =
      Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1) *
        one (muChar F hε m (ε ^ o2 hω z)) := by
  classical
  let ιF : Fˣ →* (Kq F ε)ˣ := Units.map (algebraMap F (Kq F ε) : F →* Kq F ε)
  have hιF_inj : Function.Injective ιF := Units.map_injective (algebraMap F (Kq F ε)).injective
  let H_F : Subgroup (Kq F ε)ˣ := ιF.range
  let Q := (Kq F ε)ˣ ⧸ H_F
  let q_gen : Q := QuotientGroup.mk ω
  have hQ_cyc : ∀ q : Q, q ∈ Subgroup.zpowers q_gen := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hω u)
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    rw [← QuotientGroup.mk_zpow, hk]
  have hcard_Q : Fintype.card Q = Fintype.card F + 1 := by
    have hmul := Subgroup.card_mul_index H_F
    have hcard_HF : Nat.card H_F = Fintype.card F - 1 := by
      have heqv : Fˣ ≃ H_F :=
        Equiv.ofBijective (fun a : Fˣ ↦ (⟨ιF a, ⟨a, rfl⟩⟩ : H_F))
          ⟨fun a b h ↦ hιF_inj (congrArg Subtype.val h),
           fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
      rw [← Nat.card_congr heqv, Nat.card_units, Nat.card_eq_fintype_card]
    have hcard_Kq : Nat.card (Kq F ε)ˣ = Fintype.card F ^ 2 - 1 := by
      rw [Nat.card_units, Nat.card_eq_fintype_card, card_kq]
    have hsq : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
      rw [sq, mul_self_tsub_one, mul_comm]
    rw [hcard_HF, hcard_Kq, hsq, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card (α := Q)] at hmul
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hlog_Q : ∀ u : (Kq F ε)ˣ,
      TauCeti.cyclicLog q_gen hQ_cyc (QuotientGroup.mk u) =
        TauCeti.cyclicLog ω hω u % (Fintype.card F + 1) := by
    intro u
    have hq_hom : (QuotientGroup.mk' H_F) ω = q_gen ^ 1 := by simp [q_gen]
    simpa [one_mul, orderOf_eq_card_of_forall_mem_zpowers hQ_cyc, Nat.card_eq_fintype_card,
      hcard_Q] using TauCeti.cyclicLog_map ω hω (QuotientGroup.mk' H_F) hQ_cyc hq_hom u
  have hwelldef : ∀ (f : principalSeriesSubspace F hε m 0) (u₁ u₂ : (Kq F ε)ˣ),
      (QuotientGroup.leftRel H_F).r u₁ u₂ →
        ((lambdaChar F ε hω m u₁)⁻¹ : ℂ) * (f : GL (Fin 2) F → ℂ) (thetaHom ε u₁) =
        ((lambdaChar F ε hω m u₂)⁻¹ : ℂ) * (f : GL (Fin 2) F → ℂ) (thetaHom ε u₂) := by
    intro f u₁ u₂ hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    obtain ⟨a, ha⟩ := hrel
    have hu2 : u₂ = u₁ * ιF a := by
      have : u₁⁻¹ * u₂ = ιF a := ha.symm
      rw [← this]; group
    rw [hu2]
    rw [map_mul (lambdaChar F ε hω m), map_mul (thetaHom ε), thetaHom_unitsMap_algebraMap]
    have hscal : Matrix.GeneralLinearGroup.scalar (Fin 2) a = TauCeti.GL2Borel.mk a a 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, TauCeti.GL2Borel.coe_mk]
    have hcomm : thetaHom ε u₁ * TauCeti.GL2Borel.mk a a 0 =
        TauCeti.GL2Borel.mk a a 0 * thetaHom ε u₁ := by
      rw [← hscal]; exact (Matrix.GeneralLinearGroup.scalar_commute a (thetaHom ε u₁)).symm
    rw [hscal, hcomm, principalSeriesSubspace_zero_mk_mul,
      lambdaChar_unitsMap_eq_muChar hε hω hωε, Units.val_mul, mul_inv_rev]
    have hinv : ((muChar F hε m a : ℂ)⁻¹) * (muChar F hε m a : ℂ) = 1 :=
      inv_mul_cancel₀ (Units.ne_zero _)
    calc
      ((lambdaChar F ε hω m u₁ : ℂ)⁻¹) * (f : GL (Fin 2) F → ℂ) (thetaHom ε u₁)
          = ((lambdaChar F ε hω m u₁ : ℂ)⁻¹) *
              (((muChar F hε m a : ℂ)⁻¹) * (muChar F hε m a : ℂ)) *
              (f : GL (Fin 2) F → ℂ) (thetaHom ε u₁) := by rw [hinv, mul_one]
      _ = ((muChar F hε m a : ℂ)⁻¹) * ((lambdaChar F ε hω m u₁ : ℂ)⁻¹) *
            ((muChar F hε m a : ℂ) * (f : GL (Fin 2) F → ℂ) (thetaHom ε u₁)) := by ring
  let hT2 := isBorelTransversal_transversalT2 F hω
  let eT2 := transversalLinearEquiv F hε m hT2
  have hT2_u : ∀ g : transversalT2 F ε ω, ∃! u : (Kq F ε)ˣ, g.1 = thetaHom ε u := by
    rintro ⟨g, i, _, rfl⟩
    exact ⟨ω ^ (i : ℕ), rfl, fun u hu ↦ thetaHom_injective ε hu.symm⟩
  let u_of_T2 : transversalT2 F ε ω → (Kq F ε)ˣ := fun g ↦ (hT2_u g).choose
  have hu_of_T2 : ∀ g : transversalT2 F ε ω, g.1 = thetaHom ε (u_of_T2 g) :=
    fun g ↦ (hT2_u g).choose_spec.1
  let EQ : principalSeriesSubspace F hε m 0 ≃ₗ[ℂ] (Q → ℂ) :=
    { toFun := fun f ↦ Quotient.lift (fun u ↦ ((lambdaChar F ε hω m u : ℂ)⁻¹) *
        (f : GL (Fin 2) F → ℂ) (thetaHom ε u)) (fun a b hab ↦ hwelldef f a b hab)
      invFun := fun ψ ↦ eT2.symm (fun g ↦
        (lambdaChar F ε hω m (u_of_T2 g) : ℂ) * ψ (QuotientGroup.mk (u_of_T2 g)))
      left_inv := fun f ↦ eT2.injective (funext fun g ↦ by
        have heval : eT2 (eT2.symm fun g ↦ (lambdaChar F ε hω m (u_of_T2 g) : ℂ) *
            (Quotient.lift (fun u ↦ ((lambdaChar F ε hω m u : ℂ)⁻¹) *
              (f : GL (Fin 2) F → ℂ) (thetaHom ε u)) (fun a b hab ↦ hwelldef f a b hab)
              (QuotientGroup.mk (u_of_T2 g)))) g =
            (lambdaChar F ε hω m (u_of_T2 g) : ℂ) *
              ((lambdaChar F ε hω m (u_of_T2 g) : ℂ)⁻¹ *
                (f : GL (Fin 2) F → ℂ) (thetaHom ε (u_of_T2 g))) :=
          congrFun (eT2.apply_symm_apply _) g
        change eT2 (eT2.symm _) g = eT2 f g
        rw [heval, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
        dsimp only [eT2]
        rw [transversalLinearEquiv_apply, ← hu_of_T2 g])
      right_inv := fun ψ ↦ funext fun q ↦ by
        obtain ⟨i, hi⟩ : ∃ i : Fin (Fintype.card F + 1), q = QuotientGroup.mk (ω ^ (i : ℕ)) := by
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hQ_cyc q)
          have hord_Q : orderOf q_gen = Fintype.card F + 1 := by
            rw [orderOf_eq_card_of_forall_mem_zpowers hQ_cyc, Nat.card_eq_fintype_card, hcard_Q]
          have h1 : 0 < Fintype.card F + 1 := Nat.succ_pos _
          let n := (k % ((Fintype.card F + 1 : ℕ) : ℤ)).toNat
          have hk_mod : k = (k % ((Fintype.card F + 1 : ℕ) : ℤ)) +
              ((Fintype.card F + 1 : ℕ) : ℤ) * (k / ((Fintype.card F + 1 : ℕ) : ℤ)) :=
            (Int.emod_add_mul_ediv k ((Fintype.card F + 1 : ℕ) : ℤ)).symm
          have hnonneg : 0 ≤ k % ((Fintype.card F + 1 : ℕ) : ℤ) :=
            Int.emod_nonneg k (Int.natCast_ne_zero.mpr h1.ne')
          have hlt : n < Fintype.card F + 1 := by
            have := Int.emod_lt_of_pos k (by positivity : (0 : ℤ) < ((Fintype.card F + 1 : ℕ) : ℤ))
            omega
          have hq_pow : q_gen ^ ((Fintype.card F + 1 : ℕ) : ℤ) = 1 := by
            rw [zpow_natCast, ← hord_Q, pow_orderOf_eq_one]
          refine ⟨⟨n, hlt⟩, ?_⟩
          rw [← hk]
          conv_lhs =>
            rw [hk_mod, zpow_add, zpow_mul, hq_pow, one_zpow, mul_one,
              ← Int.toNat_of_nonneg hnonneg, zpow_natCast]
          rw [← QuotientGroup.mk_pow]
        subst hi
        let g : transversalT2 F ε ω := ⟨thetaHom ε (ω ^ (i : ℕ)), ⟨i, Set.mem_univ _, rfl⟩⟩
        have hu_eq : u_of_T2 g = ω ^ (i : ℕ) :=
          ((hT2_u g).choose_spec.2 (ω ^ (i : ℕ)) rfl).symm
        have heval : ((eT2.symm (fun g ↦ (lambdaChar F ε hω m (u_of_T2 g) : ℂ) *
            ψ (QuotientGroup.mk (u_of_T2 g))) : principalSeriesSubspace F hε m 0) :
            GL (Fin 2) F → ℂ) g.1 =
            (lambdaChar F ε hω m (u_of_T2 g) : ℂ) * ψ (QuotientGroup.mk (u_of_T2 g)) :=
          congrFun (eT2.apply_symm_apply (fun g ↦
            (lambdaChar F ε hω m (u_of_T2 g) : ℂ) * ψ (QuotientGroup.mk (u_of_T2 g)))) g
        change ((lambdaChar F ε hω m (ω ^ (i : ℕ)) : ℂ)⁻¹) * _ = _
        rw [heval, hu_eq, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
      map_add' := fun f₁ f₂ ↦ funext fun q ↦ by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        change ((lambdaChar F ε hω m u : ℂ)⁻¹) * ((f₁ : GL (Fin 2) F → ℂ) (thetaHom ε u) +
          (f₂ : GL (Fin 2) F → ℂ) (thetaHom ε u)) =
          ((lambdaChar F ε hω m u : ℂ)⁻¹) * (f₁ : GL (Fin 2) F → ℂ) (thetaHom ε u) +
          ((lambdaChar F ε hω m u : ℂ)⁻¹) * (f₂ : GL (Fin 2) F → ℂ) (thetaHom ε u)
        ring
      map_smul' := fun c f ↦ funext fun q ↦ by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        change ((lambdaChar F ε hω m u : ℂ)⁻¹) * (c * (f : GL (Fin 2) F → ℂ) (thetaHom ε u)) =
          c * (((lambdaChar F ε hω m u : ℂ)⁻¹) * (f : GL (Fin 2) F → ℂ) (thetaHom ε u))
        ring }
  have hfixed_iff : ∀ f : principalSeriesSubspace F hε m 0,
      principalSeriesRep F hε m 0 (c4 ε z) f = f ↔
        ∀ q : Q, EQ f q = (lambdaChar F ε hω m z : ℂ) * EQ f (q * QuotientGroup.mk z) := by
    intro f
    constructor
    · intro hf q
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      have h1 := congrFun (congrArg (fun φ : principalSeriesSubspace F hε m 0 ↦
          (φ : GL (Fin 2) F → ℂ)) hf) (thetaHom ε u)
      rw [coe_principalSeriesRep_apply, c4_def, ← map_mul] at h1
      change ((lambdaChar F ε hω m u : ℂ)⁻¹) * (f : GL (Fin 2) F → ℂ) (thetaHom ε u) =
        (lambdaChar F ε hω m z : ℂ) *
          (((lambdaChar F ε hω m (u * z) : ℂ)⁻¹) * (f : GL (Fin 2) F → ℂ) (thetaHom ε (u * z)))
      rw [h1, map_mul (lambdaChar F ε hω m), Units.val_mul, mul_inv_rev]
      have hzz : (lambdaChar F ε hω m z : ℂ) * ((lambdaChar F ε hω m z : ℂ)⁻¹) = 1 :=
        mul_inv_cancel₀ (Units.ne_zero _)
      calc
        ((lambdaChar F ε hω m u : ℂ)⁻¹) * (f : GL (Fin 2) F → ℂ) (thetaHom ε u)
            = ((lambdaChar F ε hω m z : ℂ) * ((lambdaChar F ε hω m z : ℂ)⁻¹)) *
                (((lambdaChar F ε hω m u : ℂ)⁻¹) * (f : GL (Fin 2) F → ℂ) (thetaHom ε u)) := by
              rw [hzz, one_mul]
        _ = (lambdaChar F ε hω m z : ℂ) * (((lambdaChar F ε hω m z : ℂ)⁻¹) *
              ((lambdaChar F ε hω m u : ℂ)⁻¹) * (f : GL (Fin 2) F → ℂ) (thetaHom ε u)) := by
            ring
    · intro hq
      apply eT2.injective
      ext g
      let u := u_of_T2 g
      have hgu : g.1 = thetaHom ε u := hu_of_T2 g
      have hqu := hq (QuotientGroup.mk u)
      change ((lambdaChar F ε hω m u : ℂ)⁻¹) * (f : GL (Fin 2) F → ℂ) (thetaHom ε u) =
        (lambdaChar F ε hω m z : ℂ) *
          (((lambdaChar F ε hω m (u * z) : ℂ)⁻¹) * (f : GL (Fin 2) F → ℂ) (thetaHom ε (u * z)))
        at hqu
      rw [map_mul (lambdaChar F ε hω m), Units.val_mul, mul_inv_rev] at hqu
      rw [transversalLinearEquiv_apply, transversalLinearEquiv_apply]
      change (f : GL (Fin 2) F → ℂ) (g.1 * c4 ε z) = (f : GL (Fin 2) F → ℂ) g.1
      rw [hgu, c4_def, ← map_mul]
      have hmul := congrArg (fun w : ℂ ↦ (lambdaChar F ε hω m u : ℂ) * w) hqu
      have hu1 : (lambdaChar F ε hω m u : ℂ) * ((lambdaChar F ε hω m u : ℂ)⁻¹) = 1 :=
        mul_inv_cancel₀ (Units.ne_zero _)
      have hz1 : (lambdaChar F ε hω m z : ℂ) * ((lambdaChar F ε hω m z : ℂ)⁻¹) = 1 :=
        mul_inv_cancel₀ (Units.ne_zero _)
      calc
        (f : GL (Fin 2) F → ℂ) (thetaHom ε (u * z))
            = (lambdaChar F ε hω m u : ℂ) * ((lambdaChar F ε hω m u : ℂ)⁻¹) *
              ((lambdaChar F ε hω m z : ℂ) * ((lambdaChar F ε hω m z : ℂ)⁻¹)) *
              (f : GL (Fin 2) F → ℂ) (thetaHom ε (u * z)) := by rw [hu1, hz1, one_mul, one_mul]
        _ = (lambdaChar F ε hω m u : ℂ) * ((lambdaChar F ε hω m z : ℂ) *
              (((lambdaChar F ε hω m z : ℂ)⁻¹) * ((lambdaChar F ε hω m u : ℂ)⁻¹) *
                (f : GL (Fin 2) F → ℂ) (thetaHom ε (u * z)))) := by ring
        _ = (lambdaChar F ε hω m u : ℂ) * (((lambdaChar F ε hω m u : ℂ)⁻¹) *
              (f : GL (Fin 2) F → ℂ) (thetaHom ε u)) := hmul.symm
        _ = (f : GL (Fin 2) F → ℂ) (thetaHom ε u) := by rw [← mul_assoc, hu1, one_mul]
  let K := LinearMap.ker (principalSeriesRep F hε m 0 (c4 ε z) - LinearMap.id)
  let S := cyclicMulFixedSubmodule (QuotientGroup.mk z : Q) (lambdaChar F ε hω m z)
  let L : K ≃ₗ[ℂ] S :=
    { toFun := fun f ↦ ⟨EQ f.1, (hfixed_iff f.1).mp (sub_eq_zero.mp f.2)⟩
      invFun := fun φ ↦ ⟨EQ.symm φ.1, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, hfixed_iff,
          LinearEquiv.apply_symm_apply]
        exact φ.2⟩
      left_inv := fun f ↦ Subtype.ext (EQ.injective (by simp))
      right_inv := fun φ ↦ Subtype.ext (EQ.apply_symm_apply φ.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add EQ _ _)
      map_smul' := fun c f ↦ Subtype.ext (map_smul EQ c f.1) }
  have hcyc := finrank_cyclicMulFixedSubmodule q_gen hQ_cyc (QuotientGroup.mk z : Q)
    (lambdaChar F ε hω m z)
  have hgcd_mod : Nat.gcd (TauCeti.cyclicLog ω hω z % (Fintype.card F + 1)) (Fintype.card F + 1) =
      Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1) := by
    simpa [Nat.gcd_comm] using (Nat.gcd_rec (Fintype.card F + 1) (TauCeti.cyclicLog ω hω z)).symm
  rw [hcard_Q, hlog_Q z, hgcd_mod] at hcyc
  have hchar_pow : lambdaChar F ε hω m z ^
      ((Fintype.card F + 1) / Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1)) =
      muChar F hε m (ε ^ o2 hω z) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, coe_lambdaChar_apply, ← zpow_natCast,
      ← zpow_mul, map_pow, Units.val_pow_eq_pow_val, coe_muChar_generator]
    have hmul_o2 : (TauCeti.cyclicLog ω hω z) *
        ((Fintype.card F + 1) / Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1)) =
        (Fintype.card F + 1) * o2 hω z := by
      rw [← lcm_cyclicLog_card_add_one hω z, Nat.lcm]
      have hdvd : Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1) ∣ Fintype.card F + 1 :=
        Nat.gcd_dvd_right _ _
      exact (Nat.mul_div_assoc _ hdvd).symm
    have hexp : m * (TauCeti.cyclicLog ω hω z : ℤ) *
        (((Fintype.card F + 1) / Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1) : ℕ) : ℤ) =
        ((Fintype.card F + 1 : ℕ) : ℤ) * (m * (o2 hω z : ℤ)) := by
      have hZ : (TauCeti.cyclicLog ω hω z : ℤ) *
          (((Fintype.card F + 1) /
            Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1) : ℕ) : ℤ) =
          ((Fintype.card F + 1 : ℕ) : ℤ) * (o2 hω z : ℤ) := by
        exact_mod_cast hmul_o2
      linear_combination m * hZ
    rw [hexp, zpow_mul, zpow_natCast, xi_pow_card_add_one, zpow_mul, zpow_natCast]
  rw [eta_def, LinearEquiv.finrank_eq L, hcyc, hchar_pow]

end EtaComputation

section DerangementsAndSubgroupH

private theorem cyclicLog_div_dvd_iff_modEq {F : Type*} [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (hℓ : ℓ ∣ Fintype.card F - 1) (x y : Fˣ) :
    ℓ ∣ TauCeti.cyclicLog ε hε (x / y) ↔
      TauCeti.cyclicLog ε hε x ≡ TauCeti.cyclicLog ε hε y [MOD ℓ] := by
  have hord : ℓ ∣ orderOf ε := (orderOf_generator_units hε).symm ▸ hℓ
  have hmul : (x / y) * y = x := div_mul_cancel x y
  have hadd : (TauCeti.cyclicLog ε hε (x / y) + TauCeti.cyclicLog ε hε y) % (Fintype.card F - 1) =
      TauCeti.cyclicLog ε hε x := by
    conv_rhs => rw [← hmul]
    rw [TauCeti.cyclicLog_mul, orderOf_generator_units hε]
  have hmod : (TauCeti.cyclicLog ε hε (x / y) + TauCeti.cyclicLog ε hε y) ≡
      TauCeti.cyclicLog ε hε x [MOD ℓ] := by
    have hq1 : TauCeti.cyclicLog ε hε (x / y) + TauCeti.cyclicLog ε hε y ≡
        (TauCeti.cyclicLog ε hε (x / y) + TauCeti.cyclicLog ε hε y) %
          (Fintype.card F - 1) [MOD ℓ] :=
      (Nat.mod_modEq _ (Fintype.card F - 1)).symm.of_dvd hℓ
    rwa [hadd] at hq1
  constructor
  · intro hdvd
    have hz : TauCeti.cyclicLog ε hε (x / y) ≡ 0 [MOD ℓ] := Nat.modEq_zero_iff_dvd.mpr hdvd
    exact (hmod.symm.trans (hz.add_right _)).trans (by simp [Nat.ModEq.refl])
  · intro hxy
    have hdvd_diff : ℓ ∣ TauCeti.cyclicLog ε hε (x / y) + TauCeti.cyclicLog ε hε y -
        TauCeti.cyclicLog ε hε y := by
      have h1 : TauCeti.cyclicLog ε hε (x / y) + TauCeti.cyclicLog ε hε y ≡
          TauCeti.cyclicLog ε hε y [MOD ℓ] := hmod.trans hxy
      exact (Nat.modEq_iff_dvd' (Nat.le_add_left _ _)).mp h1.symm
    simpa [Nat.add_sub_cancel] using hdvd_diff

/-- Characterization of `eta = 0` on central elements `c1 x`:
`η(c1 x) = 0` iff `¬ ℓ ∣ log_ε(x)`. -/
theorem eta_c1_eq_zero_iff (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hℓm_not : ¬ ℓ ∣ m) (hfactor : Fintype.card F - 1 = ℓ * m) (x : Fˣ) :
    eta (principalSeriesRep F hε (m : ℤ) 0) (c1 x) = 0 ↔
      ¬ ℓ ∣ TauCeti.cyclicLog ε hε x := by
  rw [eta_c1, mul_eq_zero, Nat.add_eq_zero_iff]
  simp only [Nat.succ_ne_zero, and_false, false_or, one_eq_zero_iff, ne_eq, muChar_eq_one_iff]
  have hfactorZ : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor
    exact hfactor
  rw [hfactorZ]
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact absurd (dvd_zero ℓ) hℓm_not
    · omega
  have h1 : (ℓ : ℤ) * (m : ℤ) ∣ (m : ℤ) * (TauCeti.cyclicLog ε hε x : ℤ) ↔
      (ℓ : ℤ) ∣ (TauCeti.cyclicLog ε hε x : ℤ) := by
    rw [mul_comm (m : ℤ)]
    exact Int.mul_dvd_mul_iff_right (by positivity)
  rw [h1]
  exact not_congr Int.natCast_dvd_natCast

/-- Characterization of `eta = 0` on Jordan-block elements `c2 x`:
`η(c2 x) = 0` iff `¬ ℓ ∣ log_ε(x)`. -/
theorem eta_c2_eq_zero_iff (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ}
    (hℓm_not : ¬ ℓ ∣ m) (hfactor : Fintype.card F - 1 = ℓ * m) (x : Fˣ) :
    eta (principalSeriesRep F hε (m : ℤ) 0) (c2 x) = 0 ↔
      ¬ ℓ ∣ TauCeti.cyclicLog ε hε x := by
  rw [eta_c2, mul_eq_zero, Nat.add_eq_zero_iff]
  simp only [Nat.succ_ne_zero, and_false, false_or, one_eq_zero_iff, ne_eq, muChar_eq_one_iff]
  have hfactorZ : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor
    exact hfactor
  rw [hfactorZ]
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact absurd (dvd_zero ℓ) hℓm_not
    · omega
  have h1 : (ℓ : ℤ) * (m : ℤ) ∣ (m : ℤ) * (TauCeti.cyclicLog ε hε x : ℤ) ↔
      (ℓ : ℤ) ∣ (TauCeti.cyclicLog ε hε x : ℤ) := by
    rw [mul_comm (m : ℤ)]
    exact Int.mul_dvd_mul_iff_right (by positivity)
  rw [h1]
  exact not_congr Int.natCast_dvd_natCast

/-- Characterization of `eta = 0` on split semisimple elements `c3 x y`:
`η(c3 x y) = 0` iff `log_ε(x) ≡ log_ε(y) [MOD ℓ]` and `¬ ℓ ∣ log_ε(x)`. -/
theorem eta_c3_eq_zero_iff (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ)
    (hℓm_not : ¬ ℓ ∣ m) (hfactor : Fintype.card F - 1 = ℓ * m) (x y : Fˣ) :
    eta (principalSeriesRep F hε (m : ℤ) 0) (c3 x y) = 0 ↔
      TauCeti.cyclicLog ε hε x ≡ TauCeti.cyclicLog ε hε y [MOD ℓ] ∧
        ¬ ℓ ∣ TauCeti.cyclicLog ε hε x := by
  rw [eta_c3 F hε (m : ℤ) x y]
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact absurd (dvd_zero ℓ) hℓm_not
    · omega
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hgcd_pos : 0 < Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (Fintype.card F - 1) :=
    Nat.gcd_pos_of_pos_right _ (by omega)
  have hfactorZ : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor
    exact hfactor
  have hmu_eq_one : ∀ u : Fˣ, muChar F hε (m : ℤ) u = 1 ↔ ℓ ∣ TauCeti.cyclicLog ε hε u := by
    intro u
    rw [muChar_eq_one_iff, hfactorZ, mul_comm (m : ℤ)]
    exact (Int.mul_dvd_mul_iff_right (by positivity : (m : ℤ) ≠ 0)).trans Int.natCast_dvd_natCast
  have h3 : muChar F hε (m : ℤ) (x ^ o1 hε x y) = 1 ↔
      ¬ (TauCeti.cyclicLog ε hε x ≡ TauCeti.cyclicLog ε hε y [MOD ℓ] ∧
        ¬ ℓ ∣ TauCeti.cyclicLog ε hε x) := by
    rw [map_pow, ← Units.val_eq_one, Units.val_pow_eq_pow_val, ← zpow_natCast,
      coe_muChar_apply, ← zpow_mul, (isPrimitiveRoot_zeta F).zpow_eq_one_iff_dvd, hfactor]
    have hcast : ((ℓ * m : ℕ) : ℤ) = (ℓ : ℤ) * (m : ℤ) := by push_cast; rfl
    have ho1_eq : (o1 hε x y : ℤ) * (Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (ℓ * m) : ℤ) =
        (ℓ : ℤ) * (m : ℤ) := by
      have := o1_mul_gcd hε x y
      rw [hfactor] at this
      exact_mod_cast this
    have hdvd_iff : (ℓ : ℤ) * (m : ℤ) ∣
        ((m : ℤ) * (TauCeti.cyclicLog ε hε x : ℤ)) * (o1 hε x y : ℤ) ↔
        (Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (ℓ * m) : ℤ) ∣
          (m : ℤ) * (TauCeti.cyclicLog ε hε x : ℤ) := by
      have ho_pos : (0 : ℤ) < o1 hε x y := by exact_mod_cast o1_pos hε x y
      constructor
      · intro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hmul : (Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (ℓ * m) : ℤ) * k *
            (o1 hε x y : ℤ) =
            ((m : ℤ) * (TauCeti.cyclicLog ε hε x : ℤ)) * (o1 hε x y : ℤ) := by
          calc
            (Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (ℓ * m) : ℤ) * k * (o1 hε x y : ℤ)
                = ((o1 hε x y : ℤ) *
                    (Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (ℓ * m) : ℤ)) * k := by
                  ring
            _ = (ℓ : ℤ) * (m : ℤ) * k := by rw [ho1_eq]
            _ = _ := hk.symm
        exact (mul_right_cancel₀ ho_pos.ne' hmul).symm
      · intro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc
          ((m : ℤ) * (TauCeti.cyclicLog ε hε x : ℤ)) * (o1 hε x y : ℤ)
              = ((Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (ℓ * m) : ℤ) * k) * (o1 hε x y : ℤ) := by
                rw [hk]
          _ = ((o1 hε x y : ℤ) * (Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (ℓ * m) : ℤ)) * k := by
                ring
          _ = (ℓ : ℤ) * (m : ℤ) * k := by rw [ho1_eq]
    rw [hcast, hdvd_iff]
    norm_cast
    by_cases hdiv : ℓ ∣ TauCeti.cyclicLog ε hε (x / y)
    · have hmod : TauCeti.cyclicLog ε hε x ≡ TauCeti.cyclicLog ε hε y [MOD ℓ] :=
        (cyclicLog_div_dvd_iff_modEq hε ℓ ⟨m, hfactor⟩ x y).mp hdiv
      have hgcd : Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (ℓ * m) =
          ℓ * Nat.gcd (TauCeti.cyclicLog ε hε (x / y) / ℓ) m := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdiv, Nat.gcd_mul_left]
      rw [hgcd]
      have hcop : Nat.Coprime ℓ m := hℓ_prime.coprime_iff_not_dvd.mpr hℓm_not
      have hcop_gcd : Nat.Coprime ℓ (Nat.gcd (TauCeti.cyclicLog ε hε (x / y) / ℓ) m) :=
        hcop.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      constructor
      · intro hdvd ⟨_, hnot⟩
        have hℓ_dvd : ℓ ∣ m * TauCeti.cyclicLog ε hε x := (dvd_mul_right ℓ _).trans hdvd
        exact hnot ((hℓ_prime.dvd_mul.mp hℓ_dvd).resolve_left hℓm_not)
      · intro hnot
        have hℓ_x : ℓ ∣ TauCeti.cyclicLog ε hε x := by tauto
        have hdvd_g : Nat.gcd (TauCeti.cyclicLog ε hε (x / y) / ℓ) m ∣ m := Nat.gcd_dvd_right _ _
        exact hcop_gcd.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hℓ_x m)
          (dvd_mul_of_dvd_left hdvd_g _)
    · have hnot_mod : ¬ TauCeti.cyclicLog ε hε x ≡ TauCeti.cyclicLog ε hε y [MOD ℓ] := by
        rwa [← cyclicLog_div_dvd_iff_modEq hε ℓ ⟨m, hfactor⟩ x y]
      have hcop : Nat.Coprime ℓ (TauCeti.cyclicLog ε hε (x / y)) :=
        hℓ_prime.coprime_iff_not_dvd.mpr hdiv
      have hgcd : Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (ℓ * m) =
          Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) m := by
        rw [Nat.gcd_comm, hcop.gcd_mul_left_cancel m, Nat.gcd_comm]
      rw [hgcd]
      have hdvd_m : Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) m ∣ m := Nat.gcd_dvd_right _ _
      exact iff_of_true (dvd_mul_of_dvd_left hdvd_m _) (fun h ↦ hnot_mod h.1)
  constructor
  · intro h0
    have hsum0 : one (muChar F hε (m : ℤ) (x ^ o1 hε x y)) = 0 := by
      have : Nat.gcd (TauCeti.cyclicLog ε hε (x / y)) (Fintype.card F - 1) *
          one (muChar F hε (m : ℤ) (x ^ o1 hε x y)) = 0 := by omega
      exact (mul_eq_zero.mp this).resolve_left hgcd_pos.ne'
    exact not_not.mp ((not_congr h3).mp (one_eq_zero_iff.mp hsum0))
  · rintro ⟨hxy_mod, hnot_x⟩
    have hnot_y : ¬ ℓ ∣ TauCeti.cyclicLog ε hε y := by
      intro hy
      exact hnot_x (Nat.dvd_iff_mod_eq_zero.mpr (hxy_mod.trans (Nat.modEq_zero_iff_dvd.mpr hy)))
    have hx0 : one (muChar F hε (m : ℤ) x) = 0 :=
      one_eq_zero_iff.mpr (mt (hmu_eq_one x).mp hnot_x)
    have hy0 : one (muChar F hε (m : ℤ) y) = 0 :=
      one_eq_zero_iff.mpr (mt (hmu_eq_one y).mp hnot_y)
    have ho0 : one (muChar F hε (m : ℤ) (x ^ o1 hε x y)) = 0 :=
      one_eq_zero_iff.mpr (mt h3.mp (not_not.mpr ⟨hxy_mod, hnot_x⟩))
    rw [hx0, hy0, ho0, mul_zero, add_zero, add_zero]

/-- Characterization of `eta = 0` on elliptic-torus elements `c4 ε z`:
`η(c4 ε z) = 0` iff `¬ ℓ ∣ log_ω(z)`. -/
theorem eta_c4_eq_zero_iff (F : Type) [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) (z : (Kq F ε)ˣ) :
    eta (principalSeriesRep F hε (m : ℤ) 0) (c4 ε z) = 0 ↔
      ¬ ℓ ∣ TauCeti.cyclicLog ω hω z := by
  rw [eta_c4 F hε hω hωε (m : ℤ) z, mul_eq_zero]
  have hgcd_pos : 0 < Nat.gcd (TauCeti.cyclicLog ω hω z) (Fintype.card F + 1) :=
    Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)
  have hfactorZ : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor
    exact hfactor
  simp only [hgcd_pos.ne', false_or, one_eq_zero_iff, ne_eq, muChar_eq_one_iff,
    TauCeti.cyclicLog_pow, orderOf_generator_units hε, hfactor, hfactorZ]
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact absurd (dvd_zero ℓ) hℓm_not
    · omega
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hℓ_not_q1 : ¬ ℓ ∣ Fintype.card F + 1 := by
    intro hdvd
    have hq1_dvd : ℓ ∣ Fintype.card F - 1 := ⟨m, hfactor⟩
    have h2_eq : (Fintype.card F + 1) - (Fintype.card F - 1) = 2 := by omega
    have hℓ_2 : ℓ ∣ 2 := h2_eq ▸ Nat.dvd_sub hdvd hq1_dvd
    have hℓ_ne_2 : ℓ ≠ 2 := by
      rintro rfl
      exact absurd hℓ_odd (by decide)
    exact hℓ_ne_2 ((Nat.dvd_prime Nat.prime_two).mp hℓ_2 |>.resolve_left hℓ_prime.ne_one)
  have hmod_dvd : ℓ ∣ o2 hω z % (ℓ * m) ↔ ℓ ∣ o2 hω z :=
    Nat.dvd_mod_iff (dvd_mul_right ℓ m)
  have ho2_dvd : ℓ ∣ o2 hω z ↔ ℓ ∣ TauCeti.cyclicLog ω hω z := by
    have hmul := o2_mul_gcd hω z
    rw [← hmul]
    constructor
    · exact fun h ↦ dvd_mul_of_dvd_left h _
    · intro hdvd
      exact (hℓ_prime.dvd_mul.mp hdvd).resolve_right (fun h ↦
        hℓ_not_q1 (h.trans (Nat.gcd_dvd_right _ _)))
  have hdiv_int : (ℓ : ℤ) * (m : ℤ) ∣ (m : ℤ) * ((o2 hω z % (ℓ * m) : ℕ) : ℤ) ↔
      ℓ ∣ o2 hω z % (ℓ * m) := by
    rw [mul_comm (m : ℤ)]
    exact (Int.mul_dvd_mul_iff_right (by positivity : (m : ℤ) ≠ 0)).trans Int.natCast_dvd_natCast
  rw [hdiv_int, hmod_dvd, ho2_dvd]

/-- Every element of `H = detKerSubgroup F hε ℓ hdvd` fixes at least a `1`-dimensional subspace
of `V_{m, 0}`: `1 ≤ η(g)` for all `g ∈ H`. -/
theorem one_le_eta_of_mem_detKerSubgroup (F : Type) [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) {g : GL (Fin 2) F}
    (hg : g ∈ detKerSubgroup F hε ℓ ⟨m, hfactor⟩) :
    1 ≤ eta (principalSeriesRep F hε (m : ℤ) 0) g := by
  have : Fact (¬ IsSquare (ε : F)) := fact_not_isSquare_generator hF hε
  obtain ⟨ω, hω, hωε⟩ := exists_generator_norm_eq hε
  have hdet_dvd : ℓ ∣ TauCeti.cyclicLog ε hε (Matrix.GeneralLinearGroup.det g) := hg
  have hℓ_ne_two : ℓ ≠ 2 := by rintro rfl; exact absurd hℓ_odd (by decide)
  rcases exists_isConj_paperNormalForm ε g with
    ⟨x, hconj⟩ | ⟨x, hconj⟩ | ⟨x, y, _, hconj⟩ | ⟨z, _, hconj⟩
  · rw [eta_of_isConj _ hconj]
    have hdet : Matrix.GeneralLinearGroup.det (c1 x) = Matrix.GeneralLinearGroup.det g :=
      isConj_iff_eq.mp (Matrix.GeneralLinearGroup.det.map_isConj hconj.symm)
    have hx2_dvd : ℓ ∣ TauCeti.cyclicLog ε hε (x ^ 2) := by rwa [← det_c1, hdet]
    have hx_dvd : ℓ ∣ TauCeti.cyclicLog ε hε x := by
      have hsq : TauCeti.cyclicLog ε hε (x ^ 2) = (2 * TauCeti.cyclicLog ε hε x) % orderOf ε := by
        rw [sq, TauCeti.cyclicLog_mul, two_mul]
      have hord : ℓ ∣ orderOf ε := (orderOf_generator_units hε).symm ▸ ⟨m, hfactor⟩
      have h2x : ℓ ∣ 2 * TauCeti.cyclicLog ε hε x := by
        rwa [hsq, Nat.dvd_mod_iff hord] at hx2_dvd
      exact (hℓ_prime.dvd_mul.mp h2x).resolve_left (fun h ↦
        hℓ_ne_two ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hℓ_prime.ne_one))
    have hne : eta (principalSeriesRep F hε (m : ℤ) 0) (c1 x) ≠ 0 := by
      rw [ne_eq, eta_c1_eq_zero_iff F hε hℓm_not hfactor x]
      exact not_not.mpr hx_dvd
    omega
  · rw [eta_of_isConj _ hconj]
    have hdet : Matrix.GeneralLinearGroup.det (c2 x) = Matrix.GeneralLinearGroup.det g :=
      isConj_iff_eq.mp (Matrix.GeneralLinearGroup.det.map_isConj hconj.symm)
    have hx2_dvd : ℓ ∣ TauCeti.cyclicLog ε hε (x ^ 2) := by rwa [← det_c2, hdet]
    have hx_dvd : ℓ ∣ TauCeti.cyclicLog ε hε x := by
      have hsq : TauCeti.cyclicLog ε hε (x ^ 2) = (2 * TauCeti.cyclicLog ε hε x) % orderOf ε := by
        rw [sq, TauCeti.cyclicLog_mul, two_mul]
      have hord : ℓ ∣ orderOf ε := (orderOf_generator_units hε).symm ▸ ⟨m, hfactor⟩
      have h2x : ℓ ∣ 2 * TauCeti.cyclicLog ε hε x := by
        rwa [hsq, Nat.dvd_mod_iff hord] at hx2_dvd
      exact (hℓ_prime.dvd_mul.mp h2x).resolve_left (fun h ↦
        hℓ_ne_two ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hℓ_prime.ne_one))
    have hne : eta (principalSeriesRep F hε (m : ℤ) 0) (c2 x) ≠ 0 := by
      rw [ne_eq, eta_c2_eq_zero_iff F hε hℓm_not hfactor x]
      exact not_not.mpr hx_dvd
    omega
  · rw [eta_of_isConj _ hconj]
    have hdet : Matrix.GeneralLinearGroup.det (c3 x y) = Matrix.GeneralLinearGroup.det g :=
      isConj_iff_eq.mp (Matrix.GeneralLinearGroup.det.map_isConj hconj.symm)
    have hxy_dvd : ℓ ∣ TauCeti.cyclicLog ε hε (x * y) := by rwa [← det_c3, hdet]
    have hord : ℓ ∣ orderOf ε := (orderOf_generator_units hε).symm ▸ ⟨m, hfactor⟩
    have hsum : ℓ ∣ TauCeti.cyclicLog ε hε x + TauCeti.cyclicLog ε hε y := by
      rwa [TauCeti.cyclicLog_mul, Nat.dvd_mod_iff hord] at hxy_dvd
    have hne : eta (principalSeriesRep F hε (m : ℤ) 0) (c3 x y) ≠ 0 := by
      rw [ne_eq, eta_c3_eq_zero_iff F hε hℓ_prime hℓm_not hfactor x y]
      rintro ⟨hmod, hnot_x⟩
      have hmod2 : TauCeti.cyclicLog ε hε x + TauCeti.cyclicLog ε hε y ≡
          2 * TauCeti.cyclicLog ε hε x [MOD ℓ] := by
        simpa [two_mul] using (Nat.ModEq.refl _).add hmod.symm
      have h2x : ℓ ∣ 2 * TauCeti.cyclicLog ε hε x :=
        Nat.modEq_zero_iff_dvd.mp (hmod2.symm.trans (Nat.modEq_zero_iff_dvd.mpr hsum))
      exact hnot_x ((hℓ_prime.dvd_mul.mp h2x).resolve_left (fun h ↦
        hℓ_ne_two ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hℓ_prime.ne_one)))
    omega
  · rw [eta_of_isConj _ hconj]
    have hdet : Matrix.GeneralLinearGroup.det (c4 ε z) = Matrix.GeneralLinearGroup.det g :=
      isConj_iff_eq.mp (Matrix.GeneralLinearGroup.det.map_isConj hconj.symm)
    have hnorm_dvd : ℓ ∣ TauCeti.cyclicLog ε hε (TauCeti.Algebra.normUnits F z) := by
      rwa [← det_c4, hdet]
    have hord_q1 : ℓ ∣ Fintype.card F - 1 := ⟨m, hfactor⟩
    have hz_dvd : ℓ ∣ TauCeti.cyclicLog ω hω z := by
      rwa [cyclicLog_normUnits_kq hε hω hωε z, Nat.dvd_mod_iff hord_q1] at hnorm_dvd
    have hne : eta (principalSeriesRep F hε (m : ℤ) 0) (c4 ε z) ≠ 0 := by
      rw [ne_eq, eta_c4_eq_zero_iff F hε hω hωε hℓ_prime hℓ_odd hℓm_not hfactor z]
      exact not_not.mpr hz_dvd
    omega

/-- The subgroup `H = detKerSubgroup F hε ℓ ⟨m, hfactor⟩` is `1`-intersecting (hence `(H, H)` is
cross-`1`-intersecting) with respect to `principalSeriesRep F hε (m : ℤ) 0`. -/
theorem crossIntersecting_detKerSubgroup (F : Type) [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    CrossIntersecting (principalSeriesRep F hε (m : ℤ) 0) 1
      (detKerSubgroup F hε ℓ ⟨m, hfactor⟩ : Set (GL (Fin 2) F))
      (detKerSubgroup F hε ℓ ⟨m, hfactor⟩ : Set (GL (Fin 2) F)) := by
  rw [crossIntersecting_iff_eta]
  intro g₁ hg₁ g₂ hg₂
  have hmem : g₂⁻¹ * g₁ ∈ detKerSubgroup F hε ℓ ⟨m, hfactor⟩ :=
    (detKerSubgroup F hε ℓ ⟨m, hfactor⟩).mul_mem
      ((detKerSubgroup F hε ℓ ⟨m, hfactor⟩).inv_mem hg₂) hg₁
  exact one_le_eta_of_mem_detKerSubgroup F hF hε hℓ_prime hℓ_odd hℓm_not hfactor hmem

end DerangementsAndSubgroupH

end Papers.arxiv_2604_01953
