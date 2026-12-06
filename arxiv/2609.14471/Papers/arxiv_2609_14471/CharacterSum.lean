module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471v4, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized

import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.LFunctions.GranvilleSoundararajan
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Conditional GRH Character-Twisted Prime Sum for `arXiv:2609.14471v4`

This module formalizes Appendix A `Lemma A.6` of
`conditional_paper_v4.tex`, bounding the character-twisted prime sum $\Psi(X, r, n)$ under
`GeneralizedRiemannHypothesis`, together with unconditionalized companions applying the registered
Dirichlet GRH pillar (`PaperLib.DirichletCharacter.generalizedRiemannHypothesis`).

## Main declarations

- `Papers.arxiv_2609_14471.psiCharTwist`:
  The twisted prime sum
  $\Psi(X, r, n) = \sum_{\ell \in (\mathbb{Z}/r\mathbb{Z})^\ast}
    e_r(\ell n) \sum_{1 \le m \le X} \Lambda(m)\,e_r(-\ell m)$.
- `Papers.arxiv_2609_14471.exists_psiCharTwist_bound_of_grh`,
  `Papers.arxiv_2609_14471.exists_psiCharTwist_bound`:
  Conditional (standard Lean axioms) and Dirichlet-GRH unconditionalized asymptotic
  $\|\Psi(X, r, n) - \frac{\mu(r)}{\varphi(r)} c_r(n) X\| \le
    C\,r\,\sqrt{X}\,(\log(rX))^2$ for all $X \ge 2$ and $r \ge 1$.
- `Papers.arxiv_2609_14471.exists_psiCharTwist_bound_nonneg_of_grh`,
  `Papers.arxiv_2609_14471.exists_psiCharTwist_bound_nonneg`:
  All-$X \ge 0$ variants using $(\log(2 r \max X 1))^2$, covering the empty cutoff regime
  $0 \le X < 2$ needed in Section 3.

## Source correspondence

- `conditional_paper_v4.tex`, Appendix A,
  `\label{lem: character sum}` (lines 1572–1621).

## Formalization Notes

None. Note that for $0 \le X < 2$ (where $\Psi(X, r, n) = 0$) and $r = X = 1$, $\log(rX) = 0$,
so `exists_psiCharTwist_bound_of_grh` is stated for $X \ge 2$ while
`exists_psiCharTwist_bound_nonneg_of_grh` handles all $X \ge 0$ via $\log(2 r \max X 1)$.
-/

@[expose] public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-- The character-twisted prime sum
$\Psi(X, r, n) = \sum_{u \in (\mathbb{Z}/r\mathbb{Z})^\times} e_r(u n)
\sum_{1 \le m \le \lfloor X \rfloor_+} \Lambda(m)\,e_r(-u m)$. -/
noncomputable def psiCharTwist (X : ℝ) (r : ℕ) [NeZero r] (n : ℤ) : ℂ :=
  ∑ u : (ZMod r)ˣ,
    ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r)) *
      ∑ m ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.vonMangoldt m : ℂ) *
          ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r)))

/-- Definitional expansion of `psiCharTwist`. -/
theorem psiCharTwist_def (X : ℝ) (r : ℕ) [NeZero r] (n : ℤ) :
    psiCharTwist X r n =
      ∑ u : (ZMod r)ˣ,
        ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r)) *
          ∑ m ∈ Finset.Icc 1 ⌊X⌋₊,
            (ArithmeticFunction.vonMangoldt m : ℂ) *
              ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r))) :=
  rfl

/-- Equivalence between `psiCharTwist` and the coprime-representative `stdExp` sum. -/
theorem psiCharTwist_eq_sum_coprime (X : ℝ) (r : ℕ) [NeZero r] (n : ℤ) :
    psiCharTwist X r n =
      ∑ ℓ ∈ (Finset.range r).filter (Nat.Coprime · r),
        CircleMethod.stdExp ((ℓ : ℝ) * (n : ℝ) / r) *
          ∑ m ∈ Finset.Icc 1 ⌊X⌋₊,
            (ArithmeticFunction.vonMangoldt m : ℂ) *
              CircleMethod.stdExp (-((ℓ : ℝ) * (m : ℝ) / r)) := by
  have hterm (u : (ZMod r)ˣ) :
      ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r)) *
          (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt m : ℂ) *
            ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r)))) =
        CircleMethod.stdExp (((u : ZMod r).val : ℝ) * (n : ℝ) / r) *
          ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt m : ℂ) *
            CircleMethod.stdExp (-(((u : ZMod r).val : ℝ) * (m : ℝ) / r)) := by
    have hn_eq : ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r)) =
        CircleMethod.stdExp (((u : ZMod r).val : ℝ) * (n : ℝ) / r) := by
      have hcast : (((((u : ZMod r).val : ℤ) * n : ℤ) : ℝ) / r) =
          ((u : ZMod r).val : ℝ) * (n : ℝ) / r := by push_cast; ring
      rw [← hcast, CircleMethod.stdExp_div_eq_stdAddChar]
      simp
    rw [hn_eq]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_eq : ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r))) =
        CircleMethod.stdExp (-(((u : ZMod r).val : ℝ) * (m : ℝ) / r)) := by
      have hcast : (((-(((u : ZMod r).val : ℤ) * (m : ℤ)) : ℤ) : ℝ) / r) =
          -(((u : ZMod r).val : ℝ) * (m : ℝ) / r) := by push_cast; ring
      rw [← hcast, CircleMethod.stdExp_div_eq_stdAddChar]
      simp
    rw [hm_eq]
  simp_rw [psiCharTwist_def, hterm]
  refine Finset.sum_bij (fun (u : (ZMod r)ˣ) _ ↦ (u : ZMod r).val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro u _
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt (u : ZMod r), ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  · intro u₁ _ u₂ _ h
    exact Units.ext (ZMod.val_injective r h)
  · intro ℓ hℓ
    rw [Finset.mem_filter, Finset.mem_range] at hℓ
    have hu : IsUnit (ℓ : ZMod r) := (ZMod.isUnit_iff_coprime ℓ r).mpr hℓ.2
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨u, Finset.mem_univ u, ?_⟩
    rw [hu_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hℓ.1]

/-- For `X < 1`, `psiCharTwist X r n = 0`. -/
theorem psiCharTwist_of_lt_one {X : ℝ} (hX : X < 1) (r : ℕ) [NeZero r] (n : ℤ) :
    psiCharTwist X r n = 0 := by
  have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr hX
  simp [psiCharTwist_def, hfl]

/-- For `X < 2`, `psiCharTwist X r n = 0` since `vonMangoldt 1 = 0`. -/
theorem psiCharTwist_of_lt_two {X : ℝ} (hX : X < 2) (r : ℕ) [NeZero r] (n : ℤ) :
    psiCharTwist X r n = 0 := by
  by_cases hX1 : X < 1
  · exact psiCharTwist_of_lt_one hX1 r n
  · push Not at hX1
    have hfl : ⌊X⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast hX1, by norm_num; exact hX⟩
    simp [psiCharTwist_def, hfl]

private lemma norm_dirichletChar_eq_one_of_isUnit {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) {y : ZMod m} (hy : IsUnit y) :
    ‖ψ y‖ = 1 := by
  have hpow : (ψ y) ^ Fintype.card (ZMod m)ˣ = 1 := by
    rw [← map_pow, ← hy.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
      map_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

private lemma dirichletChar_inv_apply_of_isUnit {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) {y : ZMod m} (hy : IsUnit y) :
    ψ⁻¹ y = ψ y⁻¹ := by
  have hnorm : ‖ψ y‖ = 1 := norm_dirichletChar_eq_one_of_isUnit ψ hy
  have hne : ψ y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : ψ⁻¹ y * ψ y = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hy]
  have h2 : ψ y⁻¹ * ψ y = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit y hy, map_one]
  exact h1.trans h2.symm

private lemma star_dirichletChar_eq_inv_of_isUnit {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) {y : ZMod m} (hy : IsUnit y) :
    star (ψ y) = ψ y⁻¹ := by
  have hnorm : ‖ψ y‖ = 1 := norm_dirichletChar_eq_one_of_isUnit ψ hy
  have hne : ψ y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : star (ψ y) * ψ y = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]
    norm_num
  have h2 : ψ y⁻¹ * ψ y = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit y hy, map_one]
  exact h1.trans h2.symm

private lemma norm_stdAddChar_eq_one {r : ℕ} [NeZero r] (t : ZMod r) :
    ‖ZMod.stdAddChar t‖ = 1 := by
  have hcast : CircleMethod.stdExp ((t.val : ℝ) / r) = ZMod.stdAddChar t := by
    have hc : (((t.val : ℤ) : ℝ) / r) = (t.val : ℝ) / r := by push_cast; rfl
    rw [← hc, CircleMethod.stdExp_div_eq_stdAddChar]
    simp
  rw [← hcast, CircleMethod.norm_stdExp]

private lemma sum_dirichletChar_inv_mul_eq {r : ℕ} [NeZero r]
    (t : ZMod r) (x : (ZMod r)ˣ) :
    ∑ χ : DirichletCharacter ℂ r, χ⁻¹ t * χ (x : ZMod r) =
      if t = (x : ZMod r) then (r.totient : ℂ) else 0 := by
  by_cases ht : IsUnit t
  · have hsum := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ht (x : ZMod r)
    refine (Finset.sum_congr rfl fun χ _ ↦ ?_).trans hsum
    rw [dirichletChar_inv_apply_of_isUnit χ ht]
  · have hne : t ≠ (x : ZMod r) := fun h ↦ ht (h ▸ x.isUnit)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    refine Finset.sum_eq_zero fun χ _ ↦ ?_
    rw [MulChar.map_nonunit _ ht, zero_mul]

private lemma stdAddChar_eq_inv_totient_mul_sum_gaussSum {r : ℕ} [NeZero r]
    (x : (ZMod r)ˣ) :
    ZMod.stdAddChar (x : ZMod r) =
      (r.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ r, gaussSum χ⁻¹ ZMod.stdAddChar * χ (x : ZMod r) := by
  have htot_ne : (r.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  have hsum :
      ∑ χ : DirichletCharacter ℂ r, gaussSum χ⁻¹ ZMod.stdAddChar * χ (x : ZMod r) =
        (r.totient : ℂ) * ZMod.stdAddChar (x : ZMod r) := by
    simp_rw [gaussSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ t : ZMod r, ∑ χ : DirichletCharacter ℂ r,
            (χ⁻¹ t * ZMod.stdAddChar t) * χ (x : ZMod r)
        = ∑ t : ZMod r, ZMod.stdAddChar t *
            ∑ χ : DirichletCharacter ℂ r, χ⁻¹ t * χ (x : ZMod r) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ by ring
      _ = ∑ t : ZMod r, ZMod.stdAddChar t *
            (if t = (x : ZMod r) then (r.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [sum_dirichletChar_inv_mul_eq t x]
      _ = (r.totient : ℂ) * ZMod.stdAddChar (x : ZMod r) := by
          simp [mul_comm]
  rw [hsum, inv_mul_cancel_left₀ htot_ne]

private lemma sum_norm_sq_gaussSum_eq {r : ℕ} [NeZero r] :
    ∑ χ : DirichletCharacter ℂ r, ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 = (r.totient : ℝ) ^ 2 := by
  have hc : ((∑ χ : DirichletCharacter ℂ r, ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) =
      ((r.totient : ℝ) ^ 2 : ℂ) := by
    push_cast
    have hnorm : ∀ χ : DirichletCharacter ℂ r,
        (‖gaussSum χ⁻¹ ZMod.stdAddChar‖ : ℂ) ^ 2 =
          ∑ t₁ : ZMod r, ∑ t₂ : ZMod r,
            star (χ⁻¹ t₁ * ZMod.stdAddChar t₁) * (χ⁻¹ t₂ * ZMod.stdAddChar t₂) := by
      intro χ
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      simp_rw [gaussSum, map_sum, ← Complex.star_def, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    calc ∑ t₁ : ZMod r, ∑ χ : DirichletCharacter ℂ r, ∑ t₂ : ZMod r,
            star (χ⁻¹ t₁ * ZMod.stdAddChar t₁) * (χ⁻¹ t₂ * ZMod.stdAddChar t₂)
        = ∑ t₁ : ZMod r, ∑ t₂ : ZMod r,
            star (ZMod.stdAddChar t₁) * ZMod.stdAddChar t₂ *
              ∑ χ : DirichletCharacter ℂ r, star (χ⁻¹ t₁) * χ⁻¹ t₂ := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [star_mul']
          ring
      _ = ∑ t₁ : ZMod r, ∑ t₂ : ZMod r,
            star (ZMod.stdAddChar t₁) * ZMod.stdAddChar t₂ *
              (if IsUnit t₁ ∧ t₁ = t₂ then (r.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
          congr 1
          by_cases ht₁ : IsUnit t₁
          · have hinv : ∑ χ : DirichletCharacter ℂ r, star (χ⁻¹ t₁) * χ⁻¹ t₂ =
                ∑ ψ : DirichletCharacter ℂ r, ψ t₁⁻¹ * ψ t₂ := by
              refine Fintype.sum_equiv (Equiv.inv (DirichletCharacter ℂ r)) _ _ fun χ ↦ ?_
              rw [star_dirichletChar_eq_inv_of_isUnit χ⁻¹ ht₁]
              rfl
            rw [hinv, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ht₁ t₂]
            by_cases heq : t₁ = t₂
            · subst heq
              rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
                ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨ht₁, rfl⟩))]
            · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (heq h)),
                ite_eq_right_iff.mpr (fun h ↦ False.elim (heq h.2))]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ht₁ h.1))]
            refine Finset.sum_eq_zero fun χ _ ↦ ?_
            rw [MulChar.map_nonunit _ ht₁, star_zero, zero_mul]
      _ = ∑ t₁ : ZMod r, if IsUnit t₁ then (r.totient : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          by_cases ht₁ : IsUnit t₁
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht₁)),
              Finset.sum_eq_single t₁
                (fun t₂ _ hne ↦ by
                  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h.2.symm)), mul_zero])
                (fun h ↦ absurd (Finset.mem_univ t₁) h),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨ht₁, rfl⟩))]
            have h1 : star (ZMod.stdAddChar t₁) * ZMod.stdAddChar t₁ =
                ((‖ZMod.stdAddChar t₁‖ ^ 2 : ℝ) : ℂ) := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
              rfl
            rw [h1, norm_stdAddChar_eq_one, one_pow, Complex.ofReal_one, one_mul]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ht₁ h))]
            refine Finset.sum_eq_zero fun t₂ _ ↦ ?_
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ht₁ h.1)), mul_zero]
      _ = ∑ _u : (ZMod r)ˣ, (r.totient : ℂ) := by
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun (u : (ZMod r)ˣ) _ ↦ (u : ZMod r)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
          · intro u₁ _ u₂ _ h; exact Units.ext h
          · intro t ht
            obtain ⟨u, hu⟩ := (Finset.mem_filter.mp ht).2
            exact ⟨u, Finset.mem_univ u, hu⟩
      _ = ((r.totient : ℝ) ^ 2 : ℂ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
          push_cast; ring
  exact_mod_cast hc

private lemma sum_norm_sq_char_stdAddChar_eq {r : ℕ} [NeZero r] (n : ℤ) :
    ∑ χ : DirichletCharacter ℂ r,
        ‖∑ u : (ZMod r)ˣ, χ (u : ZMod r) * ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r))‖ ^ 2 =
      (r.totient : ℝ) ^ 2 := by
  have hc :
      ((∑ χ : DirichletCharacter ℂ r,
        ‖∑ u : (ZMod r)ˣ,
          χ (u : ZMod r) * ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r))‖ ^ 2 : ℝ) : ℂ) =
      ((r.totient : ℝ) ^ 2 : ℂ) := by
    push_cast
    have hnorm : ∀ χ : DirichletCharacter ℂ r,
        (‖∑ u : (ZMod r)ˣ,
          χ (u : ZMod r) * ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r))‖ : ℂ) ^ 2 =
          ∑ u₁ : (ZMod r)ˣ, ∑ u₂ : (ZMod r)ˣ,
            star (χ (u₁ : ZMod r) * ZMod.stdAddChar ((u₁ : ZMod r) * (n : ZMod r))) *
              (χ (u₂ : ZMod r) * ZMod.stdAddChar ((u₂ : ZMod r) * (n : ZMod r))) := by
      intro χ
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      simp_rw [map_sum, ← Complex.star_def, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    calc ∑ u₁ : (ZMod r)ˣ, ∑ χ : DirichletCharacter ℂ r, ∑ u₂ : (ZMod r)ˣ,
            star (χ (u₁ : ZMod r) * ZMod.stdAddChar ((u₁ : ZMod r) * (n : ZMod r))) *
              (χ (u₂ : ZMod r) * ZMod.stdAddChar ((u₂ : ZMod r) * (n : ZMod r)))
        = ∑ u₁ : (ZMod r)ˣ, ∑ u₂ : (ZMod r)ˣ,
            star (ZMod.stdAddChar ((u₁ : ZMod r) * (n : ZMod r))) *
              ZMod.stdAddChar ((u₂ : ZMod r) * (n : ZMod r)) *
              ∑ χ : DirichletCharacter ℂ r, star (χ (u₁ : ZMod r)) * χ (u₂ : ZMod r) := by
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [star_mul']
          ring
      _ = ∑ u₁ : (ZMod r)ˣ, ∑ u₂ : (ZMod r)ˣ,
            star (ZMod.stdAddChar ((u₁ : ZMod r) * (n : ZMod r))) *
              ZMod.stdAddChar ((u₂ : ZMod r) * (n : ZMod r)) *
              (if u₁ = u₂ then (r.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
          congr 1
          have hsum : ∑ χ : DirichletCharacter ℂ r, star (χ (u₁ : ZMod r)) * χ (u₂ : ZMod r) =
              ∑ χ : DirichletCharacter ℂ r, χ (u₁ : ZMod r)⁻¹ * χ (u₂ : ZMod r) := by
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            rw [star_dirichletChar_eq_inv_of_isUnit χ u₁.isUnit]
          rw [hsum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ u₁.isUnit (u₂ : ZMod r)]
          by_cases heq : u₁ = u₂
          · subst heq
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
          · have hval : (u₁ : ZMod r) ≠ (u₂ : ZMod r) := fun h ↦ heq (Units.ext h)
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hval h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (heq h))]
      _ = ∑ u₁ : (ZMod r)ˣ, (r.totient : ℂ) := by
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          rw [Finset.sum_eq_single u₁
            (fun u₂ _ hne ↦ by
              rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h.symm)), mul_zero])
            (fun h ↦ absurd (Finset.mem_univ u₁) h),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
          have h1 : star (ZMod.stdAddChar ((u₁ : ZMod r) * (n : ZMod r))) *
              ZMod.stdAddChar ((u₁ : ZMod r) * (n : ZMod r)) =
                ((‖ZMod.stdAddChar ((u₁ : ZMod r) * (n : ZMod r))‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
            rfl
          rw [h1, norm_stdAddChar_eq_one, one_pow, Complex.ofReal_one, one_mul]
      _ = ((r.totient : ℝ) ^ 2 : ℂ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
          push_cast; ring
  exact_mod_cast hc

private lemma primeFactors_card_le_two_mul_log {q : ℕ} (hq : 2 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
  have h2pow : 2 ^ q.primeFactors.card ≤ q :=
    calc
      2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hlog_le : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log q := by
    have hcast : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by exact_mod_cast h2pow
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hcast
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hcard_nonneg : (0 : ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
  nlinarith

private lemma sum_vonMangoldt_not_coprime_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬ n.Coprime q, ArithmeticFunction.vonMangoldt n ≤
      2 * Real.log q * Real.log x := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · have hq2 : 2 ≤ q := by omega
    let S := Finset.filter (fun n ↦ ¬ n.Coprime q ∧ IsPrimePow n) (Finset.Ioc 0 ⌊x⌋₊)
    have hS_eq :
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬ n.Coprime q, ArithmeticFunction.vonMangoldt n) =
          ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
      symm
      refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hnot ↦ ?_)
      · simp only [S, Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, hn.2.1⟩
      · simp only [S, Finset.mem_filter] at hn hnot
        have hnotpp : ¬ IsPrimePow n := fun hpp ↦ hnot ⟨hn.1, hn.2, hpp⟩
        exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
    let B : ℕ → Finset ℕ := fun p ↦ (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).image (p ^ ·)
    have hS_sub : S ⊆ q.primeFactors.biUnion B := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨_, hn_le⟩, hncop, hpp⟩ := hn
      obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have hpq : p ∣ q := by
        by_contra hndvd
        exact hncop ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k)
      refine Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, ?_⟩, rfl⟩
      exact Nat.le_log_of_pow_le hp.one_lt hn_le
    have hdisj : (q.primeFactors : Set ℕ).PairwiseDisjoint B := by
      intro p₁ hp₁ p₂ hp₂ hpne
      dsimp only [Function.onFun]
      refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hpne ?_
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hm₁
      obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hm₂
      have hk₁_ne : k₁ ≠ 0 := by have := (Finset.mem_Icc.mp hk₁).1; omega
      have hk₂_ne : k₂ ≠ 0 := by have := (Finset.mem_Icc.mp hk₂).1; omega
      have hmin₁ : (p₁ ^ k₁).minFac = p₁ := by
        rw [Nat.pow_minFac hk₁_ne, (Nat.prime_of_mem_primeFactors hp₁).minFac_eq]
      have hmin₂ : (p₂ ^ k₂).minFac = p₂ := by
        rw [Nat.pow_minFac hk₂_ne, (Nat.prime_of_mem_primeFactors hp₂).minFac_eq]
      calc p₁ = (p₁ ^ k₁).minFac := hmin₁.symm
        _ = (p₂ ^ k₂).minFac := by rw [heq]
        _ = p₂ := hmin₂
    have hfloor_ne : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith : 1 ≤ x)).ne'
    have hx_pos : 0 ≤ x := by linarith
    have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    calc (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬ n.Coprime q, ArithmeticFunction.vonMangoldt n)
        = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := hS_eq
      _ ≤ ∑ n ∈ q.primeFactors.biUnion B, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub
            (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ p ∈ q.primeFactors, ∑ n ∈ B p, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ _p ∈ q.primeFactors, Real.log x := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
          rw [Finset.sum_image (Nat.pow_right_injective hprime.two_le).injOn]
          have hinner :
              ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), ArithmeticFunction.vonMangoldt (p ^ k) =
                (Nat.log p ⌊x⌋₊ : ℝ) * Real.log p := by
            calc ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), ArithmeticFunction.vonMangoldt (p ^ k)
                = ∑ _k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Real.log p := by
                  refine Finset.sum_congr rfl fun k hk ↦ ?_
                  have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
                  rw [ArithmeticFunction.vonMangoldt_apply_pow hk_ne,
                    ArithmeticFunction.vonMangoldt_apply_prime hprime]
              _ = (Nat.log p ⌊x⌋₊ : ℝ) * Real.log p := by simp
          rw [hinner, ← Real.log_pow]
          have hpow_le : ((p : ℝ) ^ Nat.log p ⌊x⌋₊) ≤ x := by
            calc ((p : ℝ) ^ Nat.log p ⌊x⌋₊) = ((p ^ Nat.log p ⌊x⌋₊ : ℕ) : ℝ) := by norm_cast
              _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self p hfloor_ne
              _ ≤ x := Nat.floor_le hx_pos
          have hp_pos : (0 : ℝ) < (p : ℝ) ^ Nat.log p ⌊x⌋₊ :=
            pow_pos (Nat.cast_pos.mpr hprime.pos) _
          exact Real.log_le_log hp_pos hpow_le
      _ = (q.primeFactors.card : ℝ) * Real.log x := by simp
      _ ≤ 2 * Real.log q * Real.log x :=
          mul_le_mul_of_nonneg_right (primeFactors_card_le_two_mul_log hq2) hlogx_nonneg

/-- Conditional GRH asymptotic for the character-twisted prime sum:
there is an absolute constant $C > 0$ such that under `GeneralizedRiemannHypothesis`, for every
$r \ge 1$, $X \ge 2$, and $n \in \mathbb{Z}$,
$\left\|\Psi(X, r, n) - \frac{\mu(r)}{\varphi(r)} c_r(n) X\right\| \le
  C\,r\,\sqrt{X}\,(\log(r X))^2$. -/
theorem exists_psiCharTwist_bound_of_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ (_ : GeneralizedRiemannHypothesis) (r : ℕ) [NeZero r]
      (X : ℝ) (n : ℤ), 2 ≤ X →
        ‖psiCharTwist X r n -
          ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
            (ZMod.intRamanujanSum r n : ℝ) * X : ℂ)‖ ≤
          C * (r : ℝ) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
  obtain ⟨C_th, hC_th, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_of_riemannHypothesis
  obtain ⟨C_pr, hC_pr, hprime_char⟩ :=
    DirichletCharacter.exists_norm_sum_log_prime_mul_le_of_riemannHypothesis
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≠ 1)
    rw [Real.log_inv] at h
    linarith
  refine ⟨C_th + C_pr + 16, by positivity, fun hGRH r _ X n hX ↦ ?_⟩
  classical
  have hr1 : 1 ≤ r := NeZero.pos r
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hX_pos : 0 < X := by linarith
  have hX_sqrt_ge1 : 1 ≤ Real.sqrt X := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlogX_ge : (1 / 2 : ℝ) ≤ Real.log X :=
    hlog2_half.le.trans (Real.log_le_log (by norm_num) hX)
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_natCast_nonneg r
  have hlog_eq : Real.log ((r : ℝ) * X) = Real.log (r : ℝ) + Real.log X :=
    Real.log_mul hr_pos.ne' hX_pos.ne'
  have hlogrX_ge : (1 / 2 : ℝ) ≤ Real.log ((r : ℝ) * X) := by linarith
  have htot_le : (r.totient : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
  have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
  have htot_ne : (r.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hr1).ne'
  have hIcc_eq : Finset.Icc 1 ⌊X⌋₊ = Finset.Ioc 0 ⌊X⌋₊ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  let err_nc : ℂ := ∑ u : (ZMod r)ˣ, ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r)) *
    ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬IsUnit (m : ZMod r)),
      (ArithmeticFunction.vonMangoldt m : ℂ) *
        ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r)))
  let charSum : DirichletCharacter ℂ r → ℂ := fun χ ↦
    ∑ u : (ZMod r)ˣ, χ (u : ZMod r) * ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r))
  have hdecomp : psiCharTwist X r n =
      (r.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ r,
          χ (-1 : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum χ *
            Chebyshev.psiTwist χ X + err_nc := by
    have hsplit_u : ∀ u : (ZMod r)ˣ,
        (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt m : ℂ) *
          ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r)))) =
        (r.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ r,
            χ (-1 : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar * χ (u : ZMod r) *
              Chebyshev.psiTwist χ X +
          ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬IsUnit (m : ZMod r)),
            (ArithmeticFunction.vonMangoldt m : ℂ) *
              ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r))) := by
      intro u
      rw [hIcc_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊X⌋₊)
        (fun m : ℕ ↦ IsUnit (m : ZMod r))]
      congr 1
      have hterm_unit : ∀ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ IsUnit (m : ZMod r)),
          (ArithmeticFunction.vonMangoldt m : ℂ) *
            ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r))) =
          (r.totient : ℂ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ r,
              (χ (-1 : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar * χ (u : ZMod r)) *
                ((ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod r)) := by
        intro m hm
        have hm_unit : IsUnit (m : ZMod r) := (Finset.mem_filter.mp hm).2
        let v : (ZMod r)ˣ := -u * hm_unit.unit
        have hv_val : (v : ZMod r) = -((u : ZMod r) * (m : ZMod r)) := by
          simp [v]
        rw [← hv_val, stdAddChar_eq_inv_totient_mul_sum_gaussSum v, mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        have hχv : χ (v : ZMod r) = χ (-1 : ZMod r) * χ (u : ZMod r) * χ (m : ZMod r) := by
          rw [hv_val, show -((u : ZMod r) * (m : ZMod r)) = (-1 : ZMod r) * (u : ZMod r) * m by
            ring, map_mul, map_mul]
        rw [hχv]
        ring
      rw [Finset.sum_congr rfl hterm_unit, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Chebyshev.psiTwist_def,
        ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊X⌋₊)
          (fun m : ℕ ↦ IsUnit (m : ZMod r))]
      have hzero : ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬IsUnit (m : ZMod r)),
          (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod r) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [MulChar.map_nonunit _ (Finset.mem_filter.mp hm).2, mul_zero]
      rw [hzero, add_zero]
    rw [psiCharTwist_def]
    simp_rw [hsplit_u, mul_add, Finset.sum_add_distrib]
    congr 1
    simp_rw [mul_left_comm (ZMod.stdAddChar _) (r.totient : ℂ)⁻¹ _]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    dsimp [charSum]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have herr_nc_le : ‖err_nc‖ ≤ 2 * (r : ℝ) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
    have hsum_nc :
        ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬IsUnit (m : ZMod r)),
          ArithmeticFunction.vonMangoldt m ≤ 2 * Real.log (r : ℝ) * Real.log X := by
      have hfilt : (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬IsUnit (m : ZMod r)) =
          (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬m.Coprime r) := by
        ext m; simp [ZMod.isUnit_iff_coprime]
      rw [hfilt]
      exact sum_vonMangoldt_not_coprime_le hr1 hX
    have hinner_bd : ∀ u : (ZMod r)ˣ,
        ‖ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r)) *
          ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬IsUnit (m : ZMod r)),
            (ArithmeticFunction.vonMangoldt m : ℂ) *
              ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r)))‖ ≤
          2 * Real.log (r : ℝ) * Real.log X := by
      intro u
      rw [norm_mul, norm_stdAddChar_eq_one, one_mul]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬IsUnit (m : ZMod r)),
              ‖(ArithmeticFunction.vonMangoldt m : ℂ) *
                ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r)))‖
          = ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬IsUnit (m : ZMod r)),
              ArithmeticFunction.vonMangoldt m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [norm_mul, norm_stdAddChar_eq_one, mul_one, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ ≤ 2 * Real.log (r : ℝ) * Real.log X := hsum_nc
    calc ‖err_nc‖ ≤ ∑ u : (ZMod r)ˣ, ‖ZMod.stdAddChar ((u : ZMod r) * (n : ZMod r)) *
            ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬IsUnit (m : ZMod r)),
              (ArithmeticFunction.vonMangoldt m : ℂ) *
                ZMod.stdAddChar (-((u : ZMod r) * (m : ZMod r)))‖ := norm_sum_le _ _
      _ ≤ ∑ _u : (ZMod r)ˣ, (2 * Real.log (r : ℝ) * Real.log X) :=
          Finset.sum_le_sum fun u _ ↦ hinner_bd u
      _ = (r.totient : ℝ) * (2 * Real.log (r : ℝ) * Real.log X) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (Real.log ((r : ℝ) * X)) ^ 2 := by
          have hlog_sq : 2 * Real.log (r : ℝ) * Real.log X ≤ (Real.log ((r : ℝ) * X)) ^ 2 := by
            rw [hlog_eq]; nlinarith [sq_nonneg (Real.log (r : ℝ) - Real.log X)]
          exact mul_le_mul htot_le hlog_sq (by positivity) hr_pos.le
      _ ≤ 2 * (r : ℝ) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
          have h1r : (r : ℝ) ≤ 2 * (r : ℝ) * Real.sqrt X := by nlinarith
          exact mul_le_mul_of_nonneg_right h1r (sq_nonneg _)
  have hprinc :
      ((1 : DirichletCharacter ℂ r) (-1 : ZMod r) *
        gaussSum (1 : DirichletCharacter ℂ r)⁻¹ ZMod.stdAddChar *
        charSum 1) = (ArithmeticFunction.moebius r : ℂ) * (ZMod.intRamanujanSum r n : ℂ) := by
    have hneg1 : (1 : DirichletCharacter ℂ r) (-1 : ZMod r) = 1 :=
      MulChar.one_apply isUnit_one.neg
    have hgs : gaussSum (1 : DirichletCharacter ℂ r)⁻¹ ZMod.stdAddChar =
        (ArithmeticFunction.moebius r : ℂ) := by
      rw [inv_one, DirichletCharacter.gaussSum_one_stdAddChar]
    have hcs : charSum 1 = (ZMod.intRamanujanSum r n : ℂ) := by
      dsimp [charSum]
      rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.ramanujanSum_eq_sum_units]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [MulChar.one_apply u.isUnit, one_mul, mul_comm (u : ZMod r) (n : ZMod r)]
    rw [hneg1, one_mul, hgs, hcs]
  have hpsi1_err : ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ r) X - (X : ℂ)‖ ≤
      (C_th + 6) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
    have hdiff_psi : ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ r) X - (Chebyshev.psi X : ℂ)‖ ≤
        2 * Real.log (r : ℝ) * Real.log X := by
      have hsub : Chebyshev.psiTwist (1 : DirichletCharacter ℂ r) X - (Chebyshev.psi X : ℂ) =
          -((∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬m.Coprime r),
            ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) := by
        have hpsi_split : Chebyshev.psi X =
            (∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ m.Coprime r),
              ArithmeticFunction.vonMangoldt m) +
            ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬m.Coprime r),
              ArithmeticFunction.vonMangoldt m := by
          rw [Chebyshev.psi, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊X⌋₊)
            (fun m : ℕ ↦ m.Coprime r)]
        rw [Chebyshev.psiTwist_def, hpsi_split,
          ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊X⌋₊) (fun m : ℕ ↦ m.Coprime r)]
        have h1 : ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ m.Coprime r),
            (ArithmeticFunction.vonMangoldt m : ℂ) * (1 : DirichletCharacter ℂ r) (m : ZMod r) =
            ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ m.Coprime r),
              (ArithmeticFunction.vonMangoldt m : ℂ) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hu : IsUnit (m : ZMod r) :=
            (ZMod.isUnit_iff_coprime m r).mpr (Finset.mem_filter.mp hm).2
          rw [MulChar.one_apply hu, mul_one]
        have h2 : ∑ m ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ ¬m.Coprime r),
            (ArithmeticFunction.vonMangoldt m : ℂ) * (1 : DirichletCharacter ℂ r) (m : ZMod r) =
            0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hnu : ¬IsUnit (m : ZMod r) := by
            rw [ZMod.isUnit_iff_coprime]; exact (Finset.mem_filter.mp hm).2
          rw [MulChar.map_nonunit _ hnu, mul_zero]
        rw [h1, h2, add_zero]
        push_cast
        ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
      exact sum_vonMangoldt_not_coprime_le hr1 hX
    have hpsi_th : |Chebyshev.psi X - Chebyshev.theta X| ≤
        2 * Real.sqrt X * Real.log X := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi X))]
      exact Chebyshev.psi_sub_theta_le (by linarith)
    have hth_X : |Chebyshev.theta X - X| ≤ C_th * Real.sqrt X * (Real.log X) ^ 2 := by
      have h := htheta hGRH.riemannHypothesis X hX
      simpa [Real.sqrt_eq_rpow] using h
    have hreal_c : ‖((Chebyshev.psi X : ℂ) - (X : ℂ))‖ = |Chebyshev.psi X - X| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (Chebyshev.psiTwist (1 : DirichletCharacter ℂ r) X) (Chebyshev.psi X : ℂ) (X : ℂ)
    have hlog_sq1 : 2 * Real.log (r : ℝ) * Real.log X ≤ (Real.log ((r : ℝ) * X)) ^ 2 := by
      rw [hlog_eq]; nlinarith [sq_nonneg (Real.log (r : ℝ) - Real.log X)]
    have hlog_sq2 : 2 * Real.log X ≤ 4 * (Real.log ((r : ℝ) * X)) ^ 2 := by
      nlinarith
    have hlog_le : (Real.log X) ^ 2 ≤ (Real.log ((r : ℝ) * X)) ^ 2 := by
      rw [hlog_eq]
      nlinarith [sq_nonneg (Real.log (r : ℝ))]
    calc ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ r) X - (X : ℂ)‖
        ≤ 2 * Real.log (r : ℝ) * Real.log X +
            (2 * Real.sqrt X * Real.log X + C_th * Real.sqrt X * (Real.log X) ^ 2) := by
          linarith [htri, hdiff_psi, hreal_c, abs_sub_le (Chebyshev.psi X) (Chebyshev.theta X) X,
            hpsi_th, hth_X]
      _ ≤ 1 * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 +
            4 * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 +
            C_th * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
          have h1 : 2 * Real.log (r : ℝ) * Real.log X ≤
              1 * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
            have := mul_le_mul_of_nonneg_right hX_sqrt_ge1 (sq_nonneg (Real.log ((r : ℝ) * X)))
            nlinarith
          have h2 : 2 * Real.sqrt X * Real.log X ≤
              4 * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg X]
          have h3 : C_th * Real.sqrt X * (Real.log X) ^ 2 ≤
              C_th * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
            gcongr
          linarith
      _ ≤ (C_th + 6) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
          have : 0 ≤ Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by positivity
          linarith
  have hnonprinc_pt : ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 →
      ‖Chebyshev.psiTwist χ X‖ ≤ (C_pr + 4) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
    intro χ hne
    have hchar := hprime_char r χ hne (hGRH.dirichlet χ) X hX
    rw [← Real.sqrt_eq_rpow, ← hlog_eq] at hchar
    set S_np := (Finset.Ioc 0 ⌊X⌋₊).filter (fun n : ℕ ↦ ¬Nat.Prime n)
    have hdiff_prime : ‖Chebyshev.psiTwist χ X -
        ∑ p ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ (p : ZMod r)‖ ≤
        4 * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
      rw [show Chebyshev.psiTwist χ X =
          (∑ p ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * χ (p : ZMod r)) +
          (∑ n ∈ S_np, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod r)) by
        rw [Chebyshev.psiTwist_def,
          ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊X⌋₊) Nat.Prime]
        exact congrArg (· + _) (Finset.sum_congr rfl fun p hp ↦ by
          rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]),
        add_sub_cancel_left]
      have hbd : ‖∑ n ∈ S_np, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod r)‖ ≤
          ∑ n ∈ S_np, ArithmeticFunction.vonMangoldt n :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
      rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime] at hbd
      have hpsi_th := hbd.trans (Chebyshev.psi_sub_theta_le (by linarith))
      have hlog_sq2 : 2 * Real.log X ≤ 4 * (Real.log ((r : ℝ) * X)) ^ 2 := by nlinarith
      exact hpsi_th.trans (by nlinarith [Real.sqrt_nonneg X])
    have htri := norm_add_le
      (Chebyshev.psiTwist χ X -
        ∑ p ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ (p : ZMod r))
      (∑ p ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ (p : ZMod r))
    rw [sub_add_cancel] at htri
    linarith
  have hcs :
      ∑ χ : DirichletCharacter ℂ r, ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖charSum χ‖ ≤
        (r.totient : ℝ) ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun χ : DirichletCharacter ℂ r ↦ ‖gaussSum χ⁻¹ ZMod.stdAddChar‖)
      (fun χ : DirichletCharacter ℂ r ↦ ‖charSum χ‖)
    rw [sum_norm_sq_gaussSum_eq, sum_norm_sq_char_stdAddChar_eq] at hsq
    have hpow4 : (∑ χ : DirichletCharacter ℂ r,
        ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖charSum χ‖) ^ 2 ≤ ((r.totient : ℝ) ^ 2) ^ 2 := by
      linarith [hsq]
    exact le_of_sq_le_sq hpow4 (by positivity)
  have hmain_split :
      psiCharTwist X r n -
        ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
          (ZMod.intRamanujanSum r n : ℝ) * X : ℂ) =
      (r.totient : ℂ)⁻¹ *
        ((1 : DirichletCharacter ℂ r) (-1 : ZMod r) *
          gaussSum (1 : DirichletCharacter ℂ r)⁻¹ ZMod.stdAddChar *
          charSum 1 * (Chebyshev.psiTwist (1 : DirichletCharacter ℂ r) X - (X : ℂ)) +
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r),
          χ (-1 : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum χ *
            Chebyshev.psiTwist χ X) + err_nc := by
    rw [hdecomp,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ r))]
    have hlead : (r.totient : ℂ)⁻¹ *
        ((1 : DirichletCharacter ℂ r) (-1 : ZMod r) *
          gaussSum (1 : DirichletCharacter ℂ r)⁻¹ ZMod.stdAddChar * charSum 1 * (X : ℂ)) =
        ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
          (ZMod.intRamanujanSum r n : ℝ) * X : ℂ) := by
      rw [hprinc]
      push_cast
      ring
    rw [← hlead]
    ring
  have hprinc_norm :
      ‖(1 : DirichletCharacter ℂ r) (-1 : ZMod r) *
        gaussSum (1 : DirichletCharacter ℂ r)⁻¹ ZMod.stdAddChar * charSum 1‖ ≤
        (r.totient : ℝ) := by
    rw [hprinc, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    have hmu : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or r with h | h | h <;> simp [h]
    have hram : |(ZMod.intRamanujanSum r n : ℝ)| ≤ (r.totient : ℝ) := by
      rw [← Complex.norm_intCast, ← ZMod.ramanujanSum_intCast_eq_intRamanujanSum,
        ZMod.ramanujanSum_eq_sum_units]
      refine (norm_sum_le _ _).trans_eq ?_
      calc ∑ u : (ZMod r)ˣ, ‖ZMod.stdAddChar ((n : ZMod r) * (u : ZMod r))‖
          = ∑ _u : (ZMod r)ˣ, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun u _ ↦ norm_stdAddChar_eq_one _
        _ = (r.totient : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
              mul_one]
    calc |(ArithmeticFunction.moebius r : ℝ)| * |(ZMod.intRamanujanSum r n : ℝ)|
        ≤ 1 * (r.totient : ℝ) := mul_le_mul hmu hram (abs_nonneg _) zero_le_one
      _ = (r.totient : ℝ) := one_mul _
  have hnonprinc_norm :
      ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r),
          χ (-1 : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum χ *
            Chebyshev.psiTwist χ X‖ ≤
        (r.totient : ℝ) ^ 2 * ((C_pr + 4) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2) := by
    calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r),
            χ (-1 : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum χ *
              Chebyshev.psiTwist χ X‖
        ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r),
            ‖χ (-1 : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum χ *
              Chebyshev.psiTwist χ X‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r),
            ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖charSum χ‖ *
              ((C_pr + 4) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2) := by
          refine Finset.sum_le_sum fun χ hχ ↦ ?_
          have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
          rw [norm_mul, norm_mul, norm_mul,
            norm_dirichletChar_eq_one_of_isUnit χ isUnit_one.neg, one_mul]
          exact mul_le_mul_of_nonneg_left (hnonprinc_pt χ hχ1) (by positivity)
      _ = (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r),
              ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖charSum χ‖) *
            ((C_pr + 4) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ χ : DirichletCharacter ℂ r, ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖charSum χ‖) *
            ((C_pr + 4) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ ↦ by positivity))
            (by positivity)
      _ ≤ (r.totient : ℝ) ^ 2 * ((C_pr + 4) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2) := by
          gcongr
  rw [hmain_split]
  calc ‖(r.totient : ℂ)⁻¹ *
          ((1 : DirichletCharacter ℂ r) (-1 : ZMod r) *
            gaussSum (1 : DirichletCharacter ℂ r)⁻¹ ZMod.stdAddChar *
            charSum 1 * (Chebyshev.psiTwist (1 : DirichletCharacter ℂ r) X - (X : ℂ)) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r),
            χ (-1 : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum χ *
              Chebyshev.psiTwist χ X) + err_nc‖
      ≤ (r.totient : ℝ)⁻¹ *
          (‖(1 : DirichletCharacter ℂ r) (-1 : ZMod r) *
              gaussSum (1 : DirichletCharacter ℂ r)⁻¹ ZMod.stdAddChar * charSum 1‖ *
            ‖Chebyshev.psiTwist (1 : DirichletCharacter ℂ r) X - (X : ℂ)‖ +
          ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ r),
            χ (-1 : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar * charSum χ *
              Chebyshev.psiTwist χ X‖) + ‖err_nc‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
        rw [norm_mul]
    _ ≤ (r.totient : ℝ)⁻¹ *
          ((r.totient : ℝ) * ((C_th + 6) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2) +
          (r.totient : ℝ) ^ 2 * ((C_pr + 4) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2)) +
          2 * (r : ℝ) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
        gcongr
    _ = ((C_th + 6) + (r.totient : ℝ) * (C_pr + 4)) * Real.sqrt X *
          (Real.log ((r : ℝ) * X)) ^ 2 +
          2 * (r : ℝ) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
        have htot_neR : (r.totient : ℝ) ≠ 0 := htot_pos.ne'
        field_simp [htot_neR]
    _ ≤ ((r : ℝ) * (C_th + 6) + (r : ℝ) * (C_pr + 4)) * Real.sqrt X *
          (Real.log ((r : ℝ) * X)) ^ 2 +
          2 * (r : ℝ) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
        have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
        gcongr
        exact le_mul_of_one_le_left (by positivity) hr_ge1
    _ ≤ (C_th + C_pr + 16) * (r : ℝ) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by
        have : 0 ≤ (r : ℝ) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := by positivity
        linarith

/-- All-$X \ge 0$ variant of `exists_psiCharTwist_bound_of_grh` using $(\log(2 r \max X 1))^2$,
covering the cutoff regime $0 \le X < 2$ where `psiCharTwist X r n = 0`. -/
theorem exists_psiCharTwist_bound_nonneg_of_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ (_ : GeneralizedRiemannHypothesis) (r : ℕ) [NeZero r]
      (X : ℝ) (n : ℤ), 0 ≤ X →
        ‖psiCharTwist X r n -
          ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
            (ZMod.intRamanujanSum r n : ℝ) * X : ℂ)‖ ≤
          C * (r : ℝ) * Real.sqrt X * (Real.log (2 * (r : ℝ) * max X 1)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_psiCharTwist_bound_of_grh
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≠ 1)
    rw [Real.log_inv] at h
    linarith
  refine ⟨max C 8, by positivity, fun hGRH r _ X n hX0 ↦ ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (NeZero.pos r)
  by_cases hX2 : 2 ≤ X
  · have hmax : max X 1 = X := max_eq_left (by linarith)
    have hlog_le : Real.log ((r : ℝ) * X) ≤ Real.log (2 * (r : ℝ) * X) := by
      refine Real.log_le_log (by positivity) (by nlinarith)
    have hlog_nn : 0 ≤ Real.log ((r : ℝ) * X) := by
      refine Real.log_nonneg ?_; nlinarith
    have hsq : (Real.log ((r : ℝ) * X)) ^ 2 ≤ (Real.log (2 * (r : ℝ) * max X 1)) ^ 2 := by
      rw [hmax]
      exact pow_le_pow_left₀ hlog_nn hlog_le 2
    calc ‖psiCharTwist X r n -
            ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
              (ZMod.intRamanujanSum r n : ℝ) * X : ℂ)‖
        ≤ C * (r : ℝ) * Real.sqrt X * (Real.log ((r : ℝ) * X)) ^ 2 := hbound hGRH r X n hX2
      _ ≤ max C 8 * (r : ℝ) * Real.sqrt X * (Real.log (2 * (r : ℝ) * max X 1)) ^ 2 := by
          gcongr
          exact le_max_left C 8
  · push Not at hX2
    have hreal_rew :
        ((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
          (ZMod.intRamanujanSum r n : ℝ) * X : ℂ) =
        (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) *
          (ZMod.intRamanujanSum r n : ℝ) * X : ℝ) : ℂ) := by
      push_cast; rfl
    rw [psiCharTwist_of_lt_two hX2, zero_sub, norm_neg, hreal_rew, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg hX0]
    have hmu : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or r with h | h | h <;> simp [h]
    have hram : |(ZMod.intRamanujanSum r n : ℝ)| ≤ (r.totient : ℝ) := by
      rw [← Complex.norm_intCast, ← ZMod.ramanujanSum_intCast_eq_intRamanujanSum,
        ZMod.ramanujanSum_eq_sum_units]
      refine (norm_sum_le _ _).trans_eq ?_
      calc ∑ u : (ZMod r)ˣ, ‖ZMod.stdAddChar ((n : ZMod r) * (u : ZMod r))‖
          = ∑ _u : (ZMod r)ˣ, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun u _ ↦ norm_stdAddChar_eq_one _
        _ = (r.totient : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
              mul_one]
    have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos r))
    have hcoef : |(ArithmeticFunction.moebius r : ℝ)| / |(r.totient : ℝ)| *
        |(ZMod.intRamanujanSum r n : ℝ)| ≤ 1 := by
      rw [abs_of_pos htot_pos, div_mul_comm]
      calc |(ZMod.intRamanujanSum r n : ℝ)| / (r.totient : ℝ) *
            |(ArithmeticFunction.moebius r : ℝ)|
          ≤ 1 * 1 := mul_le_mul ((div_le_one htot_pos).mpr hram) hmu (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hX_sqrt : X ≤ 2 * Real.sqrt X := by
      have hsq : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0).symm
      have hrt : Real.sqrt X ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg X]
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (r : ℝ) * max X 1) := by
      refine hlog2_half.le.trans (Real.log_le_log (by norm_num) ?_)
      have : 1 ≤ max X 1 := le_max_right X 1
      nlinarith
    have hlog_sq : (1 / 4 : ℝ) ≤ (Real.log (2 * (r : ℝ) * max X 1)) ^ 2 := by
      nlinarith
    calc |(ArithmeticFunction.moebius r : ℝ)| / |(r.totient : ℝ)| *
          |(ZMod.intRamanujanSum r n : ℝ)| * X
        ≤ 1 * X := mul_le_mul_of_nonneg_right hcoef hX0
      _ = X := one_mul X
      _ ≤ 2 * Real.sqrt X := hX_sqrt
      _ ≤ 8 * (1 : ℝ) * Real.sqrt X * (Real.log (2 * (r : ℝ) * max X 1)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg X]
      _ ≤ max C 8 * (r : ℝ) * Real.sqrt X * (Real.log (2 * (r : ℝ) * max X 1)) ^ 2 := by
          gcongr
          exact le_max_right C 8

end Papers.arxiv_2609_14471

end
