module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Damele and Vicent Pérez-Calabuig,
   "On a Cauchy theorem for finite skew braces", arXiv:2602.22080 (arXiv:2602.22080v2),
   https://arxiv.org/abs/2602.22080v2 (2026). Public domain dedication under CC0 1.0 Universal
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (Section 4(b)
   of https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.SkewBrace.BiSkew
public import Papers.arxiv_2602_22080.Preliminaries

import Mathlib.GroupTheory.Perm.Fin

/-!
# Cauchy's Theorem for Finite Bi-Skew Braces

This module formalizes Section 4 and Theorem B of Marco Damele and Vicent Pérez-Calabuig,
*"On a Cauchy theorem for finite skew braces"*, `arXiv:2602.22080v2` (2026),
`https://arxiv.org/abs/2602.22080v2`.

Working in `namespace Papers.arxiv_2602_22080` on a bi-skew brace $B$ (`BiSkewBrace B`), we
establish:

1. **Star annihilation by the opposite square ideal**: because
   $(B^{\mathrm{opp}})^2 \le \ker \lambda$ (`BiSkewBrace.oppSquareIdeal_le_lambdaKer`), every
   $a \in (B^{\mathrm{opp}})^2$ satisfies $a \ast b = 0$ for all $b \in B$, so the setwise star
   subgroup $(B^{\mathrm{opp}})^2 \ast B$ vanishes.
2. **Simplicity dichotomy for bi-skew braces**: every simple bi-skew brace (without any finiteness
   assumption) is either trivial or almost trivial.
3. **Cauchy's theorem for finite bi-skew braces**: for every finite bi-skew brace $B$ and every
   prime divisor $p$ of $|B|$, there exists a subbrace $S \le B$ with $|S| = p$; equivalently,
   every finite bi-skew brace satisfies `HasCauchyProperty`.
4. **Finite non-abelian separation and Cauchy witness**: the finite bi-skew brace
   $\mathrm{Sym}(3)_{\mathrm{triv}} \times \mathrm{Sym}(3)_{\mathrm{triv}}^{\mathrm{opp}}$ of order
   $36$ is nontrivial, neither trivial nor almost trivial, has non-abelian additive and
   multiplicative groups, and satisfies `HasCauchyProperty` with concrete subbraces of orders $2$
   and $3$.

## Main declarations

- `Papers.arxiv_2602_22080.star_eq_zero_of_mem_oppSquareIdeal_biSkewBrace`,
  `Papers.arxiv_2602_22080.starSubgroup_oppSquareIdeal_univ_eq_bot`: star annihilation on
  $(B^{\mathrm{opp}})^2$ in a bi-skew brace.
- `Papers.arxiv_2602_22080.isTrivial_or_isAlmostTrivial_of_isSimple_of_biSkewBrace`: every simple
  bi-skew brace is trivial or almost trivial.
- `Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_biSkewBrace`,
  `Papers.arxiv_2602_22080.hasCauchyProperty_of_biSkewBrace`: Cauchy's theorem for finite bi-skew
  braces.
- `Papers.arxiv_2602_22080.exists_nontrivial_nonAbelian_biSkewBrace_cauchy_witness`: order-$36$
  non-abelian bi-skew brace witness satisfying `HasCauchyProperty`.

## Source correspondence

- `main2.tex` (`arXiv:2602.22080v2`, Section 1 and Section 4):
  - Section 4 introductory $\lambda$-automorphism and $\lambda$-homomorphism identities:
    `BiSkewBrace.val_swap_lambdaFun_inv`, `BiSkewBrace.lambdaFun_mul_right`,
    `BiSkewBrace.lambdaBraceEquiv`, `BiSkewBrace.lambda_lambdaFun_mul_self`,
    `BiSkewBrace.lambda_add_eq_lambda_mul_swap`, `BiSkewBrace.lambdaHom`,
    `BiSkewBrace.lambdaKer`, `BiSkewBrace.oppSquareIdeal_le_lambdaKer`,
    `BiSkewBrace.isAlmostTrivial_quotient_lambdaKer` (imported from
    `PaperLib.Algebra.SkewBrace.BiSkew`).
  - `\label{simpleBiSkewBrace}` (Lemma 4.1):
    `Papers.arxiv_2602_22080.star_eq_zero_of_mem_oppSquareIdeal_biSkewBrace`,
    `Papers.arxiv_2602_22080.starSubgroup_oppSquareIdeal_univ_eq_bot`,
    `Papers.arxiv_2602_22080.isTrivial_or_isAlmostTrivial_of_isSimple_of_biSkewBrace`.
  - `\label{teo:bi-skew}` (Theorem B):
    `Papers.arxiv_2602_22080.exists_subbrace_prime_card_of_biSkewBrace`,
    `Papers.arxiv_2602_22080.hasCauchyProperty_of_biSkewBrace`,
    `Papers.arxiv_2602_22080.exists_nontrivial_nonAbelian_biSkewBrace_cauchy_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_22080

open scoped Pointwise
open SkewLeftBrace PaperLib PaperLib.SkewLeftBrace

/-! ### 1. $\lambda$-Kernel Star-Vanishing Identities and Simple Bi-Skew Braces -/

section SimpleBiSkew

variable {B : Type*} [BiSkewBrace B]

/-- In a bi-skew brace $B$, every element $a \in (B^{\mathrm{opp}})^2$ left-annihilates $B$ under
the star product: $a \ast b = 0$ for all $b \in B$. -/
theorem star_eq_zero_of_mem_oppSquareIdeal_biSkewBrace {a : B} (ha : a ∈ oppSquareIdeal B)
    (b : B) : star a b = 0 := by
  have hker : a ∈ BiSkewBrace.lambdaKer B := BiSkewBrace.oppSquareIdeal_le_lambdaKer ha
  rw [star_eq_lambdaFun_sub, BiSkewBrace.mem_lambdaKer_iff_forall.mp hker b, sub_self]

/-- In a bi-skew brace $B$, the setwise star subgroup $(B^{\mathrm{opp}})^2 \ast B$ is trivial. -/
@[simp, grind =]
theorem starSubgroup_oppSquareIdeal_univ_eq_bot :
    starSubgroup (oppSquareIdeal B : Set B) Set.univ = ⊥ := by
  rw [eq_bot_iff, starSubgroup_le_iff]
  intro a ha b _
  rw [star_eq_zero_of_mem_oppSquareIdeal_biSkewBrace ha b]
  exact AddSubgroup.zero_mem ⊥

/-- Every simple bi-skew brace is either trivial or almost trivial. -/
theorem isTrivial_or_isAlmostTrivial_of_isSimple_of_biSkewBrace (hB : IsSimple B) :
    IsTrivial B ∨ IsAlmostTrivial B := by
  by_cases hAT : IsAlmostTrivial B
  · exact Or.inr hAT
  · left
    have hopp_ne : oppSquareIdeal B ≠ ⊥ := mt isAlmostTrivial_iff_oppSquareIdeal_eq_bot.mpr hAT
    have hopp_top : oppSquareIdeal B = ⊤ :=
      (hB.eq_bot_or_eq_top (oppSquareIdeal B)).resolve_left hopp_ne
    have hker_top : BiSkewBrace.lambdaKer B = ⊤ :=
      top_unique (hopp_top ▸ BiSkewBrace.oppSquareIdeal_le_lambdaKer)
    exact BiSkewBrace.lambdaKer_eq_top_iff_isTrivial.mp hker_top

end SimpleBiSkew

/-! ### 2. Cauchy's Theorem for Finite Bi-Skew Braces -/

section CauchyBiSkew

private structure QuotientSylowCarrier (p : ℕ) {B : Type*} [BiSkewBrace B]
    (M : Ideal B) (hM : M ≤ BiSkewBrace.lambdaKer B) where
  val : Sylow p (Multiplicative B)

private lemma ker_le_lambdaMulAutAddHom {B : Type*} [BiSkewBrace B]
    (M : Ideal B) (hM : M ≤ BiSkewBrace.lambdaKer B) :
    M.toSubgroup ≤ (lambdaMulAutAddHom B).ker := by
  intro m hm
  rw [MonoidHom.mem_ker]
  ext z
  change Multiplicative.ofAdd (lambdaFun m z.toAdd) = z
  rw [BiSkewBrace.mem_lambdaKer_iff_forall.mp (hM hm) z.toAdd]
  rfl

private instance instMulActionQuotientSylowCarrier {p : ℕ} {B : Type*} [BiSkewBrace B]
    (M : Ideal B) (hM : M ≤ BiSkewBrace.lambdaKer B) :
    MulAction (B ⧸ M.toSubgroup) (QuotientSylowCarrier p M hM) where
  smul q s :=
    ⟨QuotientGroup.lift M.toSubgroup (lambdaMulAutAddHom B)
      (ker_le_lambdaMulAutAddHom M hM) q • s.val⟩
  one_smul s := congrArg QuotientSylowCarrier.mk (by rw [map_one, one_smul])
  mul_smul q₁ q₂ s := congrArg QuotientSylowCarrier.mk (by rw [map_mul, mul_smul]; rfl)

private lemma exists_subbrace_prime_card_of_quotient_prime_eq_lambdaKer {B : Type*}
    [BiSkewBrace B] [Finite B] {M : Ideal B} {p : ℕ} (hp : p.Prime)
    (hpM : ¬ p ∣ Nat.card M) (hcardQ : Nat.card (B ⧸ M.toAddSubgroup) = p)
    (hcardB : Nat.card B = p * Nat.card M) (hM_le_ker : M ≤ BiSkewBrace.lambdaKer B) :
    ∃ S : Subbrace B, Nat.card S = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hcardG : Nat.card (B ⧸ M.toSubgroup) = p :=
    (Nat.card_congr (Ideal.quotientMulEquiv M).symm.toEquiv).trans hcardQ
  have hG_p : IsPGroup p (B ⧸ M.toSubgroup) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hcardG)
  let eSyl : QuotientSylowCarrier p M hM_le_ker ≃ Sylow p (Multiplicative B) :=
    ⟨QuotientSylowCarrier.val, QuotientSylowCarrier.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hnot_dvd_syl : ¬ p ∣ Nat.card (QuotientSylowCarrier p M hM_le_ker) := by
    rw [Nat.card_congr eSyl]
    exact not_dvd_card_sylow p (Multiplicative B)
  obtain ⟨⟨P⟩, hP_fix⟩ :=
    hG_p.nonempty_fixed_point_of_prime_not_dvd_card
      (QuotientSylowCarrier p M hM_le_ker) hnot_dvd_syl
  have hP_inv : ∀ b : B, ∀ x : B, Multiplicative.ofAdd x ∈ P →
      Multiplicative.ofAdd (lambdaFun b x) ∈ P := fun b x hx ↦ by
    have hsmul : lambdaMulAutAdd b • P = P :=
      congrArg QuotientSylowCarrier.val (hP_fix (QuotientGroup.mk b))
    have hm : lambdaMulAutAdd b (Multiplicative.ofAdd x) ∈
        (lambdaMulAutAdd b • (P : Subgroup (Multiplicative B))) :=
      Subgroup.smul_mem_pointwise_smul (Multiplicative.ofAdd x) (lambdaMulAutAdd b)
        P.toSubgroup hx
    have hcoe : (lambdaMulAutAdd b • (P : Subgroup (Multiplicative B))) =
        (P : Subgroup (Multiplicative B)) := by
      rw [← Sylow.pointwise_smul_def, hsmul]
    rw [hcoe] at hm
    exact hm
  let L : AddSubgroup B := Subgroup.toAddSubgroup' P.toSubgroup
  have hL_lam : ∀ b : B, ∀ x ∈ L, lambdaFun b x ∈ L := fun b x hx ↦
    (Subgroup.mem_toAddSubgroup' P.toSubgroup (lambdaFun b x)).mpr
      (hP_inv b x ((Subgroup.mem_toAddSubgroup' P.toSubgroup x).mp hx))
  let S : Subbrace B := Subbrace.ofLambdaInvariant L hL_lam
  have hcardMB : Nat.card (Multiplicative B) = p * Nat.card M :=
    (Nat.card_congr Multiplicative.toAdd).trans hcardB
  have hcardP : Nat.card P = p := by
    have hmul : Nat.card P.toSubgroup * P.toSubgroup.index = p * Nat.card M := by
      rw [P.toSubgroup.card_mul_index, hcardMB]
    have hp_dvd_P : p ∣ Nat.card P := by
      have hdvd_prod : p ∣ Nat.card P.toSubgroup * P.toSubgroup.index :=
        hmul ▸ dvd_mul_right p (Nat.card M)
      exact (hp.dvd_mul.mp hdvd_prod).resolve_right P.not_dvd_index
    have hntP : Nontrivial P :=
      Finite.one_lt_card_iff_nontrivial.mp
        (lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hp_dvd_P))
    obtain ⟨r, hr_pos, hpr⟩ := (P.isPGroup.nontrivial_iff_card (G := P)).mp hntP
    have hr_le : r ≤ 1 := by
      by_contra hr_gt
      have hr2 : 2 ≤ r := by omega
      have hdvd_p2 : p ^ 2 ∣ p * Nat.card M := by
        calc
          p ^ 2 ∣ p ^ r := pow_dvd_pow p hr2
          _ = Nat.card P.toSubgroup := hpr.symm
          _ ∣ Nat.card P.toSubgroup * P.toSubgroup.index := dvd_mul_right _ _
          _ = p * Nat.card M := hmul
      rw [sq] at hdvd_p2
      exact hpM ((mul_dvd_mul_iff_left hp.ne_zero).mp hdvd_p2)
    have hr_eq : r = 1 := le_antisymm hr_le hr_pos
    rw [hpr, hr_eq, pow_one]
  have hcardS : Nat.card S = p := by
    let eSP : S ≃ P :=
      { toFun := fun x ↦ ⟨Multiplicative.ofAdd x.1,
          (Subgroup.mem_toAddSubgroup' P.toSubgroup x.1).mp x.2⟩
        invFun := fun y ↦ ⟨y.1.toAdd,
          (Subgroup.mem_toAddSubgroup' P.toSubgroup y.1.toAdd).mpr y.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (Nat.card_congr eSP).trans hcardP
  exact ⟨S, hcardS⟩

universe u

variable {B : Type u} [BiSkewBrace B]

/-- **Cauchy's theorem for finite bi-skew braces**: for every finite bi-skew brace $B$ and every
prime $p$ dividing $|B|$, there exists a subbrace $S \le B$ of cardinality $p$. -/
theorem exists_subbrace_prime_card_of_biSkewBrace [Finite B] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card B) : ∃ S : Subbrace B, Nat.card S = p := by
  suffices h : ∀ (k : ℕ) (C : Type u) [BiSkewBrace C] [Finite C],
      Nat.card C = k → p ∣ Nat.card C → ∃ S : Subbrace C, Nat.card S = p from
    h (Nat.card B) B rfl hdvd
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro C _ _ hk hdvdC
    by_cases hT_or_AT : IsTrivial C ∨ IsAlmostTrivial C
    · exact exists_subbrace_prime_card_of_isTrivial_or_isAlmostTrivial hT_or_AT hp hdvdC
    · have hnotT : ¬ IsTrivial C := fun hT ↦ hT_or_AT (Or.inl hT)
      have hnotAT : ¬ IsAlmostTrivial C := fun hAT ↦ hT_or_AT (Or.inr hAT)
      have hnotSimple : ¬ IsSimple C := fun hSimple ↦
        hT_or_AT (isTrivial_or_isAlmostTrivial_of_isSimple_of_biSkewBrace hSimple)
      have _ : Nontrivial C :=
        Finite.one_lt_card_iff_nontrivial.mp
          (lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hdvdC))
      obtain ⟨M, hM, hM_lt_top⟩ := Ideal.exists_isMinimal_lt_top hnotSimple
      by_cases hpM : p ∣ Nat.card M
      · have hcardM_lt : Nat.card M < Nat.card C := by
          change Nat.card M.toSubgroup < Nat.card C
          refine lt_of_le_of_ne (Subgroup.card_le_card_group M.toSubgroup) fun heq ↦ ?_
          have hsub_top : M.toSubgroup = ⊤ := Subgroup.eq_top_of_card_eq M.toSubgroup heq
          apply hM_lt_top.ne
          apply Ideal.toSubbrace_injective
          apply Subbrace.toSubgroup_injective
          rw [Ideal.toSubbrace_top, Subbrace.toSubgroup_top]
          exact hsub_top
        exact exists_subbrace_natCard_of_subbrace M.toSubbrace
          (ih (Nat.card M) (hk ▸ hcardM_lt) M rfl hpM)
      · have hntM : Nontrivial M := by
          by_contra hsub
          rw [not_nontrivial_iff_subsingleton] at hsub
          refine hM.ne_bot (Ideal.ext fun a ↦ ⟨fun ha ↦ Ideal.mem_bot.mpr ?_,
            fun ha ↦ (Ideal.mem_bot.mp ha).symm ▸ M.zero_mem'⟩)
          exact congrArg Subtype.val (hsub.elim ⟨a, ha⟩ ⟨0, M.zero_mem'⟩)
        have hcardM_gt : 1 < Nat.card M := Finite.one_lt_card_iff_nontrivial.mpr hntM
        have hmul_quot : Nat.card M * Nat.card (C ⧸ M.toAddSubgroup) = Nat.card C := by
          rw [Ideal.natCard_quotient]
          exact M.toSubgroup.card_mul_index
        have hpQ : p ∣ Nat.card (C ⧸ M.toAddSubgroup) :=
          (hp.dvd_mul.mp (hmul_quot.symm ▸ hdvdC)).resolve_left hpM
        have hQ_lt : Nat.card (C ⧸ M.toAddSubgroup) < k := by
          rw [← hk, ← hmul_quot]
          exact lt_mul_of_one_lt_left Nat.card_pos hcardM_gt
        obtain ⟨Q_sub, hQ_card⟩ := ih _ hQ_lt (C ⧸ M.toAddSubgroup) rfl hpQ
        let P_sub : Subbrace C := Q_sub.comap (Ideal.Quotient.mk M)
        have hP_card : Nat.card P_sub = p * Nat.card M := by
          rw [natCard_comap_quotient_mk M Q_sub, hQ_card]
        have hP_le : Nat.card P_sub ≤ Nat.card C := Subgroup.card_le_card_group P_sub.toSubgroup
        by_cases hP_lt : Nat.card P_sub < Nat.card C
        · have hpP : p ∣ Nat.card P_sub := hP_card ▸ dvd_mul_right p (Nat.card M)
          exact exists_subbrace_natCard_of_subbrace P_sub
            (ih _ (hk ▸ hP_lt) P_sub rfl hpP)
        · have hcardC_eq_P : Nat.card C = Nat.card P_sub :=
            le_antisymm (not_lt.mp hP_lt) hP_le
          have hcardC_eq : Nat.card C = p * Nat.card M := hcardC_eq_P.trans hP_card
          have hcardQ_eq : Nat.card (C ⧸ M.toAddSubgroup) = p := by
            have hm := hmul_quot
            rw [hcardC_eq, mul_comm p (Nat.card M)] at hm
            exact mul_left_cancel₀ (Nat.zero_lt_of_lt hcardM_gt).ne' hm
          have hopp_le : oppSquareIdeal C ≤ M :=
            (squareIdeal_le_and_oppSquareIdeal_le_of_prime_natCard_quotient
              (hcardQ_eq.symm ▸ hp)).2
          have hopp_ne : oppSquareIdeal C ≠ ⊥ :=
            mt isAlmostTrivial_iff_oppSquareIdeal_eq_bot.mpr hnotAT
          have hopp_eq : oppSquareIdeal C = M :=
            (hM.eq_bot_or_eq_self hopp_le).resolve_left hopp_ne
          have hM_le_ker : M ≤ BiSkewBrace.lambdaKer C :=
            hopp_eq ▸ BiSkewBrace.oppSquareIdeal_le_lambdaKer
          have hQ_simple : IsSimple (C ⧸ M.toAddSubgroup) :=
            isSimple_of_prime_natCard (hcardQ_eq.symm ▸ hp)
          have hker_eq_M_or_top : BiSkewBrace.lambdaKer C = M ∨ BiSkewBrace.lambdaKer C = ⊤ := by
            let K : Ideal (C ⧸ M.toAddSubgroup) :=
              (Ideal.quotientOrderIso M).symm ⟨BiSkewBrace.lambdaKer C, hM_le_ker⟩
            rcases hQ_simple.eq_bot_or_eq_top K with hKbot | hKtop
            · left
              have himg := congrArg (Ideal.quotientOrderIso M) hKbot
              rw [(Ideal.quotientOrderIso M).apply_symm_apply,
                (Ideal.quotientOrderIso M).map_bot] at himg
              exact Subtype.ext_iff.mp himg
            · right
              have himg := congrArg (Ideal.quotientOrderIso M) hKtop
              rw [(Ideal.quotientOrderIso M).apply_symm_apply,
                (Ideal.quotientOrderIso M).map_top] at himg
              exact Subtype.ext_iff.mp himg
          have hker_eq_M : BiSkewBrace.lambdaKer C = M :=
            hker_eq_M_or_top.resolve_right
              (mt BiSkewBrace.lambdaKer_eq_top_iff_isTrivial.mp hnotT)
          exact exists_subbrace_prime_card_of_quotient_prime_eq_lambdaKer hp hpM hcardQ_eq
            hcardC_eq (hker_eq_M ▸ le_rfl)

/-- Every finite bi-skew brace satisfies the Cauchy property. -/
theorem hasCauchyProperty_of_biSkewBrace [Finite B] : HasCauchyProperty B :=
  hasCauchyProperty_iff.mpr fun _ hp hdvd ↦ exists_subbrace_prime_card_of_biSkewBrace hp hdvd

end CauchyBiSkew

/-! ### 3. Concrete Non-Abelian Bi-Skew Cauchy Witness -/

section Witnesses

/-- **Intended-domain witness**: there exists a finite nontrivial bi-skew brace $B$ of order $36$
(namely $\mathrm{Sym}(3)_{\mathrm{triv}} \times \mathrm{Sym}(3)_{\mathrm{triv}}^{\mathrm{opp}}$)
that is neither trivial nor almost trivial, has non-abelian additive and multiplicative groups, and
satisfies `HasCauchyProperty`, possessing subbraces of orders $2$ and $3$. -/
theorem exists_nontrivial_nonAbelian_biSkewBrace_cauchy_witness :
    ∃ (B : Type) (_ : BiSkewBrace B) (_ : Finite B),
      Nat.card B = 36 ∧ Nontrivial B ∧ ¬ IsTrivial B ∧ ¬ IsAlmostTrivial B ∧
        (∃ x y : B, x + y ≠ y + x) ∧ (∃ x y : B, x * y ≠ y * x) ∧ HasCauchyProperty B ∧
        (∃ S₂ S₃ : Subbrace B, Nat.card S₂ = 2 ∧ Nat.card S₃ = 3) := by
  let T₁ := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
  let T₂ := Opposite T₁
  let _ : BiSkewBrace T₁ := BiSkewBrace.ofIsTrivial TrivialSkewLeftBrace.isTrivial
  have hcardT₁ : Nat.card T₁ = 6 := by
    rw [Nat.card_congr (TrivialSkewLeftBrace.equiv _),
      Nat.card_congr (Additive.toMul (α := Equiv.Perm (Fin 3))), Nat.card_perm, Nat.card_fin]
    rfl
  have hcardB : Nat.card (T₁ × T₂) = 36 := by
    rw [Nat.card_prod, Opposite.natCard_eq, hcardT₁]
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs_ne : (s1 * s2) 0 ≠ (s2 * s1) 0 := by decide
  let u : T₁ := TrivialSkewLeftBrace.ofAdd (Additive.ofMul s1)
  let v : T₁ := TrivialSkewLeftBrace.ofAdd (Additive.ofMul s2)
  let x : T₂ := Opposite.op u
  let y : T₂ := Opposite.op v
  refine ⟨T₁ × T₂, inferInstance, inferInstance, hcardB, inferInstance,
    ?_, ?_, ?_, ?_, hasCauchyProperty_of_biSkewBrace, ?_⟩
  · intro htriv
    have hxy : (x * y).unop.toAdd = (x + y).unop.toAdd :=
      congrArg (fun z : T₁ × T₂ ↦ z.2.unop.toAdd) (isTrivial_iff.mp htriv (0, x) (0, y))
    exact hs_ne (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (Additive.ofMul.injective hxy))
  · intro halm
    have huv : (u * v).toAdd = (v + u).toAdd :=
      congrArg (fun z : T₁ × T₂ ↦ z.1.toAdd) (isAlmostTrivial_iff.mp halm (u, 0) (v, 0))
    exact hs_ne (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (Additive.ofMul.injective huv))
  · refine ⟨(u, 0), (v, 0), fun hcomm ↦ ?_⟩
    have huv : (u + v).toAdd = (v + u).toAdd :=
      congrArg (fun z : T₁ × T₂ ↦ z.1.toAdd) hcomm
    exact hs_ne (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (Additive.ofMul.injective huv))
  · refine ⟨(u, 1), (v, 1), fun hcomm ↦ ?_⟩
    have huv : (u * v).toAdd = (v * u).toAdd :=
      congrArg (fun z : T₁ × T₂ ↦ z.1.toAdd) hcomm
    exact hs_ne (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (Additive.ofMul.injective huv))
  · obtain ⟨S₂, hS₂⟩ :=
      exists_subbrace_prime_card_of_biSkewBrace (B := T₁ × T₂) Nat.prime_two (hcardB ▸ ⟨18, rfl⟩)
    obtain ⟨S₃, hS₃⟩ :=
      exists_subbrace_prime_card_of_biSkewBrace (B := T₁ × T₂) Nat.prime_three (hcardB ▸ ⟨12, rfl⟩)
    exact ⟨S₂, S₃, hS₂, hS₃⟩

end Witnesses

end Papers.arxiv_2602_22080
