module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, Mishty Ray, "Average
   divisibility in character tables of $\mathrm{GL}_2(\mathbb{F}_q)$", arXiv:2606.28085 (v1),
   https://arxiv.org/abs/2606.28085v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2606_28085.CharacterValues
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Dual
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Average Divisibility and Asymptotic Entry Densities for $\mathrm{GL}_2(\mathbb{F}_q)$

This file formalizes the polynomial-divisor bounds on exceptional character values in the
principal-series/split-semisimple and cuspidal/elliptic blocks of the character table of
$\mathrm{GL}_2(\mathbb{F}_q)$, the quantitative asymptotic formulas
$N_\ell(q) = q^4 / 2 + O_\varepsilon(q^{3 + \varepsilon})$ and
$M_0(q) = q^4 / 2 + O_\varepsilon(q^{3 + \varepsilon})$, and the limiting density formulas
$\lim_{q \to \infty} \mathfrak{d}_\ell(q) = 1 / 2$ and
$\lim_{q \to \infty} \mathfrak{a}_\ell(q) = 1$ (including their extensions to prime powers
$\ell^r$ for $r \ge 1$) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_28085.principalSeriesDivQuadrupleCount`
  (`principalSeriesDivQuadrupleCount_def`, `principalSeriesDivQuadrupleCount_one`,
  `principalSeriesDivQuadrupleCount_le`, `principalSeriesDivQuadrupleCount_isUniformBigO`,
  `principalSeriesDivQuadrupleCount_isBigO`): count of ordered quadruples
  $(\chi_1, \chi_2, a, b)$ with $\chi_1 \neq \chi_2$ and $a \neq b$ for which $\ell$ divides
  $\chi_1(a)\chi_2(b) + \chi_1(b)\chi_2(a)$ as an algebraic integer, with the explicit bound
  $2 (q - 1)^3 \tau(q - 1)$ and uniform $O_\varepsilon(q^{3 + \varepsilon})$ estimate.
* `Papers.arxiv_2606_28085.cuspidalDivPairCount` (`cuspidalDivPairCount_def`,
  `cuspidalDivPairCount_one`, `cuspidalDivPairCount_eq_field_compl`, `cuspidalDivPairCount_le`,
  `cuspidalDivPairCount_family_isUniformBigO`, `cuspidalDivPairCount_isUniformBigO`,
  `cuspidalDivPairCount_isBigO`): count of ordered pairs $(\theta, \alpha)$ of a regular character
  $\theta : E^\times \to \mathbb{C}^\times$ and $\alpha \in E^\times \setminus F^\times$ for which
  $\ell$ divides $\theta(\alpha) + \theta(\alpha^{|F|})$, with the explicit bound
  $2 (q - 1)^2 (q + 1) \tau(q + 1)$ and uniform $O_\varepsilon(q^{3 + \varepsilon})$ estimate.
* `Papers.arxiv_2606_28085.nonDivEntryCount_GL2_bounds` and
  `Papers.arxiv_2606_28085.zeroEntryCount_GL2_bounds`: deterministic finite-field sandwich
  inequalities for $N_\ell$ and $M_0$ across all sixteen blocks of `gl2BlockTable`.
* `Papers.arxiv_2606_28085.nEll_sub_half_pow_four_isUniformBigO`,
  `mZero_sub_half_pow_four_isUniformBigO`, `nEll_and_mZero_sub_half_pow_four_isUniformBigO`,
  `mZeroPrime_sub_half_pow_four_isUniformBigO`, and `=O[atTop]` companions: quantitative estimates
  $q^4 / 2 + O_\varepsilon(q^{3 + \varepsilon})$ for $N_\ell(q)$, $M_0(q)$, and $M_0'(q)$.
* `Papers.arxiv_2606_28085.tendsto_dEll`, `tendsto_one_sub_dEll`, `tendsto_aEll`, and
  `tendsto_dEll_and_aEll`: main asymptotic limits $\mathfrak{d}_\ell(q) \to 1 / 2$,
  $1 - \mathfrak{d}_\ell(q) \to 1 / 2$, and $\mathfrak{a}_\ell(q) \to 1$, with prime-power
  extensions `nEll_pow_sub_half_pow_four_isUniformBigO`, `tendsto_dEll_pow`,
  `tendsto_one_sub_dEll_pow`, `tendsto_aEll_pow`, and `tendsto_dEll_pow_and_aEll_pow`, and concrete
  non-vacuity checks at $q = 3, 5$ and $\ell = 2, 3, 5$.

## Source correspondence

* Section 1, Theorem 1.1 and prime-power corollary (`\label{thm:main}`,
  `v3.tex`, lines 112–144 and 1240–1305, `arXiv:2606.28085v1`):
  limiting proportions $\mathfrak{d}_\ell(q) \to 1 / 2$, $1 - \mathfrak{d}_\ell(q) \to 1 / 2$,
  $\mathfrak{a}_\ell(q) \to 1$, and extension to prime powers $\ell^r$ ($r \ge 1$).
* Section 4, Lemma 4.1 (`\label{lemma quad count}`, `v3.tex`, lines 1000–1078): quadruple count
  bound $2 (q - 1)^3 \tau(q - 1) = O_\varepsilon(q^{3 + \varepsilon})$ on the principal-series /
  split-semisimple block.
* Section 4, Lemma 4.2 (`\label{theta alpha count}`, `v3.tex`, lines 1088–1170): pair count bound
  $2 (q - 1)^2 (q + 1) \tau(q + 1) = O_\varepsilon(q^{3 + \varepsilon})$ on the cuspidal /
  elliptic block.
* Section 4, Theorem 4.3 (`\label{explicit estimate theorem}`, `v3.tex`, lines 1181–1239):
  quantitative formulas $N_\ell(q) = q^4 / 2 + O_\varepsilon(q^{3 + \varepsilon})$ and
  $M_0(q) = q^4 / 2 + O_\varepsilon(q^{3 + \varepsilon})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_28085

open scoped BigOperators Asymptotics

/-! ### Unified cyclic-group exceptional-pair bound -/

/-- The complex character group `C →* ℂˣ` of any finite cyclic group `C` is finite. -/
private theorem finite_monoidHom_complex_units (C : Type*) [CommGroup C] [Finite C] [IsCyclic C] :
    Finite (C →* ℂˣ) := by
  have : NeZero (Nat.card C : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨e⟩ := IsCyclic.monoidHom_equiv_self C ℂ
  exact Finite.of_equiv C e.symm.toEquiv

/-- Each fiber of a group homomorphism `φ : A →* B` on a finite group `A` has cardinality at most
`Nat.card φ.ker`. -/
private theorem card_fiber_monoidHom_le {A B : Type*} [Group A] [Fintype A] [Group B]
    [DecidableEq B] (φ : A →* B) (b : B) :
    (Finset.univ.filter (fun a : A => φ a = b)).card ≤ Nat.card φ.ker := by
  classical
  by_cases hex : ∃ a₀ : A, φ a₀ = b
  · obtain ⟨a₀, rfl⟩ := hex
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective
      (fun a : {a : A // a ∈ Finset.univ.filter (fun x : A => φ x = φ a₀)} =>
        (⟨a₀⁻¹ * a.1, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp a.2).2, inv_mul_cancel]⟩ :
          φ.ker))
      fun a₁ a₂ h => Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  · push Not at hex
    have hempty : Finset.univ.filter (fun a : A => φ a = b) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun a _ => hex a
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- For any character `δ : C →* ℂˣ` on a finite cyclic group `C`, `orderOf δ ≤ Nat.card δ.range`
and `Nat.card δ.ker ≤ Fintype.card C / orderOf δ`. -/
private theorem natCard_ker_char_le_div_orderOf {C : Type*} [CommGroup C] [Fintype C] [IsCyclic C]
    (δ : C →* ℂˣ) :
    Nat.card δ.ker ≤ Fintype.card C / orderOf δ := by
  have : Finite δ.range := Finite.of_surjective δ.rangeRestrict δ.rangeRestrict_surjective
  let _ : Fintype δ.range := Fintype.ofFinite δ.range
  have hr_pos : 0 < Nat.card δ.range := Nat.card_pos
  have hprod : Nat.card δ.ker * Nat.card δ.range = Fintype.card C := by
    rw [Subgroup.card_ker_mul_card_range, Nat.card_eq_fintype_card]
  have hker_eq : Nat.card δ.ker = Fintype.card C / Nat.card δ.range := by
    rw [← hprod, Nat.mul_div_left _ hr_pos]
  have hpow : δ ^ Nat.card δ.range = 1 := by
    ext u
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, Nat.card_eq_fintype_card]
    have hu : (⟨δ u, ⟨u, rfl⟩⟩ : δ.range) ^ Fintype.card δ.range = 1 := pow_card_eq_one
    exact congrArg Units.val (congrArg Subtype.val hu)
  have hd_le : orderOf δ ≤ Nat.card δ.range :=
    Nat.le_of_dvd hr_pos (orderOf_dvd_of_pow_eq_one hpow)
  have : Finite (C →* ℂˣ) := finite_monoidHom_complex_units C
  have hd_pos : 0 < orderOf δ := (isOfFinOrder_of_finite δ).orderOf_pos
  rw [hker_eq]
  exact Nat.div_le_div_left hd_le hd_pos

/-- In any finite cyclic group `C`, the number of pairs `(δ, u) ∈ (C →* ℂˣ) × C` satisfying
`δ(u) = -1` or `δ(u) = 1` is at most `2 * |C| * τ(|C|)`. -/
private theorem natCard_char_pair_eq_neg_one_or_one_le (C : Type*) [CommGroup C] [Fintype C]
    [IsCyclic C] :
    Nat.card {p : (C →* ℂˣ) × C // (p.1 p.2 : ℂ) = -1 ∨ (p.1 p.2 : ℂ) = 1} ≤
      2 * Fintype.card C * (Fintype.card C).divisors.card := by
  classical
  have hC_ne : Fintype.card C ≠ 0 := Fintype.card_ne_zero
  have : NeZero (Nat.card C : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨e⟩ := IsCyclic.monoidHom_equiv_self C ℂ
  let _ : Fintype (C →* ℂˣ) := Fintype.ofEquiv C e.symm.toEquiv
  have hdual_card : Fintype.card (C →* ℂˣ) = Fintype.card C := Fintype.card_congr e.toEquiv
  have hdual_cyc : IsCyclic (C →* ℂˣ) := isCyclic_of_surjective e.symm e.symm.surjective
  have hfib_le (δ : C →* ℂˣ) :
      (Finset.univ.filter (fun u : C => (δ u : ℂ) = -1 ∨ (δ u : ℂ) = 1)).card ≤
        2 * (Fintype.card C / orderOf δ) := by
    have hiff : ∀ u : C, ((δ u : ℂ) = -1 ∨ (δ u : ℂ) = 1) ↔ δ u = -1 ∨ δ u = 1 := fun _ => by
      simp only [← Units.val_inj, Units.val_neg, Units.val_one]
    simp_rw [hiff, Finset.filter_or]
    exact le_trans (Finset.card_union_le _ _)
      (le_trans (Nat.add_le_add (card_fiber_monoidHom_le δ (-1)) (card_fiber_monoidHom_le δ 1))
        ((two_mul (Nat.card δ.ker)).symm ▸
          Nat.mul_le_mul_left 2 (natCard_ker_char_le_div_orderOf δ)))
  have hpair_eq :
      Nat.card {p : (C →* ℂˣ) × C // (p.1 p.2 : ℂ) = -1 ∨ (p.1 p.2 : ℂ) = 1} =
        ∑ δ : C →* ℂˣ,
          (Finset.univ.filter (fun u : C => (δ u : ℂ) = -1 ∨ (δ u : ℂ) = 1)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Finset.card_filter]
  have hmaps : ((Finset.univ : Finset (C →* ℂˣ)) : Set (C →* ℂˣ)).MapsTo orderOf
      (Fintype.card C).divisors := fun δ _ =>
    Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hdual_card ▸ orderOf_dvd_card (x := δ), hC_ne⟩)
  rw [hpair_eq]
  calc
    (∑ δ : C →* ℂˣ, (Finset.univ.filter (fun u : C => (δ u : ℂ) = -1 ∨ (δ u : ℂ) = 1)).card)
      ≤ ∑ δ : C →* ℂˣ, 2 * (Fintype.card C / orderOf δ) := Finset.sum_le_sum fun δ _ => hfib_le δ
    _ = ∑ d ∈ (Fintype.card C).divisors,
          (Finset.univ.filter (fun δ : C →* ℂˣ => orderOf δ = d)).card *
            (2 * (Fintype.card C / d)) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_congr rfl fun δ hδ => by rw [(Finset.mem_filter.mp hδ).2]]
        simp [Finset.sum_const, smul_eq_mul]
    _ = ∑ d ∈ (Fintype.card C).divisors, d.totient * (2 * (Fintype.card C / d)) :=
        Finset.sum_congr rfl fun d hd => by
          rw [IsCyclic.card_orderOf_eq_totient (hdual_card.symm ▸ (Nat.mem_divisors.mp hd).1)]
    _ ≤ ∑ _ ∈ (Fintype.card C).divisors, 2 * Fintype.card C := Finset.sum_le_sum fun d hd => by
        have hd_dvd : d ∣ Fintype.card C := (Nat.mem_divisors.mp hd).1
        calc
          d.totient * (2 * (Fintype.card C / d)) = 2 * (d.totient * (Fintype.card C / d)) := by ring
          _ ≤ 2 * (d * (Fintype.card C / d)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.totient_le d))
          _ = 2 * Fintype.card C := by rw [Nat.mul_div_cancel' hd_dvd]
    _ = 2 * Fintype.card C * (Fintype.card C).divisors.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Every character value `(η x : ℂ)` on a finite group `G` satisfies
`(η x : ℂ) ^ Fintype.card G = 1`. -/
private theorem char_apply_pow_card_eq_one {G : Type*} [Group G] [Fintype G] (η : G →* ℂˣ)
    (x : G) : (η x : ℂ) ^ Fintype.card G = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]

/-- Every character value `(η x : ℂ)` on a finite group `G` is integral over `ℤ`. -/
private theorem isIntegral_char_apply {G : Type*} [Group G] [Finite G] (η : G →* ℂˣ) (x : G) :
    IsIntegral ℤ (η x : ℂ) := by
  let _ : Fintype G := Fintype.ofFinite G
  exact ⟨Polynomial.X ^ Fintype.card G - Polynomial.C 1,
    Polynomial.monic_X_pow_sub_C 1 Fintype.card_ne_zero, by simp [char_apply_pow_card_eq_one η x]⟩

/-- Number of ordered pairs of distinct elements in a finite type `α` is `|α| * (|α| - 1)`. -/
private theorem natCard_offDiag_prod (α : Type*) [Finite α] :
    Nat.card {p : α × α // p.1 ≠ p.2} = Nat.card α * (Nat.card α - 1) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hset : Finset.univ.filter (fun p : α × α => p.1 ≠ p.2) = (Finset.univ : Finset α).offDiag :=
    by ext ⟨x, y⟩; simp [Finset.mem_offDiag]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.offDiag_card, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  cases Nat.card α with
  | zero => simp
  | succ m =>
    change (m + 1) * (m + 1) - (m + 1) = (m + 1) * m; rw [Nat.mul_succ, Nat.add_sub_cancel]

/-! ### Principal-series quadruple divisibility count and $O_\varepsilon(q^{3 + \varepsilon})$ -/

/-- Number of ordered quadruples `(χ₁, χ₂, a, b) ∈ (Fˣ →* ℂˣ)² × (Fˣ)²` with `χ₁ ≠ χ₂` and
`a ≠ b` for which `ℓ` divides `χ₁(a) χ₂(b) + χ₁(b) χ₂(a)` in the ring of algebraic integers. -/
noncomputable def principalSeriesDivQuadrupleCount (F : Type*) [Field F] (ℓ : ℕ) : ℕ :=
  Nat.card {q : (Fˣ →* ℂˣ) × (Fˣ →* ℂˣ) × Fˣ × Fˣ //
    q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      IsAlgIntDivisibleBy ℓ
        ((q.1 q.2.2.1 : ℂ) * (q.2.1 q.2.2.2 : ℂ) + (q.1 q.2.2.2 : ℂ) * (q.2.1 q.2.2.1 : ℂ))}

/-- Unfolding equation for `principalSeriesDivQuadrupleCount`. -/
theorem principalSeriesDivQuadrupleCount_def (F : Type*) [Field F] (ℓ : ℕ) :
    principalSeriesDivQuadrupleCount F ℓ =
      Nat.card {q : (Fˣ →* ℂˣ) × (Fˣ →* ℂˣ) × Fˣ × Fˣ //
        q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
          IsAlgIntDivisibleBy ℓ
            ((q.1 q.2.2.1 : ℂ) * (q.2.1 q.2.2.2 : ℂ) +
              (q.1 q.2.2.2 : ℂ) * (q.2.1 q.2.2.1 : ℂ))} := (rfl)

/-- At `ℓ = 1`, every algebraic integer is divisible by `1`, so
`principalSeriesDivQuadrupleCount F 1 = ((|F| - 1)(|F| - 2)) ^ 2`. -/
@[simp]
theorem principalSeriesDivQuadrupleCount_one (F : Type*) [Field F] [Fintype F] :
    principalSeriesDivQuadrupleCount F 1 = ((Fintype.card F - 1) * (Fintype.card F - 2)) ^ 2 := by
  have : Finite (Fˣ →* ℂˣ) := finite_monoidHom_complex_units Fˣ
  rw [principalSeriesDivQuadrupleCount_def]
  let e : {q : (Fˣ →* ℂˣ) × (Fˣ →* ℂˣ) × Fˣ × Fˣ //
        q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
          IsAlgIntDivisibleBy 1
            ((q.1 q.2.2.1 : ℂ) * (q.2.1 q.2.2.2 : ℂ) + (q.1 q.2.2.2 : ℂ) * (q.2.1 q.2.2.1 : ℂ))} ≃
      {p : (Fˣ →* ℂˣ) × (Fˣ →* ℂˣ) // p.1 ≠ p.2} × {p : Fˣ × Fˣ // p.1 ≠ p.2} :=
    { toFun := fun q => (⟨(q.1.1, q.1.2.1), q.2.1⟩, ⟨(q.1.2.2.1, q.1.2.2.2), q.2.2.1⟩)
      invFun := fun p => ⟨(p.1.1.1, p.1.1.2, p.2.1.1, p.2.1.2), p.1.2, p.2.2,
        (isAlgIntDivisibleBy_one_iff _).mpr (((isIntegral_char_apply p.1.1.1 p.2.1.1).mul
          (isIntegral_char_apply p.1.1.2 p.2.1.2)).add ((isIntegral_char_apply p.1.1.1 p.2.1.2).mul
          (isIntegral_char_apply p.1.1.2 p.2.1.1)))⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, natCard_offDiag_prod, natCard_offDiag_prod,
    natCard_monoidHom_units, natCard_units_field, Nat.sub_sub, sq]

/-- Explicit finite-field bound for any prime `ℓ`:
`principalSeriesDivQuadrupleCount F ℓ ≤ 2 * (|F| - 1) ^ 3 * τ(|F| - 1)`. -/
theorem principalSeriesDivQuadrupleCount_le (F : Type*) [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) :
    principalSeriesDivQuadrupleCount F ℓ ≤
      2 * (Fintype.card F - 1) ^ 3 * (Fintype.card F - 1).divisors.card := by
  classical
  have : Finite (Fˣ →* ℂˣ) := finite_monoidHom_complex_units Fˣ
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  have hunits_card : Fintype.card Fˣ = Fintype.card F - 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_units_field]
  have hm_pos : 0 < Fintype.card Fˣ := Fintype.card_pos
  have hexcept (χ₁ χ₂ : Fˣ →* ℂˣ) (a b : Fˣ)
      (hdiv : IsAlgIntDivisibleBy ℓ ((χ₁ a : ℂ) * (χ₂ b : ℂ) + (χ₁ b : ℂ) * (χ₂ a : ℂ))) :
      (((χ₁ * χ₂⁻¹) (b * a⁻¹) : ℂ) = -1 ∨ (((χ₁ * χ₂⁻¹) (b * a⁻¹) : ℂ) = 1)) := by
    have hfactor : (χ₁ a : ℂ) * (χ₂ b : ℂ) + (χ₁ b : ℂ) * (χ₂ a : ℂ) =
        ((χ₁ a : ℂ) * (χ₂ b : ℂ)) * (1 + ((χ₁ * χ₂⁻¹) (b * a⁻¹) : ℂ)) := by
      have ha : (χ₁ a : ℂ) ≠ 0 := Units.ne_zero _
      have hb : (χ₂ b : ℂ) ≠ 0 := Units.ne_zero _
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, Units.val_mul,
        Units.val_inv_eq_inv_val]
      field_simp [ha, hb]
    rw [hfactor] at hdiv
    have hpow₁ : ((χ₁ a : ℂ) * (χ₂ b : ℂ)) ^ Fintype.card Fˣ = 1 := by
      rw [mul_pow, char_apply_pow_card_eq_one, char_apply_pow_card_eq_one, one_mul]
    have hdiv' := (isAlgIntDivisibleBy_mul_of_pow_eq_one_left hm_pos.ne' hpow₁ _).mp hdiv
    exact ((isAlgIntDivisibleBy_one_add_of_pow_eq_one_iff hm_pos
      (char_apply_pow_card_eq_one (χ₁ * χ₂⁻¹) (b * a⁻¹)) hℓ).mp hdiv').imp_right And.right
  rw [principalSeriesDivQuadrupleCount_def]
  calc
    Nat.card _ ≤ Nat.card ({p : (Fˣ →* ℂˣ) × Fˣ // (p.1 p.2 : ℂ) = -1 ∨ (p.1 p.2 : ℂ) = 1} ×
        (Fˣ →* ℂˣ) × Fˣ) := Nat.card_le_card_of_injective
      (fun q => (⟨(q.1.1 * q.1.2.1⁻¹, q.1.2.2.2 * q.1.2.2.1⁻¹),
        hexcept q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.2.2⟩, q.1.2.1, q.1.2.2.1))
      (by
        rintro ⟨⟨χ₁, χ₂, a, b⟩, _⟩ ⟨⟨χ₁', χ₂', a', b'⟩, _⟩ h
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
        rcases h with ⟨⟨hρ, ht⟩, rfl, rfl⟩
        have hχ : χ₁ = χ₁' := by simpa using congrArg (· * χ₂) hρ
        have hb : b = b' := by simpa using congrArg (· * a) ht
        subst hχ; subst hb; rfl)
    _ ≤ (2 * Fintype.card Fˣ * (Fintype.card Fˣ).divisors.card) *
          ((Fintype.card F - 1) * (Fintype.card F - 1)) := by
        rw [Nat.card_prod, Nat.card_prod, natCard_monoidHom_units, natCard_units_field]
        exact Nat.mul_le_mul_right _ (natCard_char_pair_eq_neg_one_or_one_le Fˣ)
    _ = 2 * (Fintype.card F - 1) ^ 3 * (Fintype.card F - 1).divisors.card := by
        rw [hunits_card]; ring

/-- Uniform `O_ε(q ^ (3 + ε))` bound on `principalSeriesDivQuadrupleCount (Fq q) ℓ` across all odd
prime powers `q`, for any prime `ℓ` and `ε > 0`. -/
theorem principalSeriesDivQuadrupleCount_isUniformBigO (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {ε : ℝ}
    (hε : 0 < ε) :
    IsUniformBigO
      (fun q : OddPrimePow ↦ (principalSeriesDivQuadrupleCount (Fq q) ℓ : ℝ))
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) := by
  have hg : ∀ q : OddPrimePow, 0 < (q.1 : ℝ) ^ ((3 : ℝ) + ε) := fun q =>
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.pos_val) _
  rw [isUniformBigO_iff_le_mul hg]
  obtain ⟨C₀, hC₀, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  refine ⟨2 * C₀, by positivity, fun q => ?_⟩
  have hle_nat := card_Fq q ▸ principalSeriesDivQuadrupleCount_le (Fq q) hℓ
  have hle_real : (principalSeriesDivQuadrupleCount (Fq q) ℓ : ℝ) ≤
      2 * ((q.1 - 1 : ℕ) : ℝ) ^ 3 * ((q.1 - 1).divisors.card : ℝ) := by exact_mod_cast hle_nat
  have hq1_le : ((q.1 - 1 : ℕ) : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast Nat.sub_le q.1 1
  have hq_pos : 0 < (q.1 : ℝ) := Nat.cast_pos.mpr q.pos_val
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    (principalSeriesDivQuadrupleCount (Fq q) ℓ : ℝ)
      ≤ 2 * ((q.1 - 1 : ℕ) : ℝ) ^ 3 * ((q.1 - 1).divisors.card : ℝ) := hle_real
    _ ≤ 2 * (q.1 : ℝ) ^ 3 * (C₀ * ((q.1 - 1 : ℕ) : ℝ) ^ ε) := by gcongr; exact hdiv (q.1 - 1)
    _ ≤ 2 * (q.1 : ℝ) ^ 3 * (C₀ * (q.1 : ℝ) ^ ε) := by gcongr
    _ = 2 * C₀ * ((q.1 : ℝ) ^ (3 : ℝ) * (q.1 : ℝ) ^ ε) := by
        rw [← Real.rpow_natCast (q.1 : ℝ) 3]; push_cast; ring
    _ = 2 * C₀ * (q.1 : ℝ) ^ ((3 : ℝ) + ε) := by rw [← Real.rpow_add hq_pos]

/-- Asymptotic `=O[atTop]` companion to `principalSeriesDivQuadrupleCount_isUniformBigO`. -/
theorem principalSeriesDivQuadrupleCount_isBigO (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {ε : ℝ} (hε : 0 < ε) :
    (fun q : OddPrimePow ↦ (principalSeriesDivQuadrupleCount (Fq q) ℓ : ℝ)) =O[Filter.atTop]
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) :=
  (principalSeriesDivQuadrupleCount_isUniformBigO ℓ hℓ hε).isBigO
    (fun q => Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.pos_val) _) Filter.atTop

/-! ### Cuspidal pair divisibility count and $O_\varepsilon(q^{3 + \varepsilon})$ bound -/

/-- Number of ordered pairs `(θ, α)` where `θ : Eˣ →* ℂˣ` is regular (`θ ∘ (· ^ |F|) ≠ θ`) and
`α : Eˣ` lies outside `F` (`(α : E) ∉ range (algebraMap F E)`) for which `ℓ` divides
`θ(α) + θ(α ^ |F|)` in the ring of algebraic integers. -/
noncomputable def cuspidalDivPairCount (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] (ℓ : ℕ) : ℕ :=
  Nat.card {p : (Eˣ →* ℂˣ) × Eˣ //
    p.1.comp (powMonoidHom (Fintype.card F)) ≠ p.1 ∧
      (p.2 : E) ∉ Set.range (algebraMap F E) ∧
      IsAlgIntDivisibleBy ℓ ((p.1 p.2 : ℂ) + (p.1 (p.2 ^ Fintype.card F) : ℂ))}

/-- Unfolding equation for `cuspidalDivPairCount`. -/
theorem cuspidalDivPairCount_def (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] (ℓ : ℕ) :
    cuspidalDivPairCount F E ℓ =
      Nat.card {p : (Eˣ →* ℂˣ) × Eˣ //
        p.1.comp (powMonoidHom (Fintype.card F)) ≠ p.1 ∧
          (p.2 : E) ∉ Set.range (algebraMap F E) ∧
          IsAlgIntDivisibleBy ℓ ((p.1 p.2 : ℂ) + (p.1 (p.2 ^ Fintype.card F) : ℂ))} := (rfl)

/-- Equivalence between `cuspidalDivPairCount F E ℓ` and the count formulated over elements
`α : E` with `α ∉ Set.range (algebraMap F E)` (since `0 ∈ Set.range (algebraMap F E)`, every such
`α` is automatically a unit of `E`). -/
theorem cuspidalDivPairCount_eq_field_compl (F : Type*) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] (ℓ : ℕ) :
    cuspidalDivPairCount F E ℓ =
      Nat.card {p : {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ} ×
          {α : E // α ∉ Set.range (algebraMap F E)} //
        let u : Eˣ := Units.mk0 p.2.1 (fun h0 => p.2.2 ⟨0, (map_zero _).trans h0.symm⟩)
        IsAlgIntDivisibleBy ℓ ((p.1.1 u : ℂ) + (p.1.1 (u ^ Fintype.card F) : ℂ))} := by
  rw [cuspidalDivPairCount_def]
  refine Nat.card_congr
    { toFun := fun p => ⟨(⟨p.1.1, p.2.1⟩, ⟨(p.1.2 : E), p.2.2.1⟩), by
        have hu : Units.mk0 (p.1.2 : E)
            (fun h0 => p.2.2.1 ⟨0, (map_zero _).trans h0.symm⟩) = p.1.2 := Units.ext rfl
        simpa only [hu] using p.2.2.2⟩
      invFun := fun q =>
        let u : Eˣ := Units.mk0 q.1.2.1 (fun h0 => q.1.2.2 ⟨0, (map_zero _).trans h0.symm⟩)
        ⟨(q.1.1.1, u), q.1.1.2, by simpa [u] using q.1.2.2, q.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => by ext <;> rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => by ext <;> rfl }

/-- At `ℓ = 1`, `cuspidalDivPairCount F E 1 = (|F| * (|F| - 1)) ^ 2`. -/
@[simp]
theorem cuspidalDivPairCount_one (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    cuspidalDivPairCount F E 1 = (Fintype.card F * (Fintype.card F - 1)) ^ 2 := by
  have : Finite E := Module.finite_of_finite F
  rw [cuspidalDivPairCount_def]
  let e : {p : (Eˣ →* ℂˣ) × Eˣ //
        p.1.comp (powMonoidHom (Fintype.card F)) ≠ p.1 ∧
          (p.2 : E) ∉ Set.range (algebraMap F E) ∧
          IsAlgIntDivisibleBy 1 ((p.1 p.2 : ℂ) + (p.1 (p.2 ^ Fintype.card F) : ℂ))} ≃
      {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ} ×
        {α : Eˣ // (α : E) ∉ Set.range (algebraMap F E)} :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), q.1.2, q.2.2,
        (isAlgIntDivisibleBy_one_iff _).mpr ((isIntegral_char_apply q.1.1 q.2.1).add
          (isIntegral_char_apply q.1.1 (q.2.1 ^ Fintype.card F)))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, natCard_regularChar F E, natCard_ellipticUnits F E, sq]

/-- Frobenius difference character `θ ↦ θ ∘ (· ^ |F|) * θ⁻¹`, which vanishes on embedded `Fˣ`
and therefore descends to the cyclic quotient `Eˣ ⧸ Fˣ` of order `|F| + 1`. -/
private noncomputable def frobQuotientCharHom (F : Type*) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] :
    (Eˣ →* ℂˣ) →* ((Eˣ ⧸ (Units.map (algebraMap F E : F →* E)).range) →* ℂˣ) where
  toFun θ :=
    QuotientGroup.lift (Units.map (algebraMap F E : F →* E)).range
      (θ.comp (powMonoidHom (Fintype.card F)) * θ⁻¹)
      (by
        rintro _ ⟨a, rfl⟩
        have ha : a ^ Fintype.card F = a :=
          Units.ext ((Units.val_pow_eq_pow_val a _).trans (FiniteField.pow_card (a : F)))
        rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.comp_apply, powMonoidHom_apply,
          MonoidHom.inv_apply, ← map_pow, ha, mul_inv_cancel])
  map_one' := MonoidHom.ext fun u => by
    obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective u
    simp only [MonoidHom.one_apply, QuotientGroup.lift_mk', MonoidHom.comp_apply, inv_one, mul_one]
  map_mul' θ₁ θ₂ := MonoidHom.ext fun u => by
    obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective u
    rw [MonoidHom.mul_apply, QuotientGroup.lift_mk', QuotientGroup.lift_mk',
      QuotientGroup.lift_mk']
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, powMonoidHom_apply, MonoidHom.inv_apply,
      mul_inv_rev]
    ac_rfl

/-- Evaluation of `frobQuotientCharHom` on a coset `QuotientGroup.mk α`. -/
private theorem frobQuotientCharHom_mk (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] (θ : Eˣ →* ℂˣ) (α : Eˣ) :
    frobQuotientCharHom F E θ (QuotientGroup.mk α) = θ (α ^ Fintype.card F) * (θ α)⁻¹ := (rfl)

/-- Explicit finite-field bound for any prime `ℓ`:
`cuspidalDivPairCount F E ℓ ≤ 2 * (|F| - 1) ^ 2 * (|F| + 1) * τ(|F| + 1)`. -/
theorem cuspidalDivPairCount_le (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    cuspidalDivPairCount F E ℓ ≤
      2 * (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1) *
        (Fintype.card F + 1).divisors.card := by
  classical
  have : Finite E := Module.finite_of_finite F
  let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
  have : Finite (Eˣ →* ℂˣ) := finite_monoidHom_complex_units Eˣ
  let _ : Fintype (Eˣ →* ℂˣ) := Fintype.ofFinite (Eˣ →* ℂˣ)
  let H : Subgroup Eˣ := (Units.map (algebraMap F E : F →* E)).range
  let Q := Eˣ ⧸ H
  let _ : Fintype Q := Fintype.ofFinite Q
  have hQ_cyc : IsCyclic Q :=
    isCyclic_of_surjective (QuotientGroup.mk' H) QuotientGroup.mk_surjective
  have : Finite (Q →* ℂˣ) := finite_monoidHom_complex_units Q
  let _ : Fintype (Q →* ℂˣ) := Fintype.ofFinite (Q →* ℂˣ)
  have hH_card : Nat.card H = Fintype.card F - 1 := by
    have hinj : Function.Injective (Units.map (algebraMap F E : F →* E)) :=
      Units.map_injective (algebraMap F E).injective
    exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm.trans (natCard_units_field F)
  have hQ_card : Fintype.card Q = Fintype.card F + 1 := by
    have hprod := H.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := F),
      Algebra.IsQuadraticExtension.finrank_eq_two F E, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, hH_card] at hprod
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hsq : Fintype.card F ^ 2 - 1 = (Fintype.card F + 1) * (Fintype.card F - 1) := by
      zify [h1.le, Nat.one_le_pow 2 (Fintype.card F) h1.le]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) ((hsq ▸ hprod).symm)
  let Φ := frobQuotientCharHom F E
  have hΦ_ker : Nat.card Φ.ker = Fintype.card F - 1 := by
    rw [← natCard_nonRegularChar F E]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun θ => ?_)
    rw [MonoidHom.mem_ker, MonoidHom.ext_iff, MonoidHom.ext_iff]
    refine ⟨fun h α => ?_, fun h u => ?_⟩
    · have hα := h (QuotientGroup.mk α)
      rw [frobQuotientCharHom_mk, MonoidHom.one_apply, mul_inv_eq_one] at hα; simpa using hα
    · obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective u
      have hα := h α; simp only [MonoidHom.comp_apply, powMonoidHom_apply] at hα
      rw [frobQuotientCharHom_mk, MonoidHom.one_apply, hα, mul_inv_cancel]
  let πQ : Eˣ →* Q := QuotientGroup.mk' H
  have hπQ_ker : Nat.card πQ.ker = Fintype.card F - 1 := by rw [QuotientGroup.ker_mk', hH_card]
  have hexcept (θ : Eˣ →* ℂˣ) (α : Eˣ)
      (hdiv : IsAlgIntDivisibleBy ℓ ((θ α : ℂ) + (θ (α ^ Fintype.card F) : ℂ))) :
      ((Φ θ (πQ α) : ℂ) = -1 ∨ (Φ θ (πQ α) : ℂ) = 1) := by
    have hfac : (θ α : ℂ) + (θ (α ^ Fintype.card F) : ℂ) =
        (θ α : ℂ) * (1 + (Φ θ (πQ α) : ℂ)) := by
      have hne : (θ α : ℂ) ≠ 0 := Units.ne_zero _
      have heval : Φ θ (πQ α) = θ (α ^ Fintype.card F) * (θ α)⁻¹ := rfl
      rw [heval, Units.val_mul, Units.val_inv_eq_inv_val]; field_simp [hne]
    rw [hfac] at hdiv
    have hdiv' := (isAlgIntDivisibleBy_mul_of_pow_eq_one_left
      (Fintype.card_ne_zero (α := Eˣ)) (char_apply_pow_card_eq_one θ α) _).mp hdiv
    exact ((isAlgIntDivisibleBy_one_add_of_pow_eq_one_iff
      (Fintype.card_pos (α := Q)) (char_apply_pow_card_eq_one (Φ θ) (πQ α)) hℓ).mp
      hdiv').imp_right And.right
  let S : Finset ((Eˣ →* ℂˣ) × Eˣ) := Finset.univ.filter fun p =>
    p.1.comp (powMonoidHom (Fintype.card F)) ≠ p.1 ∧ (p.2 : E) ∉ Set.range (algebraMap F E) ∧
      IsAlgIntDivisibleBy ℓ ((p.1 p.2 : ℂ) + (p.1 (p.2 ^ Fintype.card F) : ℂ))
  let T : Finset ((Q →* ℂˣ) × Q) :=
    Finset.univ.filter fun q => (q.1 q.2 : ℂ) = -1 ∨ (q.1 q.2 : ℂ) = 1
  let ψ : (Eˣ →* ℂˣ) × Eˣ → (Q →* ℂˣ) × Q := Prod.map Φ πQ
  have hmaps : (S : Set ((Eˣ →* ℂˣ) × Eˣ)).MapsTo ψ T := fun p hp =>
    Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hexcept p.1 p.2 (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.2.2⟩)
  have hfib_le (q : (Q →* ℂˣ) × Q) :
      (S.filter (fun p => ψ p = q)).card ≤ (Fintype.card F - 1) ^ 2 := by
    have hsub : S.filter (fun p => ψ p = q) ⊆
        (Finset.univ.filter (fun θ : Eˣ →* ℂˣ => Φ θ = q.1) ×ˢ
          Finset.univ.filter (fun α : Eˣ => πQ α = q.2)) := fun p hp => by
      have hψ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj hψ).1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj hψ).2⟩⟩
    exact le_trans (Finset.card_le_card hsub)
      ((Finset.card_product _ _).trans_le
        ((Nat.mul_le_mul (card_fiber_monoidHom_le Φ q.1) (card_fiber_monoidHom_le πQ q.2)).trans_eq
          (by rw [hΦ_ker, hπQ_ker, sq])))
  have hT_card : T.card =
      Nat.card {q : (Q →* ℂˣ) × Q // (q.1 q.2 : ℂ) = -1 ∨ (q.1 q.2 : ℂ) = 1} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [cuspidalDivPairCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change S.card ≤ _
  calc
    S.card = ∑ q ∈ T, (S.filter (fun p => ψ p = q)).card := Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _ ∈ T, (Fintype.card F - 1) ^ 2 := Finset.sum_le_sum fun q _ => hfib_le q
    _ = T.card * (Fintype.card F - 1) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * Fintype.card Q * (Fintype.card Q).divisors.card) * (Fintype.card F - 1) ^ 2 := by
        rw [hT_card]; exact Nat.mul_le_mul_right _ (natCard_char_pair_eq_neg_one_or_one_le Q)
    _ = 2 * (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1) *
          (Fintype.card F + 1).divisors.card := by rw [hQ_card]; ring

/-- Uniform `O_ε(q ^ (3 + ε))` bound on `cuspidalDivPairCount (Fq q) (E q) ℓ` across any family
`E : OddPrimePow → Type*` of quadratic extensions of `Fq q`, for any prime `ℓ` and `ε > 0`. -/
theorem cuspidalDivPairCount_family_isUniformBigO (E : OddPrimePow → Type*)
    [∀ q, Field (E q)] [∀ q, Algebra (Fq q) (E q)]
    [∀ q, Algebra.IsQuadraticExtension (Fq q) (E q)] (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {ε : ℝ}
    (hε : 0 < ε) :
    IsUniformBigO
      (fun q : OddPrimePow ↦ (cuspidalDivPairCount (Fq q) (E q) ℓ : ℝ))
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) := by
  have hg : ∀ q : OddPrimePow, 0 < (q.1 : ℝ) ^ ((3 : ℝ) + ε) := fun q =>
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.pos_val) _
  rw [isUniformBigO_iff_le_mul hg]
  obtain ⟨C₀, hC₀, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  refine ⟨4 * C₀ * (2 : ℝ) ^ ε, by positivity, fun q => ?_⟩
  have hle_nat := card_Fq q ▸ cuspidalDivPairCount_le (Fq q) (E q) hℓ
  have hle_real : (cuspidalDivPairCount (Fq q) (E q) ℓ : ℝ) ≤
      2 * ((q.1 - 1 : ℕ) : ℝ) ^ 2 * ((q.1 + 1 : ℕ) : ℝ) *
        ((q.1 + 1).divisors.card : ℝ) := by exact_mod_cast hle_nat
  have hq3 : 3 ≤ q.1 := q.three_le_val
  have hq1_le : ((q.1 - 1 : ℕ) : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast Nat.sub_le q.1 1
  have hq_add_le : ((q.1 + 1 : ℕ) : ℝ) ≤ 2 * (q.1 : ℝ) := by
    exact_mod_cast (show q.1 + 1 ≤ 2 * q.1 by omega)
  have hq_pos : 0 < (q.1 : ℝ) := Nat.cast_pos.mpr q.pos_val
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    (cuspidalDivPairCount (Fq q) (E q) ℓ : ℝ)
      ≤ 2 * ((q.1 - 1 : ℕ) : ℝ) ^ 2 * ((q.1 + 1 : ℕ) : ℝ) *
          ((q.1 + 1).divisors.card : ℝ) := hle_real
    _ ≤ 2 * (q.1 : ℝ) ^ 2 * (2 * (q.1 : ℝ)) * (C₀ * ((q.1 + 1 : ℕ) : ℝ) ^ ε) := by
        gcongr; exact hdiv (q.1 + 1)
    _ ≤ 2 * (q.1 : ℝ) ^ 2 * (2 * (q.1 : ℝ)) * (C₀ * (2 * (q.1 : ℝ)) ^ ε) := by gcongr
    _ = 4 * C₀ * (2 : ℝ) ^ ε * ((q.1 : ℝ) ^ 3 * (q.1 : ℝ) ^ ε) := by
        rw [Real.mul_rpow (by norm_num) hq_pos.le]; ring
    _ = 4 * C₀ * (2 : ℝ) ^ ε * ((q.1 : ℝ) ^ (3 : ℝ) * (q.1 : ℝ) ^ ε) := by
        rw [← Real.rpow_natCast (q.1 : ℝ) 3]; push_cast; rfl
    _ = 4 * C₀ * (2 : ℝ) ^ ε * (q.1 : ℝ) ^ ((3 : ℝ) + ε) := by rw [← Real.rpow_add hq_pos]

/-- Uniform `O_ε(q ^ (3 + ε))` bound on `cuspidalDivPairCount (Fq q) (QuadraticExt (Fq q)) ℓ`
across all odd prime powers `q`, for any prime `ℓ` and `ε > 0`. -/
theorem cuspidalDivPairCount_isUniformBigO (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {ε : ℝ} (hε : 0 < ε) :
    IsUniformBigO
      (fun q : OddPrimePow ↦ (cuspidalDivPairCount (Fq q) (QuadraticExt (Fq q)) ℓ : ℝ))
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) :=
  cuspidalDivPairCount_family_isUniformBigO (fun q => QuadraticExt (Fq q)) ℓ hℓ hε

/-- Asymptotic `=O[atTop]` companion to `cuspidalDivPairCount_isUniformBigO`. -/
theorem cuspidalDivPairCount_isBigO (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {ε : ℝ} (hε : 0 < ε) :
    (fun q : OddPrimePow ↦ (cuspidalDivPairCount (Fq q) (QuadraticExt (Fq q)) ℓ : ℝ))
      =O[Filter.atTop] (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) :=
  (cuspidalDivPairCount_isUniformBigO ℓ hℓ hε).isBigO
    (fun q => Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.pos_val) _) Filter.atTop

/-! ### Sixteen-block decomposition of `gl2BlockTable` and quantitative estimates -/

/-- Predicate marking the twelve border blocks of `gl2BlockTable F E` (rows `linear` or
`steinbergTwist`, or columns `scalar` or `jordan`). -/
private def isGL2Border (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E]
    (p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E) : Prop :=
  ¬ ((match p.1 with | .principalSeries _ _ | .cuspidal _ => True | _ => False) ∧
     (match p.2 with | .splitSemisimple _ _ | .elliptic _ => True | _ => False))

/-- Finiteness of the cuspidal and elliptic Frobenius-orbit quotients over a finite field `F`. -/
private theorem finite_cuspidal_and_elliptic_quotients (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Finite (Quotient (TauCeti.gl2CuspidalSetoid F E)) ∧
      Finite (Quotient (gl2EllipticSetoid F E)) := by
  have : Finite E := Module.finite_of_finite F
  exact ⟨Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective,
    Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective⟩

/-- Universe-polymorphic `Nat.card` identity when a predicate holds everywhere. -/
private theorem natCard_subtype_of_forall {α : Type*} {P : α → Prop} (h : ∀ x, P x) :
    Nat.card {x : α // P x} = Nat.card α :=
  Nat.card_congr (Equiv.subtypeUnivEquiv h)

/-- Universe-polymorphic complement-count identity on any finite type. -/
private theorem natCard_not_add_natCard {α : Type*} [Finite α] (Q : α → Prop) :
    Nat.card {x : α // ¬ Q x} + Nat.card {x : α // Q x} = Nat.card α := by
  classical
  rw [← Nat.card_sum, Nat.card_congr ((Equiv.sumComm _ _).trans (Equiv.sumCompl Q))]

/-- Universe-polymorphic sum-subtype `Nat.card` split. -/
private theorem natCard_sum_subtype {α β : Type*} [Finite α] [Finite β] (Q : α ⊕ β → Prop) :
    Nat.card {z : α ⊕ β // Q z} =
      Nat.card {a : α // Q (.inl a)} + Nat.card {b : β // Q (.inr b)} := by
  rw [← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun ⟨z, hz⟩ => match z with | .inl a => .inl ⟨a, hz⟩ | .inr b => .inr ⟨b, hz⟩
      invFun := fun | .inl ⟨a, ha⟩ => ⟨.inl a, ha⟩ | .inr ⟨b, hb⟩ => ⟨.inr b, hb⟩
      left_inv := fun ⟨z, _⟩ => by cases z <;> rfl
      right_inv := fun | .inl ⟨_, _⟩ | .inr ⟨_, _⟩ => rfl }

/-- Decomposition of `(TauCeti.GL2CharacterParam F E) × (GL2ConjClassParam F E)` into the four
large interior blocks (`PS × SS`, `PS × Ell`, `Cusp × SS`, `Cusp × Ell`) and the border complement.
-/
private def gl2TableRegionEquiv (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    (TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E) ≃
      ((({s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} × {t : Sym2 Fˣ // ¬ t.IsDiag}) ⊕
        ({s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} × Quotient (gl2EllipticSetoid F E))) ⊕
       ((Quotient (TauCeti.gl2CuspidalSetoid F E) × {t : Sym2 Fˣ // ¬ t.IsDiag}) ⊕
        (Quotient (TauCeti.gl2CuspidalSetoid F E) × Quotient (gl2EllipticSetoid F E)))) ⊕
      {p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E // isGL2Border F E p} where
  toFun
    | (.principalSeries s hs, .splitSemisimple t ht) => .inl (.inl (.inl (⟨s, hs⟩, ⟨t, ht⟩)))
    | (.principalSeries s hs, .elliptic o) => .inl (.inl (.inr (⟨s, hs⟩, o)))
    | (.cuspidal o, .splitSemisimple t ht) => .inl (.inr (.inl (o, ⟨t, ht⟩)))
    | (.cuspidal o, .elliptic o') => .inl (.inr (.inr (o, o')))
    | (.linear ε, c) => .inr ⟨(.linear ε, c), fun h => h.1⟩
    | (.steinbergTwist ε, c) => .inr ⟨(.steinbergTwist ε, c), fun h => h.1⟩
    | (.principalSeries s hs, .scalar a) => .inr ⟨(.principalSeries s hs, .scalar a), fun h => h.2⟩
    | (.principalSeries s hs, .jordan a) => .inr ⟨(.principalSeries s hs, .jordan a), fun h => h.2⟩
    | (.cuspidal o, .scalar a) => .inr ⟨(.cuspidal o, .scalar a), fun h => h.2⟩
    | (.cuspidal o, .jordan a) => .inr ⟨(.cuspidal o, .jordan a), fun h => h.2⟩
  invFun
    | .inl (.inl (.inl (⟨s, hs⟩, ⟨t, ht⟩))) => (.principalSeries s hs, .splitSemisimple t ht)
    | .inl (.inl (.inr (⟨s, hs⟩, o))) => (.principalSeries s hs, .elliptic o)
    | .inl (.inr (.inl (o, ⟨t, ht⟩))) => (.cuspidal o, .splitSemisimple t ht)
    | .inl (.inr (.inr (o, o'))) => (.cuspidal o, .elliptic o')
    | .inr ⟨p, _⟩ => p
  left_inv := fun ⟨r, c⟩ => by
    rcases r with _ | _ | ⟨_, _⟩ | _ <;> rcases c with _ | ⟨_, _⟩ | _ | _ <;> rfl
  right_inv := by
    rintro (((⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩) | (⟨_, ⟨_, _⟩⟩ | ⟨_, _⟩)) | ⟨⟨r, c⟩, hp⟩) <;>
      try rfl
    rcases r with _ | _ | ⟨_, _⟩ | _ <;> rcases c with _ | ⟨_, _⟩ | _ | _
    all_goals first | rfl | exact False.elim (hp ⟨trivial, trivial⟩)

/-- Predicate-count decomposition of `TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E` into
its four interior blocks and the border subtype. -/
private theorem natCard_gl2Table_eq_sum_regions (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (P : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E → Prop) :
    Nat.card {p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E // P p} =
      Nat.card {p : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} × {t : Sym2 Fˣ // ¬ t.IsDiag} //
          P (.principalSeries p.1.1 p.1.2, .splitSemisimple p.2.1 p.2.2)} +
        Nat.card {p : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} ×
            Quotient (gl2EllipticSetoid F E) //
          P (.principalSeries p.1.1 p.1.2, .elliptic p.2)} +
        Nat.card {p : Quotient (TauCeti.gl2CuspidalSetoid F E) ×
            {t : Sym2 Fˣ // ¬ t.IsDiag} //
          P (.cuspidal p.1, .splitSemisimple p.2.1 p.2.2)} +
        Nat.card {p : Quotient (TauCeti.gl2CuspidalSetoid F E) ×
            Quotient (gl2EllipticSetoid F E) //
          P (.cuspidal p.1, .elliptic p.2)} +
        Nat.card {b : {p // isGL2Border F E p} // P b.1} := by
  obtain ⟨_, _⟩ := finite_cuspidal_and_elliptic_quotients F E
  have : Finite (Fˣ →* ℂˣ) := finite_monoidHom_complex_units Fˣ
  have hequiv : Nat.card {p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E // P p} =
      Nat.card {x // P ((gl2TableRegionEquiv F E).symm x)} :=
    Nat.card_congr (Equiv.subtypeEquiv (gl2TableRegionEquiv F E) fun p => by simp)
  rw [hequiv, natCard_sum_subtype, natCard_sum_subtype, natCard_sum_subtype, natCard_sum_subtype]
  ac_rfl

/-- Exact identity for the number of border entries in `gl2BlockTable F E`: `4 * |F| * (|F| - 1)^2`.
-/
private theorem natCard_gl2Border (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card {p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E // isGL2Border F E p} =
      4 * Fintype.card F * (Fintype.card F - 1) ^ 2 := by
  have htot := natCard_gl2Table_eq_sum_regions F E (fun _ => True)
  rw [natCard_subtype_of_forall fun _ => trivial, natCard_subtype_of_forall fun _ => trivial,
    natCard_subtype_of_forall fun _ => trivial, natCard_subtype_of_forall fun _ => trivial,
    natCard_subtype_of_forall fun _ => trivial, natCard_subtype_of_forall fun _ => trivial,
    Nat.card_prod, TauCeti.natCard_GL2CharacterParam, natCard_GL2ConjClassParam, Nat.card_prod,
    Nat.card_prod, Nat.card_prod, Nat.card_prod, natCard_principalSeriesParam,
    natCard_splitSemisimpleParam, natCard_cuspidalParam F E,
    natCard_ellipticParam_eq_mul_div F E] at htot
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hA : 2 * ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) =
      (Fintype.card F - 1) * (Fintype.card F - 2) :=
    natCard_splitSemisimpleParam F ▸ two_mul_natCard_splitSemisimpleParam F
  have hB : 2 * (Fintype.card F * (Fintype.card F - 1) / 2) =
      Fintype.card F * (Fintype.card F - 1) :=
    natCard_ellipticParam_eq_mul_div F E ▸ two_mul_natCard_ellipticParam F E
  have hsumAB : (Fintype.card F - 1) * (Fintype.card F - 2) / 2 +
      Fintype.card F * (Fintype.card F - 1) / 2 = (Fintype.card F - 1) ^ 2 := by
    have h2 : 2 * ((Fintype.card F - 1) * (Fintype.card F - 2) / 2 +
        Fintype.card F * (Fintype.card F - 1) / 2) = 2 * (Fintype.card F - 1) ^ 2 := by
      rw [mul_add, hA, hB]
      rcases hq : Fintype.card F with _ | _ | k
      · omega
      · simp
      · change (k + 1) * k + (k + 2) * (k + 1) = 2 * (k + 1) ^ 2; ring
    omega
  have hint :
      ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) *
        ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) +
       ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) *
        (Fintype.card F * (Fintype.card F - 1) / 2) +
      (Fintype.card F * (Fintype.card F - 1) / 2) *
        ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) +
       (Fintype.card F * (Fintype.card F - 1) / 2) *
        (Fintype.card F * (Fintype.card F - 1) / 2) = (Fintype.card F - 1) ^ 4 := by
    calc
      _ = ((Fintype.card F - 1) * (Fintype.card F - 2) / 2 +
            Fintype.card F * (Fintype.card F - 1) / 2) ^ 2 := by ring
      _ = ((Fintype.card F - 1) ^ 2) ^ 2 := by rw [hsumAB]
      _ = (Fintype.card F - 1) ^ 4 := by ring
  rw [hint] at htot
  have hid : (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - 1) =
      (Fintype.card F - 1) ^ 4 + 4 * Fintype.card F * (Fintype.card F - 1) ^ 2 := by
    zify [hq1, Nat.one_le_pow 2 (Fintype.card F) hq1]; ring
  omega

/-- Number of entries in the `(principalSeries, splitSemisimple)` block divisible by `ℓ` is at most
`principalSeriesDivQuadrupleCount F ℓ`. -/
private theorem natCard_div_ps_ss_le (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (ℓ : ℕ) :
    Nat.card {p : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} × {t : Sym2 Fˣ // ¬ t.IsDiag} //
        IsAlgIntDivisibleBy ℓ
          (gl2BlockTable F E (.principalSeries p.1.1 p.1.2)
            (.splitSemisimple p.2.1 p.2.2))} ≤
      principalSeriesDivQuadrupleCount F ℓ := by
  have : Finite (Fˣ →* ℂˣ) := finite_monoidHom_complex_units Fˣ
  have hrep_char (s : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag}) :
      ∃ q : (Fˣ →* ℂˣ) × (Fˣ →* ℂˣ), s(q.1, q.2) = s.1 :=
    Sym2.ind (fun a b => ⟨(a, b), rfl⟩) s.1
  have hrep_unit (t : {t : Sym2 Fˣ // ¬ t.IsDiag}) :
      ∃ q : Fˣ × Fˣ, s(q.1, q.2) = t.1 :=
    Sym2.ind (fun a b => ⟨(a, b), rfl⟩) t.1
  have hval_eq {s : Sym2 (Fˣ →* ℂˣ)} (hs : ¬ s.IsDiag) {χ₁ χ₂ : Fˣ →* ℂˣ} (hχ : s(χ₁, χ₂) = s)
      {t : Sym2 Fˣ} (ht : ¬ t.IsDiag) {a b : Fˣ} (hu : s(a, b) = t) :
      gl2BlockTable F E (.principalSeries s hs) (.splitSemisimple t ht) =
        (χ₁ a : ℂ) * (χ₂ b : ℂ) + (χ₁ b : ℂ) * (χ₂ a : ℂ) := by
    subst hχ; subst hu; exact gl2BlockTable_principalSeries_mk_splitSemisimple_mk χ₁ χ₂ hs a b ht
  rw [principalSeriesDivQuadrupleCount_def]
  refine Nat.card_le_card_of_injective
    (fun p =>
      let c := (hrep_char p.1.1).choose
      let u := (hrep_unit p.1.2).choose
      ⟨(c.1, c.2, u.1, u.2),
        Sym2.mk_isDiag_iff.not.mp ((hrep_char p.1.1).choose_spec.symm ▸ p.1.1.2),
        Sym2.mk_isDiag_iff.not.mp ((hrep_unit p.1.2).choose_spec.symm ▸ p.1.2.2), by
          have hp := p.2
          rwa [hval_eq p.1.1.2 (hrep_char p.1.1).choose_spec p.1.2.2
            (hrep_unit p.1.2).choose_spec] at hp⟩)
    fun p₁ p₂ h => by
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hc1, hc2, hu1, hu2⟩
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · rw [← (hrep_char p₁.1.1).choose_spec, ← (hrep_char p₂.1.1).choose_spec, hc1, hc2]
      · rw [← (hrep_unit p₁.1.2).choose_spec, ← (hrep_unit p₂.1.2).choose_spec, hu1, hu2]

/-- Number of entries in the `(cuspidal, elliptic)` block divisible by `ℓ` is at most
`cuspidalDivPairCount F E ℓ`. -/
private theorem natCard_div_cusp_ell_le (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (ℓ : ℕ) :
    Nat.card {p : Quotient (TauCeti.gl2CuspidalSetoid F E) × Quotient (gl2EllipticSetoid F E) //
        IsAlgIntDivisibleBy ℓ (gl2BlockTable F E (.cuspidal p.1) (.elliptic p.2))} ≤
      cuspidalDivPairCount F E ℓ := by
  have : Finite E := Module.finite_of_finite F
  rw [cuspidalDivPairCount_def]
  refine Nat.card_le_card_of_injective
    (fun p =>
      let θ := (Quotient.exists_rep p.1.1).choose
      let α := (Quotient.exists_rep p.1.2).choose
      ⟨(θ.1, α.1), θ.2, α.2, by
        have hθ := (Quotient.exists_rep p.1.1).choose_spec
        have hα := (Quotient.exists_rep p.1.2).choose_spec
        have hp := p.2
        rw [← hθ, ← hα, gl2BlockTable_cuspidal_mk_elliptic_mk] at hp
        have hneg : -(θ.1 α.1 : ℂ) - (θ.1 (α.1 ^ Fintype.card F) : ℂ) =
            -((θ.1 α.1 : ℂ) + (θ.1 (α.1 ^ Fintype.card F) : ℂ)) := by ring
        rwa [hneg, isAlgIntDivisibleBy_neg_iff] at hp⟩)
    fun p₁ p₂ h => by
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hθ, hα⟩
      apply Subtype.ext; apply Prod.ext
      · rw [← (Quotient.exists_rep p₁.1.1).choose_spec,
          ← (Quotient.exists_rep p₂.1.1).choose_spec]
        exact congrArg (Quotient.mk _) (Subtype.ext hθ)
      · rw [← (Quotient.exists_rep p₁.1.2).choose_spec,
          ← (Quotient.exists_rep p₂.1.2).choose_spec]
        exact congrArg (Quotient.mk _) (Subtype.ext hα)

/-- Deterministic finite-field sandwich bounds on `nonDivEntryCount (GL (Fin 2) F) ℓ` in terms of
the sizes of the `(principalSeries, splitSemisimple)` and `(cuspidal, elliptic)` blocks, their
divisible-pair counts, and the border size `4 |F| (|F| - 1)^2`. -/
theorem nonDivEntryCount_GL2_bounds (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (ℓ : ℕ) :
    ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) ^ 2 +
        (Fintype.card F * (Fintype.card F - 1) / 2) ^ 2 ≤
      nonDivEntryCount (GL (Fin 2) F) ℓ + principalSeriesDivQuadrupleCount F ℓ +
        cuspidalDivPairCount F E ℓ ∧
    nonDivEntryCount (GL (Fin 2) F) ℓ ≤
      ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) ^ 2 +
        (Fintype.card F * (Fintype.card F - 1) / 2) ^ 2 +
        4 * Fintype.card F * (Fintype.card F - 1) ^ 2 := by
  obtain ⟨_, _⟩ := finite_cuspidal_and_elliptic_quotients F E
  have : Finite (Fˣ →* ℂˣ) := finite_monoidHom_complex_units Fˣ
  rw [nonDivEntryCount_GL2_eq_gl2BlockTable F E ℓ, natCard_gl2Table_eq_sum_regions F E]
  dsimp only
  have hzero₁ : Nat.card {p : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} ×
      Quotient (gl2EllipticSetoid F E) //
      ¬ IsAlgIntDivisibleBy ℓ (gl2BlockTable F E (.principalSeries p.1.1 p.1.2)
        (.elliptic p.2))} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨⟨⟨_, _⟩, _⟩, hp⟩ => hp (by simp [isAlgIntDivisibleBy_zero])⟩)
  have hzero₂ : Nat.card {p : Quotient (TauCeti.gl2CuspidalSetoid F E) ×
      {t : Sym2 Fˣ // ¬ t.IsDiag} //
      ¬ IsAlgIntDivisibleBy ℓ (gl2BlockTable F E (.cuspidal p.1)
        (.splitSemisimple p.2.1 p.2.2))} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨⟨_, ⟨_, _⟩⟩, hp⟩ => hp (by simp [isAlgIntDivisibleBy_zero])⟩)
  rw [hzero₁, hzero₂, add_zero, add_zero]
  have h1 := natCard_not_add_natCard
    (fun p : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} × {t : Sym2 Fˣ // ¬ t.IsDiag} =>
      IsAlgIntDivisibleBy ℓ
        (gl2BlockTable F E (.principalSeries p.1.1 p.1.2) (.splitSemisimple p.2.1 p.2.2)))
  rw [Nat.card_prod, natCard_principalSeriesParam, natCard_splitSemisimpleParam, ← sq] at h1
  have h2 := natCard_not_add_natCard (fun p : Quotient (TauCeti.gl2CuspidalSetoid F E) ×
      Quotient (gl2EllipticSetoid F E) =>
    IsAlgIntDivisibleBy ℓ (gl2BlockTable F E (.cuspidal p.1) (.elliptic p.2)))
  rw [Nat.card_prod, natCard_cuspidalParam F E, natCard_ellipticParam_eq_mul_div F E, ← sq] at h2
  have hd1 := natCard_div_ps_ss_le F E ℓ
  have hd2 := natCard_div_cusp_ell_le F E ℓ
  have hborder : Nat.card {b : {p // isGL2Border F E p} //
      ¬ IsAlgIntDivisibleBy ℓ (gl2BlockTable F E b.1.1 b.1.2)} ≤
      4 * Fintype.card F * (Fintype.card F - 1) ^ 2 :=
    natCard_gl2Border F E ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  omega

/-- Deterministic finite-field sandwich bounds on `zeroEntryCount (GL (Fin 2) F)` in terms of the
two identically-zero off-diagonal blocks, the divisible-pair counts at any `ℓ`, and the border size
`4 |F| (|F| - 1)^2`. -/
theorem zeroEntryCount_GL2_bounds (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (ℓ : ℕ) :
    2 * ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) *
        (Fintype.card F * (Fintype.card F - 1) / 2) ≤ zeroEntryCount (GL (Fin 2) F) ∧
    zeroEntryCount (GL (Fin 2) F) ≤
      2 * ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) *
        (Fintype.card F * (Fintype.card F - 1) / 2) +
        principalSeriesDivQuadrupleCount F ℓ + cuspidalDivPairCount F E ℓ +
        4 * Fintype.card F * (Fintype.card F - 1) ^ 2 := by
  obtain ⟨_, _⟩ := finite_cuspidal_and_elliptic_quotients F E
  have : Finite (Fˣ →* ℂˣ) := finite_monoidHom_complex_units Fˣ
  rw [zeroEntryCount_GL2_eq_gl2BlockTable F E, natCard_gl2Table_eq_sum_regions F E]
  dsimp only
  have hall₁ : Nat.card {p : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} ×
      Quotient (gl2EllipticSetoid F E) //
      gl2BlockTable F E (.principalSeries p.1.1 p.1.2) (.elliptic p.2) = 0} =
      ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) *
        (Fintype.card F * (Fintype.card F - 1) / 2) :=
    (natCard_subtype_of_forall fun _ => by simp).trans
      (by rw [Nat.card_prod, natCard_principalSeriesParam, natCard_ellipticParam_eq_mul_div F E])
  have hall₂ : Nat.card {p : Quotient (TauCeti.gl2CuspidalSetoid F E) ×
      {t : Sym2 Fˣ // ¬ t.IsDiag} //
      gl2BlockTable F E (.cuspidal p.1) (.splitSemisimple p.2.1 p.2.2) = 0} =
      (Fintype.card F * (Fintype.card F - 1) / 2) *
        ((Fintype.card F - 1) * (Fintype.card F - 2) / 2) :=
    (natCard_subtype_of_forall fun _ => by simp).trans
      (by rw [Nat.card_prod, natCard_cuspidalParam F E, natCard_splitSemisimpleParam])
  have hz1 : Nat.card {p : {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} × {t : Sym2 Fˣ // ¬ t.IsDiag} //
      gl2BlockTable F E (.principalSeries p.1.1 p.1.2) (.splitSemisimple p.2.1 p.2.2) = 0} ≤
      principalSeriesDivQuadrupleCount F ℓ := by
    refine le_trans ?_ (natCard_div_ps_ss_le F E ℓ)
    exact Nat.card_le_card_of_injective
      (fun p => ⟨p.1, by rw [p.2]; exact isAlgIntDivisibleBy_zero ℓ⟩)
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hz2 : Nat.card {p : Quotient (TauCeti.gl2CuspidalSetoid F E) ×
      Quotient (gl2EllipticSetoid F E) //
      gl2BlockTable F E (.cuspidal p.1) (.elliptic p.2) = 0} ≤ cuspidalDivPairCount F E ℓ := by
    refine le_trans ?_ (natCard_div_cusp_ell_le F E ℓ)
    exact Nat.card_le_card_of_injective
      (fun p => ⟨p.1, by rw [p.2]; exact isAlgIntDivisibleBy_zero ℓ⟩)
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hborder : Nat.card {b : {p // isGL2Border F E p} // gl2BlockTable F E b.1.1 b.1.2 = 0} ≤
      4 * Fintype.card F * (Fintype.card F - 1) ^ 2 :=
    natCard_gl2Border F E ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [hall₁, hall₂, mul_comm (Fintype.card F * (Fintype.card F - 1) / 2), mul_assoc 2]
  omega

/-- Cast formulas on `OddPrimePow` for `((q - 1)(q - 2) / 2 : ℝ)` and `(q(q - 1) / 2 : ℝ)`. -/
private theorem coe_split_and_elliptic_sizes (q : OddPrimePow) :
    (((q.1 - 1) * (q.1 - 2) / 2 : ℕ) : ℝ) = ((q.1 : ℝ) - 1) * ((q.1 : ℝ) - 2) / 2 ∧
    ((q.1 * (q.1 - 1) / 2 : ℕ) : ℝ) = (q.1 : ℝ) * ((q.1 : ℝ) - 1) / 2 := by
  have hq3 : 3 ≤ q.1 := q.three_le_val
  have hA_nat : 2 * ((q.1 - 1) * (q.1 - 2) / 2) = (q.1 - 1) * (q.1 - 2) := by
    have h := two_mul_natCard_splitSemisimpleParam (Fq q)
    rw [natCard_splitSemisimpleParam, card_Fq] at h; exact h
  have hB_nat : 2 * (q.1 * (q.1 - 1) / 2) = q.1 * (q.1 - 1) := by
    have h := two_mul_natCard_ellipticParam (Fq q) (QuadraticExt (Fq q))
    rw [natCard_ellipticParam_eq_mul_div, card_Fq] at h; exact h
  have hA_real : (2 : ℝ) * (((q.1 - 1) * (q.1 - 2) / 2 : ℕ) : ℝ) =
      ((q.1 : ℝ) - 1) * ((q.1 : ℝ) - 2) := by
    have hc : ((2 * ((q.1 - 1) * (q.1 - 2) / 2) : ℕ) : ℝ) = (((q.1 - 1) * (q.1 - 2) : ℕ) : ℝ) := by
      exact_mod_cast hA_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hc
    simpa using hc
  have hB_real : (2 : ℝ) * ((q.1 * (q.1 - 1) / 2 : ℕ) : ℝ) = (q.1 : ℝ) * ((q.1 : ℝ) - 1) := by
    have hc : ((2 * (q.1 * (q.1 - 1) / 2) : ℕ) : ℝ) = ((q.1 * (q.1 - 1) : ℕ) : ℝ) := by
      exact_mod_cast hB_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hc; simpa using hc
  exact ⟨by linarith, by linarith⟩

/-- Helper upgrading a pointwise bound `|f q| ≤ Q_PS + Q_Cusp + 6 q ^ 3` to `O_ε(q ^ (3 + ε))`. -/
private theorem isUniformBigO_of_le_quad_cusp_add_cube {f : OddPrimePow → ℝ} {ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ q : OddPrimePow, |f q| ≤
      (principalSeriesDivQuadrupleCount (Fq q) ℓ : ℝ) +
        (cuspidalDivPairCount (Fq q) (QuadraticExt (Fq q)) ℓ : ℝ) + 6 * (q.1 : ℝ) ^ 3) :
    IsUniformBigO f (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) := by
  have hg : ∀ q : OddPrimePow, 0 < (q.1 : ℝ) ^ ((3 : ℝ) + ε) := fun q =>
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.pos_val) _
  rw [isUniformBigO_iff_le_mul hg]
  obtain ⟨C₁, hC₁, hPS⟩ :=
    (isUniformBigO_iff_le_mul hg).mp (principalSeriesDivQuadrupleCount_isUniformBigO ℓ hℓ hε)
  obtain ⟨C₂, hC₂, hCusp⟩ :=
    (isUniformBigO_iff_le_mul hg).mp (cuspidalDivPairCount_isUniformBigO ℓ hℓ hε)
  refine ⟨C₁ + C₂ + 6, by positivity, fun q => ?_⟩
  have hq3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.three_le_val
  have hcube_le : (q.1 : ℝ) ^ 3 ≤ (q.1 : ℝ) ^ ((3 : ℝ) + ε) := by
    rw [← Real.rpow_natCast (q.1 : ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h1 := hPS q; have h2 := hCusp q
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at h1; rw [abs_of_nonneg (Nat.cast_nonneg _)] at h2
  linarith [hf q]

/-- Helper converting `IsUniformBigO` against `q ^ (3 + ε)` to `=O[Filter.atTop]`. -/
private theorem isBigO_rpow_three_add {f : OddPrimePow → ℝ} {ε : ℝ}
    (h : IsUniformBigO f (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε))) :
    f =O[Filter.atTop] (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) :=
  h.isBigO (fun q => Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.pos_val) _) Filter.atTop

/-- Uniform quantitative estimate `N_ℓ(q) = q ^ 4 / 2 + O_ε(q ^ (3 + ε))` over all odd prime
powers `q`, for any prime `ℓ` and `ε > 0`. -/
theorem nEll_sub_half_pow_four_isUniformBigO (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {ε : ℝ} (hε : 0 < ε) :
    IsUniformBigO (fun q : OddPrimePow ↦ (nEll ℓ q : ℝ) - (q.1 : ℝ) ^ 4 / 2)
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) := by
  refine isUniformBigO_of_le_quad_cusp_add_cube hℓ hε fun q => ?_
  obtain ⟨hb_lo, hb_hi⟩ := nonDivEntryCount_GL2_bounds (Fq q) (QuadraticExt (Fq q)) ℓ
  rw [← nEll_def, card_Fq] at hb_lo hb_hi
  obtain ⟨hA, hB⟩ := coe_split_and_elliptic_sizes q
  have hlo : (((q.1 - 1) * (q.1 - 2) / 2 : ℕ) : ℝ) ^ 2 + ((q.1 * (q.1 - 1) / 2 : ℕ) : ℝ) ^ 2 ≤
      (nEll ℓ q : ℝ) + (principalSeriesDivQuadrupleCount (Fq q) ℓ : ℝ) +
        (cuspidalDivPairCount (Fq q) (QuadraticExt (Fq q)) ℓ : ℝ) := by exact_mod_cast hb_lo
  have hhi : (nEll ℓ q : ℝ) ≤
      (((q.1 - 1) * (q.1 - 2) / 2 : ℕ) : ℝ) ^ 2 + ((q.1 * (q.1 - 1) / 2 : ℕ) : ℝ) ^ 2 +
        4 * (q.1 : ℝ) * ((q.1 : ℝ) - 1) ^ 2 := by
    have hc : (nEll ℓ q : ℝ) ≤ ((((q.1 - 1) * (q.1 - 2) / 2) ^ 2 + (q.1 * (q.1 - 1) / 2) ^ 2 +
        4 * q.1 * (q.1 - 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hb_hi
    push_cast [Nat.cast_sub q.one_lt_val.le] at hc; exact hc
  rw [hA, hB] at hlo hhi
  have hq3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.three_le_val
  have hpoly_lo : (q.1 : ℝ) ^ 4 / 2 - 2 * (q.1 : ℝ) ^ 3 ≤
      (((q.1 : ℝ) - 1) * ((q.1 : ℝ) - 2) / 2) ^ 2 + ((q.1 : ℝ) * ((q.1 : ℝ) - 1) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((q.1 : ℝ) - 3)]
  have hpoly_hi :
      (((q.1 : ℝ) - 1) * ((q.1 : ℝ) - 2) / 2) ^ 2 + ((q.1 : ℝ) * ((q.1 : ℝ) - 1) / 2) ^ 2 +
        4 * (q.1 : ℝ) * ((q.1 : ℝ) - 1) ^ 2 ≤ (q.1 : ℝ) ^ 4 / 2 + 4 * (q.1 : ℝ) ^ 3 := by
    nlinarith [sq_nonneg ((q.1 : ℝ) - 3)]
  have h0_ps := Nat.cast_nonneg (α := ℝ) (principalSeriesDivQuadrupleCount (Fq q) ℓ)
  have h0_cu := Nat.cast_nonneg (α := ℝ) (cuspidalDivPairCount (Fq q) (QuadraticExt (Fq q)) ℓ)
  have h0_c3 : (0 : ℝ) ≤ (q.1 : ℝ) ^ 3 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Asymptotic `=O[atTop]` companion to `nEll_sub_half_pow_four_isUniformBigO`. -/
theorem nEll_sub_half_pow_four_isBigO (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {ε : ℝ} (hε : 0 < ε) :
    (fun q : OddPrimePow ↦ (nEll ℓ q : ℝ) - (q.1 : ℝ) ^ 4 / 2) =O[Filter.atTop]
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) :=
  isBigO_rpow_three_add (nEll_sub_half_pow_four_isUniformBigO ℓ hℓ hε)

/-- Uniform quantitative estimate `M_0(q) = q ^ 4 / 2 + O_ε(q ^ (3 + ε))` for the zero-entry count
across all odd prime powers `q`, for every `ε > 0`. -/
theorem mZero_sub_half_pow_four_isUniformBigO {ε : ℝ} (hε : 0 < ε) :
    IsUniformBigO (fun q : OddPrimePow ↦ (mZero q : ℝ) - (q.1 : ℝ) ^ 4 / 2)
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) := by
  refine isUniformBigO_of_le_quad_cusp_add_cube Nat.prime_two hε fun q => ?_
  obtain ⟨hb_lo, hb_hi⟩ := zeroEntryCount_GL2_bounds (Fq q) (QuadraticExt (Fq q)) 2
  rw [← mZero_def, card_Fq] at hb_lo hb_hi
  obtain ⟨hA, hB⟩ := coe_split_and_elliptic_sizes q
  have hlo : 2 * (((q.1 - 1) * (q.1 - 2) / 2 : ℕ) : ℝ) * ((q.1 * (q.1 - 1) / 2 : ℕ) : ℝ) ≤
      (mZero q : ℝ) := by exact_mod_cast hb_lo
  have hhi : (mZero q : ℝ) ≤
      2 * (((q.1 - 1) * (q.1 - 2) / 2 : ℕ) : ℝ) * ((q.1 * (q.1 - 1) / 2 : ℕ) : ℝ) +
        (principalSeriesDivQuadrupleCount (Fq q) 2 : ℝ) +
        (cuspidalDivPairCount (Fq q) (QuadraticExt (Fq q)) 2 : ℝ) +
        4 * (q.1 : ℝ) * ((q.1 : ℝ) - 1) ^ 2 := by
    have hc : (mZero q : ℝ) ≤ ((2 * ((q.1 - 1) * (q.1 - 2) / 2) * (q.1 * (q.1 - 1) / 2) +
        principalSeriesDivQuadrupleCount (Fq q) 2 +
        cuspidalDivPairCount (Fq q) (QuadraticExt (Fq q)) 2 +
        4 * q.1 * (q.1 - 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hb_hi
    push_cast [Nat.cast_sub q.one_lt_val.le] at hc; exact hc
  rw [hA, hB] at hlo hhi
  have hq3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.three_le_val
  have hpoly_lo : (q.1 : ℝ) ^ 4 / 2 - 2 * (q.1 : ℝ) ^ 3 ≤
      2 * (((q.1 : ℝ) - 1) * ((q.1 : ℝ) - 2) / 2) * ((q.1 : ℝ) * ((q.1 : ℝ) - 1) / 2) := by
    nlinarith [sq_nonneg ((q.1 : ℝ) - 3)]
  have hpoly_hi :
      2 * (((q.1 : ℝ) - 1) * ((q.1 : ℝ) - 2) / 2) * ((q.1 : ℝ) * ((q.1 : ℝ) - 1) / 2) +
        4 * (q.1 : ℝ) * ((q.1 : ℝ) - 1) ^ 2 ≤ (q.1 : ℝ) ^ 4 / 2 + 4 * (q.1 : ℝ) ^ 3 := by
    nlinarith [sq_nonneg ((q.1 : ℝ) - 3)]
  have h0_ps := Nat.cast_nonneg (α := ℝ) (principalSeriesDivQuadrupleCount (Fq q) 2)
  have h0_cu := Nat.cast_nonneg (α := ℝ) (cuspidalDivPairCount (Fq q) (QuadraticExt (Fq q)) 2)
  have h0_c3 : (0 : ℝ) ≤ (q.1 : ℝ) ^ 3 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Asymptotic `=O[atTop]` companion to `mZero_sub_half_pow_four_isUniformBigO`. -/
theorem mZero_sub_half_pow_four_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun q : OddPrimePow ↦ (mZero q : ℝ) - (q.1 : ℝ) ^ 4 / 2) =O[Filter.atTop]
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) :=
  isBigO_rpow_three_add (mZero_sub_half_pow_four_isUniformBigO hε)

/-- Combined quantitative estimate for `N_ℓ(q)` and `M_0(q)`: for every prime `ℓ` and `ε > 0`,
both `N_ℓ(q) - q ^ 4 / 2` and `M_0(q) - q ^ 4 / 2` are `O_ε(q ^ (3 + ε))`. -/
theorem nEll_and_mZero_sub_half_pow_four_isUniformBigO (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {ε : ℝ}
    (hε : 0 < ε) :
    IsUniformBigO (fun q : OddPrimePow ↦ (nEll ℓ q : ℝ) - (q.1 : ℝ) ^ 4 / 2)
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) ∧
    IsUniformBigO (fun q : OddPrimePow ↦ (mZero q : ℝ) - (q.1 : ℝ) ^ 4 / 2)
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) :=
  ⟨nEll_sub_half_pow_four_isUniformBigO ℓ hℓ hε, mZero_sub_half_pow_four_isUniformBigO hε⟩

/-- Asymptotic `=O[atTop]` companion to `nEll_and_mZero_sub_half_pow_four_isUniformBigO`. -/
theorem nEll_and_mZero_sub_half_pow_four_isBigO (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {ε : ℝ} (hε : 0 < ε) :
    ((fun q : OddPrimePow ↦ (nEll ℓ q : ℝ) - (q.1 : ℝ) ^ 4 / 2) =O[Filter.atTop]
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε))) ∧
    ((fun q : OddPrimePow ↦ (mZero q : ℝ) - (q.1 : ℝ) ^ 4 / 2) =O[Filter.atTop]
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε))) :=
  ⟨nEll_sub_half_pow_four_isBigO ℓ hℓ hε, mZero_sub_half_pow_four_isBigO hε⟩

/-- Uniform quantitative estimate `M_0'(q) = q ^ 4 / 2 + O_ε(q ^ (3 + ε))` for the nonzero-entry
count across all odd prime powers `q`, for every `ε > 0`. -/
theorem mZeroPrime_sub_half_pow_four_isUniformBigO {ε : ℝ} (hε : 0 < ε) :
    IsUniformBigO (fun q : OddPrimePow ↦ (mZeroPrime q : ℝ) - (q.1 : ℝ) ^ 4 / 2)
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) := by
  have hg : ∀ q : OddPrimePow, 0 < (q.1 : ℝ) ^ ((3 : ℝ) + ε) := fun q =>
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.pos_val) _
  rw [isUniformBigO_iff_le_mul hg]
  obtain ⟨C₀, hC₀, hm0⟩ :=
    (isUniformBigO_iff_le_mul hg).mp (mZero_sub_half_pow_four_isUniformBigO hε)
  refine ⟨C₀ + 2, by positivity, fun q => ?_⟩
  have hq3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.three_le_val
  have hsum : (mZero q : ℝ) + (mZeroPrime q : ℝ) = ((q.1 : ℝ) ^ 2 - 1) ^ 2 := by
    have hc : ((mZero q + mZeroPrime q : ℕ) : ℝ) = (((q.1 ^ 2 - 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast mZero_add_mZeroPrime q
    push_cast [Nat.cast_sub (Nat.one_le_pow 2 q.1 q.pos_val)] at hc; exact hc
  have hdiff : (mZeroPrime q : ℝ) - (q.1 : ℝ) ^ 4 / 2 =
      (-2 * (q.1 : ℝ) ^ 2 + 1) - ((mZero q : ℝ) - (q.1 : ℝ) ^ 4 / 2) := by linarith
  have hrem : |-2 * (q.1 : ℝ) ^ 2 + 1| ≤ 2 * (q.1 : ℝ) ^ 3 :=
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hcube_le : (q.1 : ℝ) ^ 3 ≤ (q.1 : ℝ) ^ ((3 : ℝ) + ε) :=
    Real.rpow_natCast (q.1 : ℝ) 3 ▸
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  rw [hdiff]
  linarith [abs_sub (-2 * (q.1 : ℝ) ^ 2 + 1) ((mZero q : ℝ) - (q.1 : ℝ) ^ 4 / 2), hrem, hm0 q]

/-- Asymptotic `=O[atTop]` companion to `mZeroPrime_sub_half_pow_four_isUniformBigO`. -/
theorem mZeroPrime_sub_half_pow_four_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun q : OddPrimePow ↦ (mZeroPrime q : ℝ) - (q.1 : ℝ) ^ 4 / 2) =O[Filter.atTop]
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) :=
  isBigO_rpow_three_add (mZeroPrime_sub_half_pow_four_isUniformBigO hε)

/-- Prime-power quantitative estimate: for every prime `ℓ`, `1 ≤ r`, and `ε > 0`,
`N_{ℓ^r}(q) = q ^ 4 / 2 + O_ε(q ^ (3 + ε))`. -/
theorem nEll_pow_sub_half_pow_four_isUniformBigO (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    IsUniformBigO (fun q : OddPrimePow ↦ (nEll (ℓ ^ r) q : ℝ) - (q.1 : ℝ) ^ 4 / 2)
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) := by
  have hg : ∀ q : OddPrimePow, 0 < (q.1 : ℝ) ^ ((3 : ℝ) + ε) := fun q =>
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.pos_val) _
  rw [isUniformBigO_iff_le_mul hg]
  obtain ⟨C₁, hC₁, hN⟩ :=
    (isUniformBigO_iff_le_mul hg).mp (nEll_sub_half_pow_four_isUniformBigO ℓ hℓ hε)
  obtain ⟨C₂, hC₂, hM⟩ :=
    (isUniformBigO_iff_le_mul hg).mp (mZeroPrime_sub_half_pow_four_isUniformBigO hε)
  refine ⟨C₁ + C₂, by positivity, fun q => ?_⟩
  have hle₁ : (nEll ℓ q : ℝ) ≤ (nEll (ℓ ^ r) q : ℝ) := by
    rw [nEll_def, nEll_def]; exact_mod_cast nonDivEntryCount_le_pow (GL (Fin 2) (Fq q)) ℓ hr
  have hle₂ : (nEll (ℓ ^ r) q : ℝ) ≤ (mZeroPrime q : ℝ) := by
    rw [nEll_def, mZeroPrime_def]
    exact_mod_cast nonDivEntryCount_le_nonzeroEntryCount (GL (Fin 2) (Fq q)) (ℓ ^ r)
  have hN' := abs_le.mp (hN q); have hM' := abs_le.mp (hM q)
  have hpos₁ : 0 ≤ C₁ * (q.1 : ℝ) ^ ((3 : ℝ) + ε) := by positivity
  have hpos₂ : 0 ≤ C₂ * (q.1 : ℝ) ^ ((3 : ℝ) + ε) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Asymptotic `=O[atTop]` companion to `nEll_pow_sub_half_pow_four_isUniformBigO`. -/
theorem nEll_pow_sub_half_pow_four_isBigO (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε : 0 < ε) :
    (fun q : OddPrimePow ↦ (nEll (ℓ ^ r) q : ℝ) - (q.1 : ℝ) ^ 4 / 2) =O[Filter.atTop]
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + ε)) :=
  isBigO_rpow_three_add (nEll_pow_sub_half_pow_four_isUniformBigO ℓ hℓ hr hε)

/-! ### Main asymptotic density limits and prime-power corollary -/

/-- Any function `f : OddPrimePow → ℝ` satisfying `f(q) = q ^ 4 / 2 + O(q ^ (7 / 2))` satisfies
`f(q) / q ^ 4 → 1 / 2` along `Filter.atTop`. -/
private theorem tendsto_div_pow_four_half_of_isUniformBigO {f : OddPrimePow → ℝ}
    (hf : IsUniformBigO (fun q : OddPrimePow ↦ f q - (q.1 : ℝ) ^ 4 / 2)
      (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ ((3 : ℝ) + (1 / 2 : ℝ)))) :
    Filter.Tendsto (fun q : OddPrimePow ↦ f q / (q.1 : ℝ) ^ 4) Filter.atTop
      (nhds (1 / 2 : ℝ)) := by
  have hg : ∀ q : OddPrimePow, 0 < (q.1 : ℝ) ^ ((3 : ℝ) + (1 / 2 : ℝ)) := fun q =>
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.pos_val) _
  obtain ⟨C, _, hC⟩ := (isUniformBigO_iff_le_mul hg).mp hf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htend : Filter.Tendsto (fun q : OddPrimePow ↦ C * (q.1 : ℝ) ^ (-(1 / 2 : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      OddPrimePow.tendsto_coe_real_atTop).const_mul C
    rw [mul_zero] at h0; exact h0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) htend
  have hq_pos : 0 < (q.1 : ℝ) := Nat.cast_pos.mpr q.pos_val
  have hq4_pos : 0 < (q.1 : ℝ) ^ 4 := by positivity
  rw [Real.norm_eq_abs, show f q / (q.1 : ℝ) ^ 4 - 1 / 2 =
      (f q - (q.1 : ℝ) ^ 4 / 2) / (q.1 : ℝ) ^ 4 by field_simp, abs_div, abs_of_pos hq4_pos]
  calc
    |f q - (q.1 : ℝ) ^ 4 / 2| / (q.1 : ℝ) ^ 4
      ≤ (C * (q.1 : ℝ) ^ ((3 : ℝ) + (1 / 2 : ℝ))) / (q.1 : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right (hC q) hq4_pos.le
    _ = C * ((q.1 : ℝ) ^ ((3 : ℝ) + (1 / 2 : ℝ)) / (q.1 : ℝ) ^ (4 : ℝ)) := by
        rw [← Real.rpow_natCast (q.1 : ℝ) 4]; push_cast; ring
    _ = C * (q.1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_sub hq_pos]; norm_num

/-- `(1 - 1 / q ^ 2) ^ 2 → 1` along `Filter.atTop` on `OddPrimePow`. -/
private theorem tendsto_sq_sub_one_div_pow_four :
    Filter.Tendsto (fun q : OddPrimePow ↦ (((q.1 : ℝ) ^ 2 - 1) ^ 2) / (q.1 : ℝ) ^ 4)
      Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun q : OddPrimePow ↦ (q.1 : ℝ) ^ (-(2 : ℝ)))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp OddPrimePow.tendsto_coe_real_atTop
  have heq : (fun q : OddPrimePow ↦ (((q.1 : ℝ) ^ 2 - 1) ^ 2) / (q.1 : ℝ) ^ 4) =
      fun q : OddPrimePow ↦ (1 - (q.1 : ℝ) ^ (-(2 : ℝ))) ^ 2 := by
    ext q
    have hq_pos : 0 < (q.1 : ℝ) := Nat.cast_pos.mpr q.pos_val
    have hpow : (q.1 : ℝ) ^ (-(2 : ℝ)) = 1 / (q.1 : ℝ) ^ 2 := by
      rw [Real.rpow_neg hq_pos.le, ← Real.rpow_natCast (q.1 : ℝ) 2, one_div]; norm_num
    rw [hpow]; field_simp
  rw [heq]
  simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 2

/-- For every prime `ℓ` and exponent `r ≥ 1`, the proportion `𝔡_{ℓ^r}(q)` of all character-table
entries of $\mathrm{GL}_2(\mathbb{F}_q)$ not divisible by `ℓ ^ r` tends to `1 / 2` as `q → ∞` over
odd prime powers. -/
theorem tendsto_dEll_pow (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (dEll (ℓ ^ r)) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hnum := tendsto_div_pow_four_half_of_isUniformBigO
    (nEll_pow_sub_half_pow_four_isUniformBigO ℓ hℓ hr (by norm_num : (0 : ℝ) < 1 / 2))
  have hquot := hnum.div tendsto_sq_sub_one_div_pow_four one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr fun q => ?_
  have hq4_ne : (q.1 : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr q.ne_zero_val)
  dsimp only [Pi.div_apply]; rw [dEll_def, div_div_div_cancel_right₀ hq4_ne]

/-- For every prime `ℓ` and `r ≥ 1`, the complementary proportion `1 - 𝔡_{ℓ^r}(q)` of entries
divisible by `ℓ ^ r` tends to `1 / 2` as `q → ∞` over odd prime powers. -/
theorem tendsto_one_sub_dEll_pow (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun q : OddPrimePow ↦ 1 - dEll (ℓ ^ r) q) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_dEll_pow ℓ hℓ hr)
  norm_num at h; exact h

/-- For every prime `ℓ` and `r ≥ 1`, the proportion `𝔞_{ℓ^r}(q)` of nonzero character-table
entries of $\mathrm{GL}_2(\mathbb{F}_q)$ not divisible by `ℓ ^ r` tends to `1` as `q → ∞` over odd
prime powers. -/
theorem tendsto_aEll_pow (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (aEll (ℓ ^ r)) Filter.atTop (nhds (1 : ℝ)) := by
  have hnum := tendsto_div_pow_four_half_of_isUniformBigO
    (nEll_pow_sub_half_pow_four_isUniformBigO ℓ hℓ hr (by norm_num : (0 : ℝ) < 1 / 2))
  have hden := tendsto_div_pow_four_half_of_isUniformBigO
    (mZeroPrime_sub_half_pow_four_isUniformBigO (by norm_num : (0 : ℝ) < 1 / 2))
  have hquot := hnum.div hden (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hquot
  refine hquot.congr fun q => ?_
  have hq4_ne : (q.1 : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr q.ne_zero_val)
  dsimp only [Pi.div_apply]; rw [aEll_def, div_div_div_cancel_right₀ hq4_ne]

/-- Combined prime-power density limits: for every prime `ℓ` and `r ≥ 1`,
`𝔡_{ℓ^r}(q) → 1 / 2` and `𝔞_{ℓ^r}(q) → 1` as `q → ∞` over odd prime powers. -/
theorem tendsto_dEll_pow_and_aEll_pow (ℓ : ℕ) (hℓ : Nat.Prime ℓ) {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (dEll (ℓ ^ r)) Filter.atTop (nhds (1 / 2 : ℝ)) ∧
    Filter.Tendsto (aEll (ℓ ^ r)) Filter.atTop (nhds (1 : ℝ)) :=
  ⟨tendsto_dEll_pow ℓ hℓ hr, tendsto_aEll_pow ℓ hℓ hr⟩

/-- For every prime `ℓ`, the proportion `𝔡_ℓ(q)` of all entries in the character table of
$\mathrm{GL}_2(\mathbb{F}_q)$ not divisible by `ℓ` tends to `1 / 2` as `q → ∞` over odd prime
powers. -/
theorem tendsto_dEll (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    Filter.Tendsto (dEll ℓ) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  simpa only [pow_one] using tendsto_dEll_pow ℓ hℓ le_rfl

/-- For every prime `ℓ`, the proportion `1 - 𝔡_ℓ(q)` of entries in the character table of
$\mathrm{GL}_2(\mathbb{F}_q)$ divisible by `ℓ` tends to `1 / 2` as `q → ∞` over odd prime powers.
-/
theorem tendsto_one_sub_dEll (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    Filter.Tendsto (fun q : OddPrimePow ↦ 1 - dEll ℓ q) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  simpa only [pow_one] using tendsto_one_sub_dEll_pow ℓ hℓ le_rfl

/-- For every prime `ℓ`, the proportion `𝔞_ℓ(q)` of nonzero entries in the character table of
$\mathrm{GL}_2(\mathbb{F}_q)$ not divisible by `ℓ` tends to `1` as `q → ∞` over odd prime powers.
-/
theorem tendsto_aEll (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    Filter.Tendsto (aEll ℓ) Filter.atTop (nhds (1 : ℝ)) := by
  simpa only [pow_one] using tendsto_aEll_pow ℓ hℓ le_rfl

/-- Main asymptotic density formulas for $\mathrm{GL}_2(\mathbb{F}_q)$: for every rational prime
`ℓ`, `lim_{q → ∞} 𝔡_ℓ(q) = 1 / 2` and `lim_{q → ∞} 𝔞_ℓ(q) = 1` over odd prime powers `q`. -/
theorem tendsto_dEll_and_aEll (ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    Filter.Tendsto (dEll ℓ) Filter.atTop (nhds (1 / 2 : ℝ)) ∧
    Filter.Tendsto (aEll ℓ) Filter.atTop (nhds (1 : ℝ)) :=
  ⟨tendsto_dEll ℓ hℓ, tendsto_aEll ℓ hℓ⟩

/-! ### Non-vacuity and concrete witnesses on $\mathrm{GL}_2(\mathbb{F}_3)$ and $\mathbb{F}_5$ -/

/-- `(1 : ℂ)` is not divisible by any natural number `n ≠ 1` in the ring of algebraic integers. -/
theorem not_isAlgIntDivisibleBy_one {n : ℕ} (hn : n ≠ 1) : ¬ IsAlgIntDivisibleBy n 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [isAlgIntDivisibleBy_def]; rintro ⟨w, _, h⟩; norm_num at h
  · rw [isAlgIntDivisibleBy_iff_div_isIntegral hn0]
    intro hint
    have hrat : ((1 : ℂ) / (n : ℂ)) = algebraMap ℚ ℂ ((1 : ℚ) / (n : ℚ)) := by simp
    rw [hrat, isIntegral_algebraMap_iff (A := ℚ) (B := ℂ),
      IsIntegrallyClosed.isIntegral_iff] at hint
    obtain ⟨z, hz⟩ := hint
    have h1 : z * (n : ℤ) = 1 := by
      have hz_rat : (z : ℚ) = 1 / n := by simpa using hz
      exact_mod_cast (eq_div_iff (Nat.cast_ne_zero.mpr hn0)).mp hz_rat
    exact hn (Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp ⟨z, (mul_comm (n : ℤ) z ▸ h1).symm⟩))

/-- For every finite group `G` and every `n ≠ 1`, the character table of `G` contains at least one
entry not divisible by `n` (namely the trivial character at the identity class). -/
theorem nonDivEntryCount_pos (G : Type*) [Group G] [Finite G] {n : ℕ} (hn : n ≠ 1) :
    0 < nonDivEntryCount G n := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [nonDivEntryCount_def]
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one ℂ G
  have hndiv : ¬ IsAlgIntDivisibleBy n (TauCeti.characterTable ℂ G i₀ (ConjClasses.mk 1)) := by
    rw [TauCeti.characterTable_apply, hi₀]; exact not_isAlgIntDivisibleBy_one hn
  have : Nonempty {p : Fin (Nat.card (ConjClasses G)) × ConjClasses G //
      ¬ IsAlgIntDivisibleBy n (TauCeti.characterTable ℂ G p.1 p.2)} :=
    ⟨⟨(i₀, ConjClasses.mk 1), hndiv⟩⟩
  exact Nat.card_pos

/-- For every `n ≠ 1` and odd prime power `q`, `0 < nEll n q`, `6 ≤ mZero q`, `0 < dEll n q`,
`dEll n q < 1`, `0 < aEll n q`, and `aEll n q ≤ 1`. -/
theorem nEll_dEll_aEll_bounds {n : ℕ} (hn : n ≠ 1) (q : OddPrimePow) :
    0 < nEll n q ∧ 6 ≤ mZero q ∧ 0 < dEll n q ∧ dEll n q < 1 ∧ 0 < aEll n q ∧ aEll n q ≤ 1 := by
  have hn_pos : 0 < nEll n q := by rw [nEll_def]; exact nonDivEntryCount_pos (GL (Fin 2) (Fq q)) hn
  have hm0_ge : 6 ≤ mZero q := by
    obtain ⟨hlo, _⟩ := zeroEntryCount_GL2_bounds (Fq q) (QuadraticExt (Fq q)) 2
    rw [← mZero_def, card_Fq] at hlo
    have hq3 : 3 ≤ q.1 := q.three_le_val
    have hA_ge : 1 ≤ (q.1 - 1) * (q.1 - 2) / 2 := Nat.div_pos
      (by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ q.1),
        Nat.sub_add_cancel (by omega : 2 ≤ q.1)]) (by decide)
    have hB_ge : 3 ≤ q.1 * (q.1 - 1) / 2 := by
      have h6 : 6 ≤ q.1 * (q.1 - 1) := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ q.1)]
      omega
    exact le_trans (by nlinarith) hlo
  have hle_m0p : nEll n q ≤ mZeroPrime q := by
    rw [nEll_def, mZeroPrime_def]; exact nonDivEntryCount_le_nonzeroEntryCount (GL (Fin 2) (Fq q)) n
  have hsum := mZero_add_mZeroPrime q
  have hn_lt : nEll n q < (q.1 ^ 2 - 1) ^ 2 := by omega
  have hden_pos := sq_sub_one_sq_pos q
  have hm0p_pos := mZeroPrime_pos q
  refine ⟨hn_pos, hm0_ge, ?_, ?_, ?_, ?_⟩
  · rw [dEll_def]; exact div_pos (Nat.cast_pos.mpr hn_pos) hden_pos
  · rw [dEll_def, div_lt_one hden_pos]
    have hcast : (nEll n q : ℝ) < (((q.1 ^ 2 - 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hn_lt
    push_cast [Nat.cast_sub (Nat.one_le_pow 2 q.1 q.pos_val)] at hcast; exact hcast
  · rw [aEll_def]; exact div_pos (Nat.cast_pos.mpr hn_pos) (Nat.cast_pos.mpr hm0p_pos)
  · rw [aEll_def, div_le_one (Nat.cast_pos.mpr hm0p_pos)]; exact_mod_cast hle_m0p

/-- Concrete character-table verification on $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ (`q = 3`,
`64` entries) and $\mathrm{GL}_2(\mathbb{F}_5)$ (`q = 5`, `576` entries). -/
theorem concrete_GL2_three_and_five_checks :
    mZero OddPrimePow.three + mZeroPrime OddPrimePow.three = 64 ∧
    mZero OddPrimePow.five + mZeroPrime OddPrimePow.five = 576 ∧
    0 < nonDivEntryCount (GL (Fin 2) (ZMod 3)) 3 ∧
    0 < allEntryNonDivDensity (ZMod 3) 3 ∧ allEntryNonDivDensity (ZMod 3) 3 < 1 ∧
    0 < dEll 5 OddPrimePow.five ∧ dEll 5 OddPrimePow.five < 1 := by
  have hcard3 : Fintype.card (ZMod 3) = OddPrimePow.three.1 := by simp
  obtain ⟨hn3, _, hd3_pos, hd3_lt, _, _⟩ :=
    nEll_dEll_aEll_bounds (by decide : 3 ≠ 1) OddPrimePow.three
  obtain ⟨_, _, hd5_pos, hd5_lt, _, _⟩ := nEll_dEll_aEll_bounds (by decide : 5 ≠ 1) OddPrimePow.five
  rw [nonDivEntryCount_GL2_eq_nEll hcard3 3, allEntryNonDivDensity_eq_dEll hcard3 3]
  exact ⟨by simp [OddPrimePow.val_three], by simp [OddPrimePow.val_five],
    hn3, hd3_pos, hd3_lt, hd5_pos, hd5_lt⟩

/-- Concrete instantiations of the asymptotic density limits at the primes `ℓ = 2, 3, 5` and the
prime power `9 = 3 ^ 2`. -/
theorem tendsto_dEll_and_aEll_small_primes :
    (Filter.Tendsto (dEll 2) Filter.atTop (nhds (1 / 2 : ℝ)) ∧
      Filter.Tendsto (aEll 2) Filter.atTop (nhds (1 : ℝ))) ∧
    (Filter.Tendsto (dEll 3) Filter.atTop (nhds (1 / 2 : ℝ)) ∧
      Filter.Tendsto (aEll 3) Filter.atTop (nhds (1 : ℝ))) ∧
    (Filter.Tendsto (dEll 5) Filter.atTop (nhds (1 / 2 : ℝ)) ∧
      Filter.Tendsto (aEll 5) Filter.atTop (nhds (1 : ℝ))) ∧
    (Filter.Tendsto (dEll 9) Filter.atTop (nhds (1 / 2 : ℝ)) ∧
      Filter.Tendsto (aEll 9) Filter.atTop (nhds (1 : ℝ))) :=
  ⟨tendsto_dEll_and_aEll 2 Nat.prime_two, tendsto_dEll_and_aEll 3 Nat.prime_three,
   tendsto_dEll_and_aEll 5 Nat.prime_five,
   by simpa using tendsto_dEll_pow_and_aEll_pow 3 Nat.prime_three (by decide : 1 ≤ 2)⟩

end Papers.arxiv_2606_28085
