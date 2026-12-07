module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The V/L recursion for
   Macdonald's 7th Variation Schur polynomials", arXiv:2605.26775 (arXiv:2605.26775v2),
   https://arxiv.org/abs/2605.26775v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2605_26775.FlagFactorization

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Papers.arxiv_2605_26775.Elementary
import Papers.arxiv_2605_26775.Recursion
import TauCeti.Combinatorics.Young.Diagram

/-!
# Macdonald's Sum-Over-Flags Formula for 7th Variation Schur Polynomials

This module formalizes Section 3.1 ("The sum-over-flags formula") and Section 3.3 ("Proof of the
formula") of Darij Grinberg, *"The $V/L$ recursion for Macdonald's 7th Variation Schur
polynomials"*, `arXiv:2605.26775v2` (June 1, 2026; dedicated under CC0 1.0), proved under
standard Lean axioms.

Over a finite field `F` and an integral domain `A` over `F` (without assuming surjectivity of the
Frobenius endomorphism), for every `n`-dimensional `F`-vector subspace `V ≤ A` and every Young
diagram `lam` of length `lam.colLen 0 ≤ n`, Macdonald's sum-over-flags formula expresses `S_λ(V)`
as the sum over all complete flags `V = V_0 > V_1 > ... > V_n = 0` in `V` of the product
`∏_{i=0}^{n-1} H_{λ_i}(V_i // V_{i+1})` along the 1-dimensional internal quotients `V_i // V_{i+1}`.

Following Grinberg's proof by strong induction on `|λ| + n`:
* **Base case (`n = 0`)**: `lam = ⊥`, `V` has a unique complete flag of length `0`, and both sides
  evaluate to `1`.
* **Case 1 (`λ_{n-1} = 0`)**: `ℓ(λ) < n = dim_F V`, so the straight `V // L` recursion applies;
  applying the induction hypothesis to each `(n - 1)`-dimensional quotient `V // L`, reindexing
  along `completeFlagAboveLineEquiv`, rewriting `(V_i // L) // (V_{i+1} // L) = V_i // V_{i+1}`,
  appending `H_0(V_{n-1} // V_n) = 1`, and collapsing the fiberwise sum yields the formula.
* **Case 2 (`λ_{n-1} ≥ 1`)**: peeling the first column via `peelColumn` (`λ ⊖ 1`) reduces `|λ| + n`
  by `n > 0`; combining `S_λ(V) = (-1)^n π(V) (S_{λ ⊖ 1}(V))^q`, the induction hypothesis on
  `λ ⊖ 1`, `π(V) = ∏_i π(V_i // V_{i+1})`, and `-π(Q_i) φ(H_{λ_i - 1}(Q_i)) = H_{λ_i}(Q_i)`
  completes the induction.

## Main declarations

* `Papers.arxiv_2605_26775.finite_completeFlag`
* `Papers.arxiv_2605_26775.seventhSchur_eq_finsum_completeFlag`,
  `Papers.arxiv_2605_26775.seventhSchur_eq_finsum_completeFlag_finrank`,
  `Papers.arxiv_2605_26775.seventhSchur_eq_sum_completeFlag`
* `Papers.arxiv_2605_26775.instModuleFiniteDescendingChainStep`,
  `Papers.arxiv_2605_26775.finite_descendingChain`,
  `Papers.arxiv_2605_26775.seventhSchur_eq_finsum_descendingChain`
* `Papers.arxiv_2605_26775.seventhSchur_sumOverFlags_mvPolynomial_zmodTwo_witness`,
  `Papers.arxiv_2605_26775.seventhSchur_sumOverFlags_sharpness_witness`

## Source correspondence

* `mcd7frec.tex` (`arXiv:2605.26775v2`), Section 3.1 & Section 3.3:
  - `\label{thm.7.24}` -> `Papers.arxiv_2605_26775.seventhSchur_eq_finsum_completeFlag`,
    `Papers.arxiv_2605_26775.seventhSchur_eq_finsum_completeFlag_finrank`,
    `Papers.arxiv_2605_26775.seventhSchur_eq_sum_completeFlag`,
    `Papers.arxiv_2605_26775.seventhSchur_eq_finsum_descendingChain`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26775

open SeventhVariation Finset MvPolynomial

/-! ### 1. Finiteness of Complete Flags over a Finite Division Ring -/

/-- Over a finite division ring `F`, the type `Module.CompleteFlag F n V` of complete flags of
length `n` in any `F`-module `V` is finite. -/
theorem finite_completeFlag {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] (n : ℕ) :
    Finite (Module.CompleteFlag F n V) := by
  rcases isEmpty_or_nonempty (Module.CompleteFlag F n V) with hE | hNE
  · have := hE; infer_instance
  · obtain ⟨Fl₀⟩ := hNE
    have : FiniteDimensional F V := Fl₀.finiteDimensional_ambient
    have : Finite V := Module.finite_of_finite F
    have : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
    exact Finite.of_injective Module.CompleteFlag.subspace fun _ _ h ↦ Module.CompleteFlag.ext h

local instance instFiniteCompleteFlag {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] (n : ℕ) :
    Finite (Module.CompleteFlag F n V) :=
  finite_completeFlag n

/-! ### 2. Proof of Macdonald's Sum-Over-Flags Formula (`Module.CompleteFlag` Form) -/

section SumOverCompleteFlags

private lemma seventhH_congr_subspace {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {U₁ U₂ : Submodule F A}
    [Module.Finite F U₁] [Module.Finite F U₂] (hU : U₁ = U₂) (r : ℤ) :
    seventhH F U₁ r = seventhH F U₂ r := by
  subst hU; congr

private lemma internalQuotient_congr_steps {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {V₁ V₂ U₁ U₂ : Submodule F A}
    [Module.Finite F U₁] [Module.Finite F U₂] (hV : V₁ = V₂) (hU : U₁ = U₂) :
    internalQuotient F V₁ U₁ = internalQuotient F V₂ U₂ := by
  subst hV; subst hU; congr

private lemma finsum_fiberwise_of_finite {α β M : Type*} [Finite α] [Finite β]
    [AddCommMonoid M] (p : α → β) (f : α → M) :
    (∑ᶠ b : β, ∑ᶠ a : {a : α // p a = b}, f a.1) = ∑ᶠ a : α, f a := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  simp_rw [finsum_eq_sum_of_fintype]
  exact (Fintype.sum_sigma (f := fun s : (b : β) × {a : α // p a = b} ↦ f s.2.1)).symm.trans
    (Equiv.sum_comp (Equiv.sigmaFiberEquiv p) f)

private def penultimateLine {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {m : ℕ} (Fl : Module.CompleteFlag F (m + 1) V) :
    {L : Submodule F V // Module.finrank F L = 1} :=
  ⟨Fl.subspace (Fin.castSucc (Fin.last m)).rev, by
    rw [Fl.finrank_subspace, Fin.val_rev, Fin.val_castSucc, Fin.val_last]; omega⟩

private lemma penultimateLine_eq_iff {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {m : ℕ} (V : Submodule F A) (Fl : Module.CompleteFlag F (m + 1) V)
    (L : {L : Submodule F V // Module.finrank F L = 1}) :
    penultimateLine Fl = L ↔
      completeFlagStep V Fl (Fin.castSucc (Fin.last m)) = L.1.map V.subtype := by
  rw [Subtype.ext_iff, completeFlagStep_def]
  exact ⟨fun h ↦ congrArg (Submodule.map V.subtype) h,
    fun h ↦ Submodule.map_injective_of_injective V.injective_subtype h⟩

/-- **Macdonald's sum-over-flags formula (`Module.CompleteFlag` formulation).** Over any integral
domain `A` over a finite field `F` (without assuming surjectivity of Frobenius), for every
`n`-dimensional `F`-vector subspace `V ≤ A` and every Young diagram `lam` of length at most `n`,
`S_lam(V)` equals the sum over all complete flags `Fl : Module.CompleteFlag F n V` of the product
`∏_{i=0}^{n-1} H_{lam_i}(V_i // V_{i+1})` along consecutive internal quotients. -/
theorem seventhSchur_eq_finsum_completeFlag {F A : Type*} [Field F] [Finite F]
    [CommRing A] [IsDomain A] [Algebra F A] {n : ℕ} (V : Submodule F A)
    [Module.Finite F V] (hV : Module.finrank F V = n) {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) :
    seventhSchur F V lam =
      ∑ᶠ Fl : Module.CompleteFlag F n V,
        ∏ i : Fin n,
          seventhH F
            (internalQuotient F
              (completeFlagStep V Fl i.castSucc)
              (completeFlagStep V Fl i.succ))
            (lam.rowLen i) := by
  suffices key : ∀ N : ℕ, ∀ {n : ℕ} (V : Submodule F A) [Module.Finite F V],
      Module.finrank F V = n → ∀ {lam : YoungDiagram}, lam.colLen 0 ≤ n → lam.card + n = N →
      seventhSchur F V lam = ∑ᶠ Fl : Module.CompleteFlag F n V, ∏ i : Fin n,
        seventhH F (internalQuotient F (completeFlagStep V Fl i.castSucc)
          (completeFlagStep V Fl i.succ)) (lam.rowLen i) from
    key (lam.card + n) V hV hlam rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n V _ hV lam hlam hN
    rcases n with _ | m
    · have hlam_bot : lam = ⊥ := YoungDiagram.rowLen_injective <| funext fun i ↦ by
        rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega), YoungDiagram.rowLen_bot]
      let Fl₀ : Module.CompleteFlag F 0 V :=
        Module.CompleteFlag.ofBasis (Module.finBasisOfFinrankEq F V hV)
      have huniq : ∀ Fl : Module.CompleteFlag F 0 V, Fl = Fl₀ := fun Fl ↦ by
        ext i x; fin_cases i; simp [Fl.subspace_zero, Fl₀.subspace_zero]
      rw [hlam_bot, seventhSchur_bot, finsum_eq_single _ Fl₀ fun Fl hne ↦ absurd (huniq Fl) hne]
      simp
    · rcases Nat.eq_zero_or_pos (lam.rowLen m) with hrow0 | hrow_pos
      · -- Case 1: `lam.rowLen m = 0`, so `lam.colLen 0 ≤ m < m + 1 = dim_F V`.
        have hlam_le_m : lam.colLen 0 ≤ m := by
          by_contra hgt
          have : 0 < lam.rowLen m :=
            YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
          omega
        rw [seventhSchur_eq_finsum_lines V (by omega)]
        let term : Module.CompleteFlag F (m + 1) V → A := fun Fl ↦ ∏ i : Fin (m + 1),
          seventhH F (internalQuotient F (completeFlagStep V Fl i.castSucc)
            (completeFlagStep V Fl i.succ)) (lam.rowLen i)
        have hline : ∀ L : {L : Submodule F V // Module.finrank F L = 1},
            seventhSchur F (internalQuotient F V (L.1.map V.subtype)) lam =
              ∑ᶠ Fl : {Fl : Module.CompleteFlag F (m + 1) V // penultimateLine Fl = L},
                term Fl.1 := fun L ↦ by
          set LA : Submodule F A := L.1.map V.subtype
          have hLA_le : LA ≤ V := Submodule.map_subtype_le V L.1
          have hLA1 : Module.finrank F LA = 1 :=
            (Submodule.equivMapOfInjective V.subtype V.injective_subtype L.1).finrank_eq.symm.trans
              L.2
          have hQ_dim : Module.finrank F (internalQuotient F V LA) = m := by
            rw [finrank_internalQuotient F hLA_le, hV, hLA1]; omega
          rw [ih (lam.card + m) (by omega) (internalQuotient F V LA) hQ_dim hlam_le_m rfl,
            ← finsum_comp_equiv (completeFlagAboveLineEquiv hV hLA_le hLA1),
            ← finsum_comp_equiv (Equiv.subtypeEquivRight fun Fl ↦ penultimateLine_eq_iff V Fl L)]
          refine finsum_congr fun Fl ↦ ?_
          dsimp only [Equiv.subtypeEquivRight_apply, term]
          rw [Fin.prod_univ_castSucc]
          have hlast_one : seventhH F (internalQuotient F
              (completeFlagStep V Fl.1 (Fin.last m).castSucc)
              (completeFlagStep V Fl.1 (Fin.last m).succ)) (lam.rowLen (Fin.last m)) = 1 := by
            rw [Fin.val_last, hrow0, Nat.cast_zero, seventhH_zero]
          rw [hlast_one, mul_one]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hstep := internalQuotient_completeFlagAboveLineEquiv_step hV hLA_le hLA1
            ⟨Fl.1, (penultimateLine_eq_iff V Fl.1 L).mp Fl.2⟩ i
          have hsucc : i.succ.castSucc = i.castSucc.succ := by ext; simp
          rw [hsucc] at hstep
          exact seventhH_congr_subspace hstep (lam.rowLen i.val)
        simp_rw [hline]
        have : Finite V := Module.finite_of_finite F
        have : Finite {L : Submodule F V // Module.finrank F L = 1} :=
          Finite.of_injective (fun L ↦ (L.1 : Set V))
            fun _ _ h ↦ Subtype.ext (SetLike.coe_injective h)
        exact finsum_fiberwise_of_finite penultimateLine term
      · -- Case 2: `1 ≤ lam.rowLen m`, peel the first column via `peelColumn`.
        let _ : Fintype F := Fintype.ofFinite F
        let _ : Fintype (Module.CompleteFlag F (m + 1) V) := Fintype.ofFinite _
        have hm_pos : 0 < m + 1 := Nat.succ_pos m
        have hpeel_col : (peelColumn lam).colLen 0 ≤ m + 1 :=
          (colLen_zero_peelColumn_le lam).trans hlam
        have hpeel_card : (peelColumn lam).card + (m + 1) = lam.card :=
          card_peelColumn_add_of_rowLen_pred hm_pos hlam hrow_pos
        rw [seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_frobenius hm_pos V hV hlam hrow_pos,
          ih ((peelColumn lam).card + (m + 1)) (by omega) V hV hpeel_col rfl,
          finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Fl _ ↦ ?_
        have hsign : (-1 : A) ^ (m + 1) = ∏ _i : Fin (m + 1), (-1 : A) := by
          rw [Finset.prod_const, Finset.card_fin]
        rw [map_prod, hsign, nonzeroProd_eq_prod_completeFlag V Fl,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        set Qi := internalQuotient F
          (completeFlagStep V Fl i.castSucc) (completeFlagStep V Fl i.succ)
        have hQi : Module.finrank F Qi = 1 := finrank_internalQuotient_completeFlagStep V Fl i
        have hri : 0 < lam.rowLen i :=
          lt_of_lt_of_le hrow_pos (lam.rowLen_anti i.val m (Nat.le_of_lt_succ i.isLt))
        rw [rowLen_peelColumn, mul_assoc, nonzeroProd_mul_frobenius_seventhH_pred Qi hQi hri]
        ring

/-- Unparameterized corollary of `seventhSchur_eq_finsum_completeFlag` stated directly at
`n = Module.finrank F V`. -/
theorem seventhSchur_eq_finsum_completeFlag_finrank {F A : Type*} [Field F] [Finite F]
    [CommRing A] [IsDomain A] [Algebra F A] (V : Submodule F A) [Module.Finite F V]
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ Module.finrank F V) :
    seventhSchur F V lam =
      ∑ᶠ Fl : Module.CompleteFlag F (Module.finrank F V) V,
        ∏ i : Fin (Module.finrank F V),
          seventhH F
            (internalQuotient F
              (completeFlagStep V Fl i.castSucc)
              (completeFlagStep V Fl i.succ))
            (lam.rowLen i) :=
  seventhSchur_eq_finsum_completeFlag V rfl hlam

/-- Finite-sum (`Finset.univ`) formulation of `seventhSchur_eq_finsum_completeFlag` whenever a
`Fintype` instance on `Module.CompleteFlag F n V` is in scope. -/
theorem seventhSchur_eq_sum_completeFlag {F A : Type*} [Field F] [Finite F]
    [CommRing A] [IsDomain A] [Algebra F A] {n : ℕ} (V : Submodule F A)
    [Module.Finite F V] [Fintype (Module.CompleteFlag F n V)]
    (hV : Module.finrank F V = n) {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n) :
    seventhSchur F V lam =
      ∑ Fl : Module.CompleteFlag F n V,
        ∏ i : Fin n,
          seventhH F
            (internalQuotient F
              (completeFlagStep V Fl i.castSucc)
              (completeFlagStep V Fl i.succ))
            (lam.rowLen i) := by
  rw [seventhSchur_eq_finsum_completeFlag V hV hlam, finsum_eq_sum_of_fintype]

end SumOverCompleteFlags

/-! ### 3. Strictly Descending Ambient Chain Formulation -/

section DescendingChains

/-- Every subspace `W.1 k` in a strictly descending ambient chain
`V = W_0 > W_1 > ... > W_n = ⊥` starting at a finite-dimensional subspace `V ≤ A` is itself
finite-dimensional over `F`. -/
scoped instance instModuleFiniteDescendingChainStep {F A : Type*} [Field F]
    [CommRing A] [Algebra F A] {n : ℕ} {V : Submodule F A} [Module.Finite F V]
    (W : {W : Fin (n + 1) → Submodule F A // W 0 = V ∧ W (Fin.last n) = ⊥ ∧ StrictAnti W})
    (k : Fin (n + 1)) :
    Module.Finite F (W.1 k) := by
  have hle : W.1 k ≤ V := (W.2.2.2.antitone (Fin.zero_le k)).trans_eq W.2.1
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Over a finite field `F`, the type of strictly descending ambient subspace chains
`V = W_0 > W_1 > ... > W_n = ⊥` in `A` starting at a finite-dimensional `F`-subspace `V` is
finite. -/
theorem finite_descendingChain {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] (n : ℕ) (V : Submodule F A) [Module.Finite F V] :
    Finite {W : Fin (n + 1) → Submodule F A //
      W 0 = V ∧ W (Fin.last n) = ⊥ ∧ StrictAnti W} := by
  have : Finite V := Module.finite_of_finite F
  have : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  refine Finite.of_injective
    (fun W : {W : Fin (n + 1) → Submodule F A //
        W 0 = V ∧ W (Fin.last n) = ⊥ ∧ StrictAnti W} ↦
      fun k : Fin (n + 1) ↦ (W.1 k).comap V.subtype)
    fun W₁ W₂ h ↦ Subtype.ext <| funext fun k ↦ ?_
  have hle₁ : W₁.1 k ≤ V := (W₁.2.2.2.antitone (Fin.zero_le k)).trans_eq W₁.2.1
  have hle₂ : W₂.1 k ≤ V := (W₂.2.2.2.antitone (Fin.zero_le k)).trans_eq W₂.2.1
  have hmap₁ : ((W₁.1 k).comap V.subtype).map V.subtype = W₁.1 k :=
    Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hle₁)
  have hmap₂ : ((W₂.1 k).comap V.subtype).map V.subtype = W₂.1 k :=
    Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hle₂)
  have hk : (W₁.1 k).comap V.subtype = (W₂.1 k).comap V.subtype := congrFun h k
  rw [← hmap₁, ← hmap₂, hk]

/-- **Macdonald's sum-over-flags formula (strictly descending ambient chain formulation).** Over
any integral domain `A` over a finite field `F`, for every `n`-dimensional `F`-subspace `V ≤ A`
and every Young diagram `lam` of length at most `n`, `S_lam(V)` equals the sum over all strictly
descending chains `V = W_0 > W_1 > ... > W_n = ⊥` in `A` of
`∏_{i=0}^{n-1} H_{lam_i}(W_i // W_{i+1})`. -/
theorem seventhSchur_eq_finsum_descendingChain {F A : Type*} [Field F] [Finite F]
    [CommRing A] [IsDomain A] [Algebra F A] {n : ℕ} (V : Submodule F A)
    [Module.Finite F V] (hV : Module.finrank F V = n) {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) :
    seventhSchur F V lam =
      ∑ᶠ W : {W : Fin (n + 1) → Submodule F A //
          W 0 = V ∧ W (Fin.last n) = ⊥ ∧ StrictAnti W},
        ∏ i : Fin n,
          seventhH F (internalQuotient F (W.1 i.castSucc) (W.1 i.succ)) (lam.rowLen i) := by
  rw [seventhSchur_eq_finsum_completeFlag V hV hlam,
    ← finsum_comp_equiv (completeFlagEquivDescendingChain hV).symm]
  refine finsum_congr fun W ↦ Finset.prod_congr rfl fun i _ ↦ seventhH_congr_subspace ?_ _
  exact internalQuotient_congr_steps
    (completeFlagStep_completeFlagEquivDescendingChain_symm hV W i.castSucc)
    (completeFlagStep_completeFlagEquivDescendingChain_symm hV W i.succ)

end DescendingChains

/-! ### 4. Intended-Domain Non-Vacuity and Boundary Sharpness Witnesses -/

section Witnesses

private lemma seventhSchur_congr_subspace_local {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {U₁ U₂ : Submodule F A}
    [Module.Finite F U₁] [Module.Finite F U₂] (hU : U₁ = U₂) (lam : YoungDiagram) :
    seventhSchur F U₁ lam = seventhSchur F U₂ lam := by
  subst hU; congr

/-- **Intended-domain non-vacuity witness for Macdonald's sum-over-flags formula.** Over `ZMod 2`
in the polynomial integral domain `MvPolynomial (Fin 2) (ZMod 2)` (whose Frobenius endomorphism is
not surjective), on the `2`-dimensional subspace `V = span_{ZMod 2} {X 0, X 1}` at the staircase
partition `lam = YoungDiagram.ofRowLens [2, 1] (by decide)` (`rowLen 0 = 2`, `rowLen 1 = 1`,
`colLen 0 = 2`), there are `3` complete flags of length `2`, `S_{(2,1)}(V) ≠ 0`, and `S_{(2,1)}(V)`
equals the sum over those `3` complete flags of `∏_{i < 2} H_{lam_i}(V_i // V_{i+1})`. -/
theorem seventhSchur_sumOverFlags_mvPolynomial_zmodTwo_witness :
    let V : Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
      Submodule.span (ZMod 2) {MvPolynomial.X 0, MvPolynomial.X 1}
    let lam : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
    have : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite (ZMod 2) (by simp)
    ¬ Function.Surjective
        (FiniteField.frobeniusAlgHom (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2))) ∧
      Module.finrank (ZMod 2) V = 2 ∧
      lam.rowLen 0 = 2 ∧
      lam.rowLen 1 = 1 ∧
      lam.colLen 0 = 2 ∧
      Nat.card (Module.CompleteFlag (ZMod 2) 2 V) = 3 ∧
      seventhSchur (ZMod 2) V lam ≠ 0 ∧
      seventhSchur (ZMod 2) V lam =
        ∑ᶠ Fl : Module.CompleteFlag (ZMod 2) 2 V,
          ∏ i : Fin 2,
            seventhH (ZMod 2)
              (internalQuotient (ZMod 2)
                (completeFlagStep V Fl i.castSucc)
                (completeFlagStep V Fl i.succ))
              (lam.rowLen i) := by
  intro V lam hfinV
  have hrec := seventhSchur_mvPolynomial_zmodTwo_witness
  let V' : Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
    Submodule.span (ZMod 2) (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)))
  have : Module.Finite (ZMod 2) V' := Module.Finite.span_of_finite (ZMod 2) (Set.finite_range _)
  have hV_eq : V = V' := by
    dsimp [V, V']; congr 1; ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    exact ⟨by rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl],
      by rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
  have hdim : Module.finrank (ZMod 2) V = 2 :=
    hV_eq ▸ finrank_span_mvPolynomial_X (ZMod 2) 2
  have hrow0 : lam.rowLen 0 = 2 :=
    YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨0, by decide⟩
  have hrow1 : lam.rowLen 1 = 1 :=
    YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨1, by decide⟩
  have hcol : lam.colLen 0 = 2 :=
    YoungDiagram.length_rowLens.symm.trans
      (YoungDiagram.rowLens_length_ofRowLens (w := [2, 1]) (hw := by decide) (by decide))
  have hcard : Nat.card (Module.CompleteFlag (ZMod 2) 2 V) = 3 := by
    rw [Nat.card_congr (Module.completeFlagTwoEquivProjectivization hdim),
      Projectivization.card_of_finrank_two (ZMod 2) V hdim, Nat.card_zmod]
  have hpeel : peelColumn lam = YoungDiagram.rectangle 1 1 :=
    YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_peelColumn, YoungDiagram.rowLen_rectangle]
    rcases i with _ | _ | i
    · rw [hrow0]; rfl
    · rw [hrow1]; rfl
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]; rfl
  have hS_ne : seventhSchur (ZMod 2) V lam ≠ 0 := by
    rw [seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_pow
      (by decide : 0 < 2) V hdim hcol.le hrow1.symm.le, hpeel]
    have hS11_ne : seventhSchur (ZMod 2) V (YoungDiagram.rectangle 1 1) ≠ 0 := by
      rw [seventhSchur_congr_subspace_local hV_eq (YoungDiagram.rectangle 1 1)]
      exact hrec.2.2.2.1
    exact mul_ne_zero (mul_ne_zero (by simp) (nonzeroProd_ne_zero V)) (pow_ne_zero _ hS11_ne)
  exact ⟨hrec.1, hdim, hrow0, hrow1, hcol, hcard, hS_ne,
    seventhSchur_eq_finsum_completeFlag V hdim (by omega)⟩

/-- **Sharpness of the length bound `lam.colLen 0 ≤ n` in Macdonald's sum-over-flags formula.**
Over `ZMod 2` in `MvPolynomial (Fin 1) (ZMod 2)` on the `1`-dimensional line
`V = span_{ZMod 2} {X 0}` at `lam = YoungDiagram.rectangle 2 1` (`colLen 0 = 2 > 1`),
`S_{(1,1)}(V) = 0`, whereas the `Module.CompleteFlag (ZMod 2) 1 V` sum evaluates to
`MvPolynomial.X 0 ≠ 0`. -/
theorem seventhSchur_sumOverFlags_sharpness_witness :
    let V : Submodule (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2)) :=
      Submodule.span (ZMod 2) {MvPolynomial.X 0}
    let lam : YoungDiagram := YoungDiagram.rectangle 2 1
    have : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite (ZMod 2) (by simp)
    Module.finrank (ZMod 2) V = 1 ∧
      Module.finrank (ZMod 2) V < lam.colLen 0 ∧
      seventhSchur (ZMod 2) V lam = 0 ∧
      (∑ᶠ Fl : Module.CompleteFlag (ZMod 2) 1 V,
        ∏ i : Fin 1,
          seventhH (ZMod 2)
            (internalQuotient (ZMod 2)
              (completeFlagStep V Fl i.castSucc)
              (completeFlagStep V Fl i.succ))
            (lam.rowLen i)) = MvPolynomial.X 0 ∧
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ≠ 0 := by
  intro V lam hfinV
  let xV : Fin 1 → V := fun _ ↦ ⟨MvPolynomial.X 0, Submodule.subset_span (Set.mem_singleton _)⟩
  have hli : LinearIndependent (ZMod 2) xV := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    fin_cases j
    have hval : MvPolynomial.C (c 0) * MvPolynomial.X (0 : Fin 1) = 0 := by
      simpa [xV, MvPolynomial.smul_eq_C_mul] using congrArg Subtype.val hc
    simpa [coeff_C_mul, coeff_X] using
      congrArg (fun p : MvPolynomial (Fin 1) (ZMod 2) ↦ p.coeff (Finsupp.single 0 1)) hval
  have hsp : ⊤ ≤ Submodule.span (ZMod 2) (Set.range xV) := by
    rintro ⟨p, hp⟩ _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
    rw [show (⟨c • MvPolynomial.X 0, hp⟩ : V) = c • xV 0 by ext; simp [xV]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0))
  let b : Module.Basis (Fin 1) (ZMod 2) V := Module.Basis.mk hli hsp
  have hdim : Module.finrank (ZMod 2) V = 1 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 1)
  have hcol : lam.colLen 0 = 2 := by
    dsimp [lam]; rw [YoungDiagram.colLen_rectangle_eq_ite]; decide
  have hlt : Module.finrank (ZMod 2) V < lam.colLen 0 := by omega
  let Fl₀ : Module.CompleteFlag (ZMod 2) 1 V := Module.CompleteFlag.ofBasis b
  have huniq : ∀ Fl : Module.CompleteFlag (ZMod 2) 1 V, Fl = Fl₀ := fun Fl ↦ by
    ext i x; fin_cases i
    · simp [Fl.subspace_zero, Fl₀.subspace_zero]
    · exact Iff.of_eq (congrArg (x ∈ ·) (Fl.subspace_last.trans Fl₀.subspace_last.symm))
  have hsum : (∑ᶠ Fl : Module.CompleteFlag (ZMod 2) 1 V, ∏ i : Fin 1,
      seventhH (ZMod 2) (internalQuotient (ZMod 2)
        (completeFlagStep V Fl i.castSucc) (completeFlagStep V Fl i.succ))
        (lam.rowLen i)) = MvPolynomial.X 0 := by
    rw [finsum_eq_single _ Fl₀ fun Fl hne ↦ absurd (huniq Fl) hne, Fin.prod_univ_one]
    have hquot : internalQuotient (ZMod 2)
        (completeFlagStep V Fl₀ (0 : Fin 1).castSucc)
        (completeFlagStep V Fl₀ (0 : Fin 1).succ) = V :=
      (internalQuotient_congr_steps (completeFlagStep_zero V Fl₀)
        (completeFlagStep_last V Fl₀)).trans (internalQuotient_bot (ZMod 2) V)
    have hrow : lam.rowLen (0 : Fin 1) = 1 := by
      dsimp [lam]; rw [YoungDiagram.rowLen_rectangle]; decide
    rw [seventhH_congr_subspace hquot _, hrow, Nat.cast_one, seventhH_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : ℤ) ≤ 1) h,
      show (1 : ℤ).toNat = 1 from rfl, seventhSchur_eq_aeval_basis (ZMod 2) b,
      mvSeventhSchur_one_rectangle, Nat.card_zmod]
    simp [b, xV]
  exact ⟨hdim, hlt, seventhSchur_eq_zero_of_finrank_lt (ZMod 2) V hlt, hsum,
    MvPolynomial.X_ne_zero 0⟩

end Witnesses

end Papers.arxiv_2605_26775
