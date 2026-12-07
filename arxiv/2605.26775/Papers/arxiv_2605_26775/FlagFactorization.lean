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

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import PaperLib.Combinatorics.SymmetricFunction.SeventhVariation.InternalQuotient

import TauCeti.Combinatorics.Young.Diagram
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Flag Product Factorizations, Column Peeling, and Internal-Quotient Flag Bijections

This module formalizes Section 3.2 ("Lemmas") and the complete-flag lattice bijection of
Section 3.3 in Darij Grinberg, *"The $V/L$ recursion for Macdonald's 7th Variation Schur
polynomials"*, `arXiv:2605.26775v2` (June 1, 2026; dedicated under CC0 1.0), proved under
standard Lean axioms.

Over a finite field `F` of cardinality `q = Nat.card F` and a commutative `F`-algebra `A`, it
develops:
1. **Descending ambient flag steps** (`completeFlagStep`, `completeFlagEquivDescendingChain`):
   maps ascending `Module.CompleteFlag F n V` chains to strictly descending ambient subspace chains
   `V = V_0 > ... > V_n = ⊥` in `A` via `Fin.rev`, proving `dim_F(V_i // V_{i+1}) = 1` over an
   integral domain and an equivalence with strictly decreasing ambient chains.
2. **Flag factorization of `π(V)`**: `π(V) = ∏_i π(V_i // V_{i+1})` over an
   integral domain `A`.
3. **One-dimensional Frobenius recurrence**:
   `π(U) * φ(H_{r-1}(U)) = -H_r(U)` for `dim_F U = 1` and `r > 0` over any commutative `F`-algebra.
4. **Column peeling `λ ⊖ 1` and full-column Schur factorization**:
   defines `peelColumn` and proves `S_λ(V) = (-1)^n * π(V) * (S_{λ ⊖ 1}(V))^q` when
   `dim_F V = n > 0`, `ℓ(λ) ≤ n`, and `λ_{n-1} ≥ 1` over any commutative `F`-algebra.
5. **Complete-flag bijection through `V // L`**: over an integral domain `A`, identifies complete
   flags `V = V_0 > ... > V_m = L > 0` in `V` with complete flags in `V // L` via `V_j ↦ V_j // L`
   and preserves consecutive internal quotients `(V_i // L) // (V_{i+1} // L) = V_i // V_{i+1}`.
6. **Concrete witness**: verifies `peelColumn` and `S_{(2,2)}(V) ≠ 0` over `ZMod 2`.

## Main declarations

* `Papers.arxiv_2605_26775.completeFlagStep`,
  `Papers.arxiv_2605_26775.completeFlagEquivDescendingChain`,
  `Papers.arxiv_2605_26775.finrank_internalQuotient_completeFlagStep`
* `Papers.arxiv_2605_26775.nonzeroProd_eq_prod_completeFlag`,
  `Papers.arxiv_2605_26775.nonzeroProd_eq_prod_descendingChain`
* `Papers.arxiv_2605_26775.nonzeroProd_mul_frobenius_seventhH_sub_one`,
  `Papers.arxiv_2605_26775.nonzeroProd_mul_frobenius_seventhH_pred`
* `Papers.arxiv_2605_26775.peelColumn`,
  `Papers.arxiv_2605_26775.seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_pow`,
  `Papers.arxiv_2605_26775.seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_frobenius`
* `Papers.arxiv_2605_26775.completeFlagAboveLineEquiv`,
  `Papers.arxiv_2605_26775.completeFlagStep_completeFlagAboveLineEquiv`,
  `Papers.arxiv_2605_26775.internalQuotient_completeFlagAboveLineEquiv_step`
* `Papers.arxiv_2605_26775.peelColumn_and_flag_mvPolynomial_zmod_two_witness`

## Source correspondence

* `mcd7frec.tex` (`arXiv:2605.26775v2`), Section 3.2–3.3:
  - `\label{lem.pi1}` -> `Papers.arxiv_2605_26775.nonzeroProd_eq_prod_completeFlag`,
    `Papers.arxiv_2605_26775.nonzeroProd_eq_prod_descendingChain`
  - `\label{lem.Hri1}` -> `Papers.arxiv_2605_26775.nonzeroProd_mul_frobenius_seventhH_sub_one`
  - `\label{lem.fullhouse-1}` -> `Papers.arxiv_2605_26775.peelColumn`,
    `Papers.arxiv_2605_26775.seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_pow`
  - Proof of `\label{thm.7.24}`, Case 1 flag bijection ->
    `Papers.arxiv_2605_26775.completeFlagAboveLineEquiv`,
    `Papers.arxiv_2605_26775.internalQuotient_completeFlagAboveLineEquiv_step`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26775

open SeventhVariation Finset MvPolynomial

/-! ### 1. Descending Ambient Flag Steps from `Module.CompleteFlag` -/

section DescendingFlags

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] {n : ℕ}

/-- The `k`-th descending ambient subspace `V_k ⊆ A` associated to an ascending complete flag
`Fl : Module.CompleteFlag F n V`, defined via `Fin.rev` so that `V_0 = V` and `V_n = ⊥`. -/
def completeFlagStep (V : Submodule F A) (Fl : Module.CompleteFlag F n V)
    (k : Fin (n + 1)) : Submodule F A :=
  (Fl.subspace k.rev).map V.subtype

/-- Definitional unfolding of `completeFlagStep` as `(Fl.subspace k.rev).map V.subtype`. -/
theorem completeFlagStep_def (V : Submodule F A) (Fl : Module.CompleteFlag F n V)
    (k : Fin (n + 1)) :
    completeFlagStep V Fl k = (Fl.subspace k.rev).map V.subtype := by rfl

/-- Every descending step `completeFlagStep V Fl k` of a complete flag is finite-dimensional. -/
instance instModuleFiniteCompleteFlagStep (V : Submodule F A)
    (Fl : Module.CompleteFlag F n V) (k : Fin (n + 1)) :
    Module.Finite F (completeFlagStep V Fl k) :=
  inferInstanceAs (Module.Finite F ((Fl.subspace k.rev).map V.subtype))

/-- At index `0`, `completeFlagStep V Fl 0` equals the ambient subspace `V`. -/
@[simp, grind =]
theorem completeFlagStep_zero (V : Submodule F A) (Fl : Module.CompleteFlag F n V) :
    completeFlagStep V Fl 0 = V := by
  rw [completeFlagStep_def, Fin.rev_zero, Fl.subspace_last, Submodule.map_top,
    Submodule.range_subtype]

/-- At `Fin.last n`, `completeFlagStep V Fl (Fin.last n)` equals `⊥`. -/
@[simp, grind =]
theorem completeFlagStep_last (V : Submodule F A) (Fl : Module.CompleteFlag F n V) :
    completeFlagStep V Fl (Fin.last n) = ⊥ := by
  rw [completeFlagStep_def, Fin.rev_last, Fl.subspace_zero, Submodule.map_bot]

/-- Every step `completeFlagStep V Fl k` is contained in `V`. -/
theorem completeFlagStep_le (V : Submodule F A) (Fl : Module.CompleteFlag F n V)
    (k : Fin (n + 1)) : completeFlagStep V Fl k ≤ V := by
  rw [completeFlagStep_def]; exact Submodule.map_subtype_le V (Fl.subspace k.rev)

/-- The descending flag steps `completeFlagStep V Fl` are strictly antitone. -/
theorem strictAnti_completeFlagStep (V : Submodule F A) (Fl : Module.CompleteFlag F n V) :
    StrictAnti (completeFlagStep V Fl) := fun _ _ hij ↦ by
  rw [completeFlagStep_def, completeFlagStep_def]
  exact Submodule.map_strictMono_of_injective V.injective_subtype
    (Fl.strictMono_subspace (Fin.rev_lt_rev.mpr hij))

/-- The descending flag steps `completeFlagStep V Fl` are antitone. -/
theorem antitone_completeFlagStep (V : Submodule F A) (Fl : Module.CompleteFlag F n V) :
    Antitone (completeFlagStep V Fl) :=
  (strictAnti_completeFlagStep V Fl).antitone

/-- The `k`-th step `completeFlagStep V Fl k` has `F`-dimension `n - k`. -/
@[simp]
theorem finrank_completeFlagStep (V : Submodule F A) (Fl : Module.CompleteFlag F n V)
    (k : Fin (n + 1)) : Module.finrank F (completeFlagStep V Fl k) = n - k.val := by
  rw [completeFlagStep_def,
    ← (Submodule.equivMapOfInjective V.subtype V.injective_subtype (Fl.subspace k.rev)).finrank_eq,
    Fl.finrank_subspace, Fin.val_rev]
  omega

/-- At index `Fin.castSucc (Fin.last m)`, the penultimate step of a complete flag of length `m + 1`
is a `1`-dimensional line in `V`. -/
theorem finrank_completeFlagStep_castSucc_last {m : ℕ} (V : Submodule F A)
    (Fl : Module.CompleteFlag F (m + 1) V) :
    Module.finrank F (completeFlagStep V Fl (Fin.castSucc (Fin.last m))) = 1 := by
  rw [finrank_completeFlagStep, Fin.val_castSucc, Fin.val_last]
  omega

private lemma eq_val_of_strictMono_fin {n : ℕ} {g : Fin (n + 1) → ℕ}
    (hlast : g (Fin.last n) = n) (hmono : StrictMono g) (i : Fin (n + 1)) : g i = i.val := by
  have hlow : ∀ k (hk : k < n + 1), k ≤ g ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
      have hlt : g ⟨k, hk'⟩ < g ⟨k + 1, hk⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have := ih hk'
      omega
  have hhigh : ∀ d (j : Fin (n + 1)), j.val + d = n → g j + d ≤ n := fun d ↦ by
    induction d with
    | zero =>
      intro j hj
      have hjl : j = Fin.last n := Fin.ext (by simp; omega)
      rw [hjl, hlast]; omega
    | succ d ih =>
      intro j hj
      let j' : Fin (n + 1) := ⟨j.val + 1, by omega⟩
      have hlt : g j < g j' := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
      have := ih j' (by dsimp [j']; omega)
      omega
  have h1 := hlow i.val i.isLt
  simp only [Fin.eta] at h1
  have h2 := hhigh (n - i.val) i (by omega)
  omega

/-- Explicit equivalence between ascending complete flags `Module.CompleteFlag F n V` on an
`n`-dimensional subspace `V ⊆ A` and strictly descending chains `V = W_0 > ... > W_n = ⊥` in `A`. -/
def completeFlagEquivDescendingChain {n : ℕ} {V : Submodule F A} [Module.Finite F V]
    (hV : Module.finrank F V = n) :
    Module.CompleteFlag F n V ≃
      {W : Fin (n + 1) → Submodule F A // W 0 = V ∧ W (Fin.last n) = ⊥ ∧ StrictAnti W} where
  toFun Fl :=
    ⟨completeFlagStep V Fl, completeFlagStep_zero V Fl, completeFlagStep_last V Fl,
      strictAnti_completeFlagStep V Fl⟩
  invFun W :=
    let E : Fin (n + 1) → Submodule F V := fun j ↦ (W.1 j.rev).comap V.subtype
    have hle : ∀ k : Fin (n + 1), W.1 k ≤ V := fun k ↦
      (W.2.2.2.antitone (Fin.zero_le k)).trans_eq W.2.1
    have hmap : ∀ j : Fin (n + 1), (E j).map V.subtype = W.1 j.rev := fun j ↦
      Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hle j.rev)
    have hElast : E (Fin.last n) = ⊤ := by
      dsimp [E]; rw [Fin.rev_last, W.2.1, Submodule.comap_subtype_self]
    have hEstrict : StrictMono E := fun i j hij ↦ by
      have hlt : W.1 i.rev < W.1 j.rev := W.2.2.2 (Fin.rev_lt_rev.mpr hij)
      refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) fun heq ↦ hlt.ne ?_
      rw [← hmap i, ← hmap j, heq]
    { subspace := E
      subspace_zero := by
        dsimp [E]
        rw [Fin.rev_zero, W.2.2.1, Submodule.comap_bot,
          LinearMap.ker_eq_bot.mpr V.injective_subtype]
      subspace_last := hElast
      mono := hEstrict.monotone
      finrank_subspace := fun i ↦
        eq_val_of_strictMono_fin (by rw [hElast, finrank_top, hV])
          (fun _ _ hab ↦ Submodule.finrank_lt_finrank_of_lt (hEstrict hab)) i }
  left_inv Fl := by
    ext j x
    simp [completeFlagStep_def, Submodule.comap_map_eq_of_injective V.injective_subtype]
  right_inv W := by
    ext k x
    have hle : W.1 k ≤ V := (W.2.2.2.antitone (Fin.zero_le k)).trans_eq W.2.1
    have hmc : ((W.1 k).comap V.subtype).map V.subtype = W.1 k :=
      Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hle)
    simpa [completeFlagStep_def] using SetLike.ext_iff.mp hmc x

/-- Applying `completeFlagEquivDescendingChain hV` evaluates at index `k` to
`completeFlagStep V Fl k`. -/
@[simp, grind =]
theorem completeFlagEquivDescendingChain_apply {n : ℕ} {V : Submodule F A} [Module.Finite F V]
    (hV : Module.finrank F V = n) (Fl : Module.CompleteFlag F n V) (k : Fin (n + 1)) :
    (completeFlagEquivDescendingChain hV Fl).1 k = completeFlagStep V Fl k := by rfl

/-- Applying `completeFlagStep` to `(completeFlagEquivDescendingChain hV).symm W` recovers
`W.1 k`. -/
@[simp, grind =]
theorem completeFlagStep_completeFlagEquivDescendingChain_symm {n : ℕ} {V : Submodule F A}
    [Module.Finite F V] (hV : Module.finrank F V = n)
    (W : {W : Fin (n + 1) → Submodule F A // W 0 = V ∧ W (Fin.last n) = ⊥ ∧ StrictAnti W})
    (k : Fin (n + 1)) :
    completeFlagStep V ((completeFlagEquivDescendingChain hV).symm W) k = W.1 k :=
  congrFun (congrArg Subtype.val ((completeFlagEquivDescendingChain hV).apply_symm_apply W)) k

/-- Over an integral domain `A`, each consecutive internal quotient `V_i // V_{i+1}` of a complete
flag has `F`-dimension `1`. -/
@[simp]
theorem finrank_internalQuotient_completeFlagStep [Finite F] [IsDomain A] {n : ℕ}
    (V : Submodule F A) (Fl : Module.CompleteFlag F n V) (i : Fin n) :
    Module.finrank F
      (internalQuotient F (completeFlagStep V Fl i.castSucc) (completeFlagStep V Fl i.succ)) =
      1 := by
  have hle : completeFlagStep V Fl i.succ ≤ completeFlagStep V Fl i.castSucc :=
    antitone_completeFlagStep V Fl (Fin.castSucc_le_succ i)
  rw [finrank_internalQuotient F hle, finrank_completeFlagStep, finrank_completeFlagStep,
    Fin.val_castSucc, Fin.val_succ]
  have := i.isLt
  omega

end DescendingFlags

/-! ### 2. Flag Factorization of the Nonzero Vector Product -/

section NonzeroProdFlag

variable {F A : Type*} [Field F] [Finite F] [CommRing A] [IsDomain A] [Algebra F A]

/-- Over an integral domain `A`, `nonzeroProd F U ≠ 0` for every finite-dimensional `U ⊆ A`. -/
theorem nonzeroProd_ne_zero (U : Submodule F A) [Module.Finite F U] :
    nonzeroProd F U ≠ 0 := by
  classical
  have hfin : Finite U := Module.finite_of_finite F
  let _ := Fintype.ofFinite U
  rw [nonzeroProd_eq_prod_erase, Finset.prod_ne_zero_iff]
  exact fun u hu h0 ↦ Finset.ne_of_mem_erase hu (Subtype.ext h0)

/-- Factorization of the nonzero vector product along a complete flag `Fl`: over an integral domain
`A`, `π(V) = ∏_{i=0}^{n-1} π(V_i // V_{i+1})`. -/
theorem nonzeroProd_eq_prod_completeFlag {n : ℕ} (V : Submodule F A)
    (Fl : Module.CompleteFlag F n V) :
    nonzeroProd F V =
      ∏ i : Fin n,
        nonzeroProd F (internalQuotient F
          (completeFlagStep V Fl i.castSucc) (completeFlagStep V Fl i.succ)) := by
  have : Module.Finite F V := Fl.finiteDimensional_ambient
  exact nonzeroProd_of_antitone_chain F (completeFlagStep V Fl)
    (completeFlagStep_zero V Fl) (completeFlagStep_last V Fl) (antitone_completeFlagStep V Fl)

omit [IsDomain A] in
private lemma internalQuotient_congr_both {V₁ V₂ U₁ U₂ : Submodule F A}
    [Module.Finite F U₁] [Module.Finite F U₂] (hV : V₁ = V₂) (hU : U₁ = U₂) :
    internalQuotient F V₁ U₁ = internalQuotient F V₂ U₂ := by
  subst hV; subst hU; congr

/-- Descending-chain formulation of the complete-flag factorization of `nonzeroProd`, deduced via
`completeFlagEquivDescendingChain`. -/
theorem nonzeroProd_eq_prod_descendingChain {n : ℕ} (V : Submodule F A) [Module.Finite F V]
    (hV : Module.finrank F V = n)
    (W : {W : Fin (n + 1) → Submodule F A // W 0 = V ∧ W (Fin.last n) = ⊥ ∧ StrictAnti W})
    [∀ k, Module.Finite F (W.1 k)] :
    nonzeroProd F V =
      ∏ i : Fin n, nonzeroProd F (internalQuotient F (W.1 i.castSucc) (W.1 i.succ)) := by
  rw [nonzeroProd_eq_prod_completeFlag V ((completeFlagEquivDescendingChain hV).symm W)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [internalQuotient_congr_both
    (completeFlagStep_completeFlagEquivDescendingChain_symm hV W i.castSucc)
    (completeFlagStep_completeFlagEquivDescendingChain_symm hV W i.succ)]

end NonzeroProdFlag

/-! ### 3. Frobenius Recurrence on a One-Dimensional Subspace -/

section OneDimHomogeneous

private lemma sum_geom_sub_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    ∑ s ∈ Finset.range m, (q - 1) * q ^ s = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.sub_add_comm (Nat.one_le_pow m q hq)]
    have hmul : q ^ m + (q - 1) * q ^ m = q ^ (m + 1) := by
      calc
        q ^ m + (q - 1) * q ^ m = (1 + (q - 1)) * q ^ m := by rw [add_mul, one_mul]
        _ = q ^ (m + 1) := by rw [Nat.add_sub_of_le hq, pow_succ']
    rw [hmul]

private lemma seventhH_of_finrank_eq_one_local {F A : Type*} [Field F] [Fintype F]
    [CommRing A] [Algebra F A] (U : Submodule F A) [Module.Finite F U]
    (hU : Module.finrank F U = 1) (m : ℕ) :
    seventhH F U m =
      (-1 : A) ^ m *
        ∏ s ∈ Finset.range m, ((FiniteField.frobeniusAlgHom F A) ^ s) (nonzeroProd F U) := by
  let b : Module.Basis (Fin 1) F U := Module.finBasisOfFinrankEq F U hU
  let v : A := (b 0 : A)
  have hv : v ≠ 0 := fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  have hU_span : U = Submodule.span F {v} := by
    have hmap := congrArg (Submodule.map U.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top] at hmap
    have himg : U.subtype '' Set.range b = {v} := by
      ext x
      simp only [Set.mem_image, Set.mem_range, Fin.exists_fin_one,
        Submodule.coe_subtype, Set.mem_singleton_iff, v]
      exact ⟨by rintro ⟨_, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨b 0, rfl, rfl⟩⟩
    rwa [himg, eq_comm] at hmap
  have hpi : nonzeroProd F U = - v ^ (Nat.card F - 1) :=
    hU_span ▸ nonzeroProd_span_singleton F hv
  have hH : seventhH F U m = v ^ (Nat.card F ^ m - 1) := by
    rw [seventhH_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Int.natCast_nonneg m)),
      Int.toNat_natCast, seventhSchur_eq_aeval_basis F b, mvSeventhSchur_one_rectangle]
    simp [v]
  have hprod : ∏ s ∈ Finset.range m,
      ((FiniteField.frobeniusAlgHom F A) ^ s) (nonzeroProd F U) =
      (-1 : A) ^ m * v ^ (Nat.card F ^ m - 1) := by
    have hterm : ∀ s : ℕ,
        ((FiniteField.frobeniusAlgHom F A) ^ s) (nonzeroProd F U) =
          (-1 : A) * v ^ ((Nat.card F - 1) * Nat.card F ^ s) := fun s ↦ by
      rw [hpi, map_neg, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, ← pow_mul,
        neg_eq_neg_one_mul]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow_eq_pow_sum, sum_geom_sub_one (Nat.one_le_of_lt Finite.one_lt_card)]
  rw [hH, hprod, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Frobenius recurrence for the `7`th-variation complete homogeneous polynomials on a
`1`-dimensional subspace `U ⊆ A`: for every `r > 0`, `π(U) * φ(H_{r - 1}(U)) = -H_r(U)`. -/
theorem nonzeroProd_mul_frobenius_seventhH_sub_one {F A : Type*} [Field F] [Fintype F]
    [CommRing A] [Algebra F A] (U : Submodule F A) [Module.Finite F U]
    (hU : Module.finrank F U = 1) {r : ℕ} (hr : 0 < r) :
    nonzeroProd F U * FiniteField.frobeniusAlgHom F A (seventhH F U ((r : ℤ) - 1)) =
      - seventhH F U r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  rw [hm, seventhH_of_finrank_eq_one_local U hU m, seventhH_of_finrank_eq_one_local U hU (m + 1)]
  set φ := FiniteField.frobeniusAlgHom F A
  rw [map_mul, map_pow, map_neg, map_one, map_prod]
  have hshift : ∏ s ∈ Finset.range m, φ ((φ ^ s) (nonzeroProd F U)) =
      ∏ s ∈ Finset.range m, (φ ^ (s + 1)) (nonzeroProd F U) :=
    Finset.prod_congr rfl fun s _ ↦ by
      rw [AlgHom.coe_pow, AlgHom.coe_pow, Function.iterate_succ_apply']
  rw [hshift, Finset.prod_range_succ']
  have h0 : (φ ^ 0) (nonzeroProd F U) = nonzeroProd F U := by simp
  rw [h0, pow_succ]
  ring

/-- Natural-subtraction variant of `nonzeroProd_mul_frobenius_seventhH_sub_one`. -/
theorem nonzeroProd_mul_frobenius_seventhH_pred {F A : Type*} [Field F] [Fintype F]
    [CommRing A] [Algebra F A] (U : Submodule F A) [Module.Finite F U]
    (hU : Module.finrank F U = 1) {r : ℕ} (hr : 0 < r) :
    nonzeroProd F U * FiniteField.frobeniusAlgHom F A (seventhH F U ((r - 1 : ℕ) : ℤ)) =
      - seventhH F U r := by
  have heq : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  rw [heq]
  exact nonzeroProd_mul_frobenius_seventhH_sub_one U hU hr

end OneDimHomogeneous

/-! ### 4. Column Peeling `λ ⊖ 1` and Full-Column Schur Factorization -/

section ColumnPeeling

/-- Column-peeled Young diagram `λ ⊖ 1`, obtained by removing the first column of `λ` and shifting
remaining columns left by `1`, so that `(i, j) ∈ peelColumn λ ↔ (i, j + 1) ∈ λ`. -/
def peelColumn (lam : YoungDiagram) : YoungDiagram where
  cells := (lam.cells.filter fun c : ℕ × ℕ ↦ 1 ≤ c.2).image fun c ↦ (c.1, c.2 - 1)
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ hc
    simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq,
      YoungDiagram.mem_cells, Prod.exists, Prod.mk.injEq] at hc ⊢
    obtain ⟨a, b, ⟨hab, hb⟩, rfl, rfl⟩ := hc
    exact ⟨i₂, j₂ + 1, ⟨lam.up_left_mem hi (by omega) hab, Nat.le_add_left 1 j₂⟩, rfl,
      Nat.add_sub_cancel j₂ 1⟩

/-- Definitional characterization of the cell set of `peelColumn lam`. -/
theorem peelColumn_def (lam : YoungDiagram) :
    (peelColumn lam).cells =
      (lam.cells.filter fun c : ℕ × ℕ ↦ 1 ≤ c.2).image fun c ↦ (c.1, c.2 - 1) := by rfl

/-- Membership in `peelColumn lam` shifts the column index by `1`. -/
@[simp, grind =]
theorem mem_peelColumn_iff {lam : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ peelColumn lam ↔ (i, j + 1) ∈ lam := by
  rw [← YoungDiagram.mem_cells, peelColumn_def]
  simp only [Finset.mem_image, Finset.mem_filter, YoungDiagram.mem_cells, Prod.exists,
    Prod.mk.injEq]
  refine ⟨?_, fun h ↦ ⟨i, j + 1, ⟨h, Nat.le_add_left 1 j⟩, rfl, Nat.add_sub_cancel j 1⟩⟩
  rintro ⟨a, b, ⟨hab, hb⟩, rfl, rfl⟩
  rwa [Nat.sub_add_cancel hb]

/-- Every row length of `peelColumn lam` equals `lam.rowLen i - 1`. -/
@[simp, grind =]
theorem rowLen_peelColumn (lam : YoungDiagram) (i : ℕ) :
    (peelColumn lam).rowLen i = lam.rowLen i - 1 := by
  have hiff : ∀ j : ℕ, j < (peelColumn lam).rowLen i ↔ j < lam.rowLen i - 1 := fun j ↦ by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_peelColumn_iff, YoungDiagram.mem_iff_lt_rowLen]
    omega
  have := hiff ((peelColumn lam).rowLen i)
  have := hiff (lam.rowLen i - 1)
  omega

/-- The `j`-th column length of `peelColumn lam` equals `lam.colLen (j + 1)`. -/
@[simp, grind =]
theorem colLen_peelColumn (lam : YoungDiagram) (j : ℕ) :
    (peelColumn lam).colLen j = lam.colLen (j + 1) := by
  have hiff : ∀ i : ℕ, i < (peelColumn lam).colLen j ↔ i < lam.colLen (j + 1) := fun i ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_peelColumn_iff, YoungDiagram.mem_iff_lt_colLen]
  have := hiff ((peelColumn lam).colLen j)
  have := hiff (lam.colLen (j + 1))
  omega

/-- Peeling a column does not increase partition length `colLen 0`. -/
theorem colLen_zero_peelColumn_le (lam : YoungDiagram) :
    (peelColumn lam).colLen 0 ≤ lam.colLen 0 := by
  rw [colLen_peelColumn]
  exact lam.colLen_anti 0 1 (Nat.zero_le 1)

/-- Peeling a column from an `r × d` rectangle yields the `r × (d - 1)` rectangle. -/
@[simp, grind =]
theorem peelColumn_rectangle (r d : ℕ) :
    peelColumn (YoungDiagram.rectangle r d) = YoungDiagram.rectangle r (d - 1) := by
  apply YoungDiagram.rowLen_injective
  ext i
  rw [rowLen_peelColumn, YoungDiagram.rowLen_rectangle, YoungDiagram.rowLen_rectangle]
  split_ifs <;> rfl

/-- When `lam` has length at most `n` and its first `n` rows are all nonempty, peeling the first
column removes exactly `n` cells: `(peelColumn lam).card + n = lam.card`. -/
theorem card_peelColumn_add {lam : YoungDiagram} {n : ℕ} (hlam : lam.colLen 0 ≤ n)
    (hlast : ∀ i < n, 1 ≤ lam.rowLen i) :
    (peelColumn lam).card + n = lam.card := by
  have hpeel : (peelColumn lam).colLen 0 ≤ n := (colLen_zero_peelColumn_le lam).trans hlam
  calc
    (peelColumn lam).card + n
        = ∑ i ∈ Finset.range n, (peelColumn lam).rowLen i + ∑ _i ∈ Finset.range n, 1 := by
          rw [YoungDiagram.card_eq_sum_range_rowLen (peelColumn lam) hpeel]; simp
    _ = ∑ i ∈ Finset.range n, ((peelColumn lam).rowLen i + 1) := Finset.sum_add_distrib.symm
    _ = ∑ i ∈ Finset.range n, lam.rowLen i := Finset.sum_congr rfl fun i hi ↦ by
          rw [rowLen_peelColumn]; exact Nat.sub_add_cancel (hlast i (Finset.mem_range.mp hi))
    _ = lam.card := (YoungDiagram.card_eq_sum_range_rowLen lam hlam).symm

/-- Specialization of `card_peelColumn_add` from `1 ≤ lam.rowLen (n - 1)` when `0 < n`. -/
theorem card_peelColumn_add_of_rowLen_pred {lam : YoungDiagram} {n : ℕ} (hn : 0 < n)
    (hlam : lam.colLen 0 ≤ n) (hlast : 1 ≤ lam.rowLen (n - 1)) :
    (peelColumn lam).card + n = lam.card :=
  card_peelColumn_add hlam fun i hi ↦ le_trans hlast (lam.rowLen_anti i (n - 1) (by omega))

private lemma mvQAlternant_eq_pow_pred {F : Type*} [Field F] [Finite F] {n : ℕ}
    {β : Fin n → ℕ} (hβ : ∀ j, 1 ≤ β j) :
    mvQAlternant F n β = (mvQAlternant F n (fun j ↦ β j - 1)) ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  let φ := FiniteField.frobeniusAlgHom F (MvPolynomial (Fin n) F)
  have hφ : ∀ p : MvPolynomial (Fin n) F, φ p = p ^ Nat.card F := fun p ↦ by
    rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]
  rw [mvQAlternant_def, qAlternant_def, mvQAlternant_def, qAlternant_def, ← hφ]
  have hmat : (Matrix.of fun i j : Fin n ↦
      (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (Nat.card F ^ β j)) =
      φ.toRingHom.mapMatrix (Matrix.of fun i j : Fin n ↦
        (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (Nat.card F ^ (β j - 1))) := by
    ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ, ← pow_mul, ← pow_succ,
      Nat.sub_add_cancel (hβ j)]
  rw [hmat, ← RingHom.map_det, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

private noncomputable def stdVarSubspace (F : Type*) [Field F] (n : ℕ) :
    Submodule F (MvPolynomial (Fin n) F) :=
  Submodule.span F (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F))

private noncomputable def stdVarBasis (F : Type*) [Field F] (n : ℕ) :
    Module.Basis (Fin n) F (stdVarSubspace F n) :=
  let xW : Fin n → stdVarSubspace F n :=
    fun j ↦ ⟨MvPolynomial.X j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hli : LinearIndependent F xW := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval : ∑ k : Fin n, MvPolynomial.C (c k) * MvPolynomial.X k = 0 := by
      simpa [xW, MvPolynomial.smul_eq_C_mul] using congrArg Subtype.val hc
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) F ↦ p.coeff (Finsupp.single j 1)) hval
    simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero] using hcoeff
  have hsp : ⊤ ≤ Submodule.span F (Set.range xW) := by
    rintro ⟨p, hp⟩ _
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hp
    have heq : (⟨∑ j : Fin n, c j • MvPolynomial.X j, hp⟩ : stdVarSubspace F n) =
        ∑ j : Fin n, c j • xW j := by ext; simp [xW]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  Module.Basis.mk hli hsp

@[simp]
private lemma stdVarBasis_coe (F : Type*) [Field F] (n : ℕ) (j : Fin n) :
    (stdVarBasis F n j : MvPolynomial (Fin n) F) = MvPolynomial.X j := by simp [stdVarBasis]

/-- Full-column factorization for `7`th-variation Schur polynomials over any commutative
`F`-algebra `A`: if `dim_F V = n > 0`, `lam` has length at most `n`, and `1 ≤ lam.rowLen (n - 1)`,
then `S_lam(V) = (-1)^n * π(V) * (S_{peelColumn lam}(V))^{|F|}`. -/
theorem seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_pow {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {n : ℕ} (hn : 0 < n) (V : Submodule F A) [Module.Finite F V]
    (hV : Module.finrank F V = n) {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    (hlast : 1 ≤ lam.rowLen (n - 1)) :
    seventhSchur F V lam =
      (-1 : A) ^ n * nonzeroProd F V * (seventhSchur F V (peelColumn lam)) ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  set q := Nat.card F
  have hq : 1 ≤ q := Nat.one_le_of_lt Finite.one_lt_card
  let B := MvPolynomial (Fin n) F
  let W := stdVarSubspace F n
  let bW := stdVarBasis F n
  have hfinW : Module.Finite F W := Module.Finite.of_basis bW
  have hdimW : Module.finrank F W = n :=
    (Module.finrank_eq_card_basis bW).trans (Fintype.card_fin n)
  have hrow_pos : ∀ j : Fin n, 1 ≤ lam.rowLen j.val := fun j ↦
    le_trans hlast (lam.rowLen_anti j.val (n - 1) (by omega))
  have hpred : (fun j : Fin n ↦ (lam.rowLen j.val + staircase n j) - 1) =
      fun j : Fin n ↦ (peelColumn lam).rowLen j.val + staircase n j := by
    ext j; rw [rowLen_peelColumn]; have := hrow_pos j; omega
  have hpeel : (peelColumn lam).colLen 0 ≤ n := (colLen_zero_peelColumn_le lam).trans hlam
  have haeval_id : MvPolynomial.aeval (fun j : Fin n ↦ (bW j : B)) = AlgHom.id F B :=
    MvPolynomial.algHom_ext fun j ↦ by rw [aeval_X, AlgHom.id_apply, stdVarBasis_coe]
  have hpiW : (-1 : B) ^ n * nonzeroProd F W = mvQAlternant F n (staircase n) ^ (q - 1) := by
    rw [nonzeroProd_eq_neg_one_pow_mul_seventhE F W, hdimW, ← mul_assoc, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul, seventhE_def,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (Int.natCast_nonneg n)),
      Int.toNat_natCast, seventhSchur_eq_aeval_basis F bW, haeval_id, AlgHom.id_apply,
      mvSeventhSchur_rectangle_one]
  have huniv : mvSeventhSchur F n lam =
      (-1 : B) ^ n * nonzeroProd F W * (mvSeventhSchur F n (peelColumn lam)) ^ q := by
    apply mul_right_cancel₀ (mvQAlternant_staircase_ne_zero F n)
    rw [mvSeventhSchur_mul_staircase F n hlam,
      mvQAlternant_eq_pow_pred fun j ↦ Nat.le_add_right_of_le (hrow_pos j), hpred,
      ← mvSeventhSchur_mul_staircase F n hpeel, mul_pow, hpiW,
      mul_right_comm _ ((mvSeventhSchur F n (peelColumn lam)) ^ q), ← pow_succ,
      Nat.sub_add_cancel hq, mul_comm]
  let b : Module.Basis (Fin n) F V := Module.finBasisOfFinrankEq F V hV
  let ψ : B →ₐ[F] A := MvPolynomial.aeval (fun j : Fin n ↦ (b j : A))
  have hψX : ∀ j : Fin n, ψ (MvPolynomial.X j) = (b j : A) := fun j ↦ by dsimp [ψ]; rw [aeval_X]
  have hW_map : W.map ψ.toLinearMap = V := by
    dsimp only [W, stdVarSubspace]
    rw [Submodule.map_span, ← Set.range_comp]
    have hcomp : (ψ.toLinearMap ∘ (MvPolynomial.X : Fin n → B)) = fun j : Fin n ↦ (b j : A) :=
      funext hψX
    rw [hcomp]
    have hmap := congrArg (Submodule.map V.subtype) b.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at hmap
  have hψ_inj : Set.InjOn ψ W := by
    intro p hp r hr hpr
    let rW : W := ⟨p - r, W.sub_mem hp hr⟩
    have hr_val : V.subtype (∑ j : Fin n, bW.repr rW j • b j) = 0 := by
      have hw : W.subtype (∑ j : Fin n, bW.repr rW j • bW j) = p - r :=
        congrArg W.subtype (bW.sum_repr rW)
      have hψw : ψ (p - r) = 0 := by rw [map_sub, hpr, sub_self]
      rw [← hw, map_sum, map_sum] at hψw
      rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hψw
      rw [map_smul, map_smul, map_smul, Submodule.coe_subtype, Submodule.coe_subtype,
        stdVarBasis_coe, hψX]
    have hr_sum : ∑ j : Fin n, bW.repr rW j • b j = 0 := Subtype.ext hr_val
    have hrepr : bW.repr rW = 0 := by
      ext j
      have hbj := congrArg (fun f : Fin n →₀ F ↦ f j) (congrArg b.repr hr_sum)
      simpa [map_sum, map_smul, Finsupp.single_apply, eq_comm] using hbj
    exact sub_eq_zero.mp (congrArg Subtype.val (bW.repr.map_eq_zero_iff.mp hrepr))
  have happly := congrArg ψ huniv
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow,
    map_nonzeroProd F ψ hψ_inj, hW_map] at happly
  simpa only [ψ, ← seventhSchur_eq_aeval_basis F b] using happly

/-- Frobenius endomorphism form of `seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_pow` when
`[Fintype F]` is available. -/
theorem seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_frobenius {F A : Type*} [Field F]
    [Fintype F] [CommRing A] [Algebra F A] {n : ℕ} (hn : 0 < n) (V : Submodule F A)
    [Module.Finite F V] (hV : Module.finrank F V = n) {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hlast : 1 ≤ lam.rowLen (n - 1)) :
    seventhSchur F V lam =
      (-1 : A) ^ n * nonzeroProd F V *
        FiniteField.frobeniusAlgHom F A (seventhSchur F V (peelColumn lam)) := by
  rw [FiniteField.coe_frobeniusAlgHom, ← Nat.card_eq_fintype_card]
  exact seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_pow hn V hV hlam hlast

end ColumnPeeling

/-! ### 5. Complete-Flag Bijection Through an Internal Quotient by a Line -/

section FlagAboveLine

variable {F A : Type*} [Field F] [Finite F] [CommRing A] [IsDomain A] [Algebra F A]

omit [Finite F] [IsDomain A] in
private lemma finrank_comap_subtype_of_le {V W : Submodule F A} (hWV : W ≤ V) :
    Module.finrank F (W.comap V.subtype) = Module.finrank F W := by
  have hmc : (W.comap V.subtype).map V.subtype = W :=
    Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hWV)
  exact ((Submodule.equivMapOfInjective V.subtype V.injective_subtype
    (W.comap V.subtype)).trans (LinearEquiv.ofEq _ _ hmc)).finrank_eq

omit [Field F] [Finite F] [CommRing A] [IsDomain A] [Algebra F A] in
private lemma rev_castSucc_eq_succ_rev {m : ℕ} (j : Fin (m + 1)) :
    (j.castSucc : Fin (m + 2)).rev = j.rev.succ := by
  ext; rw [Fin.val_rev, Fin.val_castSucc, Fin.val_succ, Fin.val_rev]; omega

section FlagAboveLineHelpers

variable {m : ℕ} {V L : Submodule F A} [Module.Finite F L]

private noncomputable def completeFlagAboveLineToFun (hL1 : Module.finrank F L = 1)
    (Fl : Module.CompleteFlag F (m + 1) V)
    (hFl : completeFlagStep V Fl (Fin.castSucc (Fin.last m)) = L) :
    Module.CompleteFlag F m (internalQuotient F V L) where
  subspace t :=
    (internalQuotient F (completeFlagStep V Fl t.rev.castSucc) L).comap
      (internalQuotient F V L).subtype
  subspace_zero := by
    rw [Fin.rev_zero, hFl, internalQuotient_self, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr (internalQuotient F V L).injective_subtype]
  subspace_last := by
    rw [Fin.rev_last, Fin.castSucc_zero, completeFlagStep_zero, Submodule.comap_subtype_self]
  mono _ _ ht :=
    Submodule.comap_mono <| internalQuotient_mono_left F <|
      antitone_completeFlagStep V Fl <| Fin.castSucc_le_castSucc_iff.mpr (Fin.rev_le_rev.mpr ht)
  finrank_subspace t := by
    have hLW : L ≤ completeFlagStep V Fl t.rev.castSucc :=
      hFl.symm.trans_le (antitone_completeFlagStep V Fl
        (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last t.rev)))
    have hWQ : internalQuotient F (completeFlagStep V Fl t.rev.castSucc) L ≤
        internalQuotient F V L :=
      internalQuotient_mono_left F (completeFlagStep_le V Fl t.rev.castSucc)
    rw [finrank_comap_subtype_of_le hWQ, finrank_internalQuotient F hLW, hL1,
      finrank_completeFlagStep, Fin.val_castSucc, Fin.val_rev]
    omega

private noncomputable def completeFlagAboveLinePullback (hLV : L ≤ V)
    (FlQ : Module.CompleteFlag F m (internalQuotient F V L))
    (t : Fin (m + 1)) : {W : Submodule F A // L ≤ W ∧ W ≤ V} :=
  (internalQuotientSubmoduleOrderIso F hLV).symm
    ⟨(FlQ.subspace t).map (internalQuotient F V L).subtype,
      Submodule.map_subtype_le (internalQuotient F V L) (FlQ.subspace t)⟩

private lemma internalQuotient_completeFlagAboveLinePullback (hLV : L ≤ V)
    (FlQ : Module.CompleteFlag F m (internalQuotient F V L)) (t : Fin (m + 1)) :
    internalQuotient F (completeFlagAboveLinePullback hLV FlQ t).1 L =
      (FlQ.subspace t).map (internalQuotient F V L).subtype := by
  have happ := congrArg Subtype.val
    ((internalQuotientSubmoduleOrderIso F hLV).apply_symm_apply
      ⟨(FlQ.subspace t).map (internalQuotient F V L).subtype,
        Submodule.map_subtype_le (internalQuotient F V L) (FlQ.subspace t)⟩)
  rwa [coe_internalQuotientSubmoduleOrderIso_apply] at happ

private noncomputable def completeFlagAboveLineInvSubspace (hLV : L ≤ V)
    (FlQ : Module.CompleteFlag F m (internalQuotient F V L)) : Fin (m + 2) → Submodule F V :=
  Fin.cases ⊥ fun t ↦ (completeFlagAboveLinePullback hLV FlQ t).1.comap V.subtype

@[simp]
private lemma completeFlagAboveLineInvSubspace_zero (hLV : L ≤ V)
    (FlQ : Module.CompleteFlag F m (internalQuotient F V L)) :
    completeFlagAboveLineInvSubspace hLV FlQ 0 = ⊥ := Fin.cases_zero

@[simp]
private lemma completeFlagAboveLineInvSubspace_succ (hLV : L ≤ V)
    (FlQ : Module.CompleteFlag F m (internalQuotient F V L)) (t : Fin (m + 1)) :
    completeFlagAboveLineInvSubspace hLV FlQ t.succ =
      (completeFlagAboveLinePullback hLV FlQ t).1.comap V.subtype := Fin.cases_succ t

variable [Module.Finite F V]

private lemma finrank_completeFlagAboveLinePullback (hLV : L ≤ V) (hL1 : Module.finrank F L = 1)
    (FlQ : Module.CompleteFlag F m (internalQuotient F V L)) (t : Fin (m + 1)) :
    Module.finrank F (completeFlagAboveLinePullback hLV FlQ t).1 = t.val + 1 := by
  set U_t := completeFlagAboveLinePullback hLV FlQ t
  have : Module.Finite F U_t.1 :=
    Module.Finite.of_injective (Submodule.inclusion U_t.2.2) (Submodule.inclusion_injective U_t.2.2)
  have hadd := finrank_internalQuotient_add F U_t.2.1
  rw [internalQuotient_completeFlagAboveLinePullback hLV FlQ t, hL1,
    ← (Submodule.equivMapOfInjective (internalQuotient F V L).subtype
      (internalQuotient F V L).injective_subtype _).finrank_eq, FlQ.finrank_subspace] at hadd
  exact hadd.symm

private noncomputable def completeFlagAboveLineInvFun (hV : Module.finrank F V = m + 1)
    (hLV : L ≤ V) (hL1 : Module.finrank F L = 1)
    (FlQ : Module.CompleteFlag F m (internalQuotient F V L)) :
    Module.CompleteFlag F (m + 1) V where
  subspace := completeFlagAboveLineInvSubspace hLV FlQ
  subspace_zero := completeFlagAboveLineInvSubspace_zero hLV FlQ
  subspace_last := by
    rw [← Fin.succ_last m, completeFlagAboveLineInvSubspace_succ]
    set U_l := completeFlagAboveLinePullback hLV FlQ (Fin.last m)
    have : Module.Finite F U_l.1 :=
      Module.Finite.of_injective (Submodule.inclusion U_l.2.2)
        (Submodule.inclusion_injective U_l.2.2)
    have hUeq : U_l.1 = V := Submodule.eq_of_le_of_finrank_eq U_l.2.2 <| by
      rw [finrank_completeFlagAboveLinePullback hLV hL1 FlQ (Fin.last m), Fin.val_last, hV]
    rw [hUeq, Submodule.comap_subtype_self]
  mono := by
    intro k₁ k₂ hk
    induction k₁ using Fin.cases with
    | zero => rw [completeFlagAboveLineInvSubspace_zero]; exact bot_le
    | succ t₁ =>
      induction k₂ using Fin.cases with
      | zero => exact absurd hk (not_le_of_gt (Fin.succ_pos t₁))
      | succ t₂ =>
        rw [completeFlagAboveLineInvSubspace_succ, completeFlagAboveLineInvSubspace_succ]
        exact Submodule.comap_mono <|
          (internalQuotientSubmoduleOrderIso F hLV).symm.monotone <|
            Submodule.map_mono (FlQ.mono (Fin.succ_le_succ_iff.mp hk))
  finrank_subspace := by
    intro k
    induction k using Fin.cases with
    | zero => rw [completeFlagAboveLineInvSubspace_zero]; exact finrank_bot F V
    | succ t =>
      rw [completeFlagAboveLineInvSubspace_succ,
        finrank_comap_subtype_of_le (completeFlagAboveLinePullback hLV FlQ t).2.2,
        finrank_completeFlagAboveLinePullback hLV hL1 FlQ t, Fin.val_succ]

private lemma completeFlagStep_completeFlagAboveLineInvFun_last (hV : Module.finrank F V = m + 1)
    (hLV : L ≤ V) (hL1 : Module.finrank F L = 1)
    (FlQ : Module.CompleteFlag F m (internalQuotient F V L)) :
    completeFlagStep V (completeFlagAboveLineInvFun hV hLV hL1 FlQ)
      (Fin.castSucc (Fin.last m)) = L := by
  have hrev : (Fin.castSucc (Fin.last m)).rev = (0 : Fin (m + 1)).succ := by
    simpa only [Fin.rev_last] using rev_castSucc_eq_succ_rev (Fin.last m)
  rw [completeFlagStep_def, hrev]
  change (completeFlagAboveLineInvSubspace hLV FlQ ((0 : Fin (m + 1)).succ)).map V.subtype = L
  rw [completeFlagAboveLineInvSubspace_succ]
  set U0 := completeFlagAboveLinePullback hLV FlQ 0
  have : Module.Finite F U0.1 :=
    Module.Finite.of_injective (Submodule.inclusion U0.2.2) (Submodule.inclusion_injective U0.2.2)
  have hU0 : U0.1 = L := (Submodule.eq_of_le_of_finrank_eq U0.2.1 <| by
    rw [hL1, finrank_completeFlagAboveLinePullback hLV hL1 FlQ 0, Fin.val_zero, zero_add]).symm
  rw [hU0]
  exact Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hLV)

end FlagAboveLineHelpers

/-- Canonical equivalence between complete flags `V = V_0 > V_1 > ... > V_m = L > 0` in an
`(m + 1)`-dimensional subspace `V ⊆ A` whose penultimate step equals a given line `L ≤ V` and
complete flags in the `m`-dimensional internal quotient `V // L`, induced by `U ↦ U // L`. -/
noncomputable def completeFlagAboveLineEquiv {m : ℕ} {V L : Submodule F A}
    [Module.Finite F V] [Module.Finite F L] (hV : Module.finrank F V = m + 1)
    (hLV : L ≤ V) (hL1 : Module.finrank F L = 1) :
    {Fl : Module.CompleteFlag F (m + 1) V //
        completeFlagStep V Fl (Fin.castSucc (Fin.last m)) = L} ≃
      Module.CompleteFlag F m (internalQuotient F V L) where
  toFun Fl := completeFlagAboveLineToFun hL1 Fl.1 Fl.2
  invFun FlQ :=
    ⟨completeFlagAboveLineInvFun hV hLV hL1 FlQ,
      completeFlagStep_completeFlagAboveLineInvFun_last hV hLV hL1 FlQ⟩
  left_inv := fun ⟨Fl, hFl⟩ ↦ by
    apply Subtype.ext
    ext k x
    induction k using Fin.cases with
    | zero =>
      change x ∈ completeFlagAboveLineInvSubspace hLV _ 0 ↔ x ∈ Fl.subspace 0
      rw [completeFlagAboveLineInvSubspace_zero, Fl.subspace_zero]
    | succ t =>
      change x ∈ completeFlagAboveLineInvSubspace hLV
        (completeFlagAboveLineToFun hL1 Fl hFl) t.succ ↔ x ∈ Fl.subspace t.succ
      rw [completeFlagAboveLineInvSubspace_succ]
      have hLW : L ≤ completeFlagStep V Fl t.rev.castSucc :=
        hFl.symm.trans_le (antitone_completeFlagStep V Fl
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last t.rev)))
      have hWV : completeFlagStep V Fl t.rev.castSucc ≤ V :=
        completeFlagStep_le V Fl t.rev.castSucc
      have hWQ : internalQuotient F (completeFlagStep V Fl t.rev.castSucc) L ≤
          internalQuotient F V L :=
        internalQuotient_mono_left F hWV
      have hmcQ : (((completeFlagAboveLineToFun hL1 Fl hFl).subspace t).map
          (internalQuotient F V L).subtype) =
          internalQuotient F (completeFlagStep V Fl t.rev.castSucc) L :=
        Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hWQ)
      have hpull : completeFlagAboveLinePullback hLV (completeFlagAboveLineToFun hL1 Fl hFl) t =
          ⟨completeFlagStep V Fl t.rev.castSucc, ⟨hLW, hWV⟩⟩ := by
        dsimp [completeFlagAboveLinePullback]
        have heq : (⟨((completeFlagAboveLineToFun hL1 Fl hFl).subspace t).map
            (internalQuotient F V L).subtype,
            Submodule.map_subtype_le (internalQuotient F V L) _⟩ :
            {T : Submodule F A // T ≤ internalQuotient F V L}) =
            internalQuotientSubmoduleOrderIso F hLV
              ⟨completeFlagStep V Fl t.rev.castSucc, ⟨hLW, hWV⟩⟩ := by
          ext y; simp [hmcQ]
        rw [heq, OrderIso.symm_apply_apply]
      rw [hpull]
      dsimp
      rw [completeFlagStep_def, rev_castSucc_eq_succ_rev, Fin.rev_rev,
        Submodule.comap_map_eq_of_injective V.injective_subtype]
  right_inv FlQ := by
    ext t x
    have hstep : completeFlagStep V (completeFlagAboveLineInvFun hV hLV hL1 FlQ)
        t.rev.castSucc = (completeFlagAboveLinePullback hLV FlQ t).1 := by
      rw [completeFlagStep_def, rev_castSucc_eq_succ_rev, Fin.rev_rev]
      change (completeFlagAboveLineInvSubspace hLV FlQ t.succ).map V.subtype = _
      rw [completeFlagAboveLineInvSubspace_succ]
      exact Submodule.map_comap_eq_self
        (by simpa [Submodule.range_subtype] using (completeFlagAboveLinePullback hLV FlQ t).2.2)
    change x ∈ (internalQuotient F
      (completeFlagStep V (completeFlagAboveLineInvFun hV hLV hL1 FlQ) t.rev.castSucc) L).comap
      (internalQuotient F V L).subtype ↔ x ∈ FlQ.subspace t
    rw [hstep, internalQuotient_completeFlagAboveLinePullback hLV FlQ t,
      Submodule.comap_map_eq_of_injective (internalQuotient F V L).injective_subtype]

/-- Under `completeFlagAboveLineEquiv`, the `j`-th descending step in `V // L` equals
`(V_j) // L`. -/
@[simp, grind =]
theorem completeFlagStep_completeFlagAboveLineEquiv {m : ℕ} {V L : Submodule F A}
    [Module.Finite F V] [Module.Finite F L] (hV : Module.finrank F V = m + 1)
    (hLV : L ≤ V) (hL1 : Module.finrank F L = 1)
    (Fl : {Fl : Module.CompleteFlag F (m + 1) V //
      completeFlagStep V Fl (Fin.castSucc (Fin.last m)) = L})
    (j : Fin (m + 1)) :
    completeFlagStep (internalQuotient F V L) (completeFlagAboveLineEquiv hV hLV hL1 Fl) j =
      internalQuotient F (completeFlagStep V Fl.1 j.castSucc) L := by
  rw [completeFlagStep_def]
  change ((internalQuotient F (completeFlagStep V Fl.1 j.rev.rev.castSucc) L).comap
      (internalQuotient F V L).subtype).map (internalQuotient F V L).subtype =
    internalQuotient F (completeFlagStep V Fl.1 j.castSucc) L
  rw [Fin.rev_rev]
  have hWQ : internalQuotient F (completeFlagStep V Fl.1 j.castSucc) L ≤
      internalQuotient F V L :=
    internalQuotient_mono_left F (completeFlagStep_le V Fl.1 j.castSucc)
  exact Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hWQ)

/-- By the internal-quotient tower law, the `i`-th consecutive step quotient of
`completeFlagAboveLineEquiv hV hLV hL1 Fl` in `V // L` coincides with `V_i // V_{i+1}`. -/
theorem internalQuotient_completeFlagAboveLineEquiv_step {m : ℕ} {V L : Submodule F A}
    [Module.Finite F V] [Module.Finite F L] (hV : Module.finrank F V = m + 1)
    (hLV : L ≤ V) (hL1 : Module.finrank F L = 1)
    (Fl : {Fl : Module.CompleteFlag F (m + 1) V //
      completeFlagStep V Fl (Fin.castSucc (Fin.last m)) = L})
    (i : Fin m) :
    internalQuotient F
      (completeFlagStep (internalQuotient F V L)
        (completeFlagAboveLineEquiv hV hLV hL1 Fl) i.castSucc)
      (completeFlagStep (internalQuotient F V L)
        (completeFlagAboveLineEquiv hV hLV hL1 Fl) i.succ) =
      internalQuotient F
        (completeFlagStep V Fl.1 i.castSucc.castSucc)
        (completeFlagStep V Fl.1 i.succ.castSucc) := by
  have hL_le : L ≤ completeFlagStep V Fl.1 i.succ.castSucc :=
    Fl.2.symm.trans_le (antitone_completeFlagStep V Fl.1
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ)))
  rw [internalQuotient_congr_both
    (completeFlagStep_completeFlagAboveLineEquiv hV hLV hL1 Fl i.castSucc)
    (completeFlagStep_completeFlagAboveLineEquiv hV hLV hL1 Fl i.succ)]
  exact (internalQuotient_tower F (completeFlagStep V Fl.1 i.castSucc.castSucc) hL_le).symm

end FlagAboveLine

/-! ### 6. Concrete Non-Vacuity Witness over `ZMod 2` -/

section Witness

/-- Concrete non-vacuity witness on `V = span {X 0, X 1} ≤ MvPolynomial (Fin 2) (ZMod 2)` and
`lam = YoungDiagram.rectangle 2 2`, verifying `finrank = 2`, `1 ≤ lam.rowLen 1`,
`peelColumn (YoungDiagram.rectangle 2 2) = YoungDiagram.rectangle 2 1`, and
`seventhSchur (ZMod 2) V lam ≠ 0`. -/
theorem peelColumn_and_flag_mvPolynomial_zmod_two_witness :
    let V : Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
      Submodule.span (ZMod 2) {MvPolynomial.X 0, MvPolynomial.X 1}
    let lam := YoungDiagram.rectangle 2 2
    have : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite (ZMod 2) (by simp)
    Module.finrank (ZMod 2) V = 2 ∧
      1 ≤ lam.rowLen 1 ∧
      peelColumn lam = YoungDiagram.rectangle 2 1 ∧
      seventhSchur (ZMod 2) V lam ≠ 0 := by
  intro V lam hfinV
  have hV_eq : V = stdVarSubspace (ZMod 2) 2 := by
    dsimp [V, stdVarSubspace]
    congr 1
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    exact ⟨by rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl],
      by rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
  have hdim : Module.finrank (ZMod 2) V = 2 := by
    rw [hV_eq]
    exact (Module.finrank_eq_card_basis (stdVarBasis (ZMod 2) 2)).trans (Fintype.card_fin 2)
  have hrow1 : 1 ≤ lam.rowLen 1 := by
    dsimp [lam]; rw [YoungDiagram.rowLen_rectangle]; decide
  have hpeel : peelColumn lam = YoungDiagram.rectangle 2 1 := by
    dsimp [lam]; exact peelColumn_rectangle 2 2
  refine ⟨hdim, hrow1, hpeel, ?_⟩
  have hcol22 : lam.colLen 0 ≤ 2 := by
    dsimp [lam]; rw [YoungDiagram.colLen_rectangle_eq_ite]; decide
  have hcol21 : (YoungDiagram.rectangle 2 1).colLen 0 ≤ 2 := by
    rw [YoungDiagram.colLen_rectangle_eq_ite]; decide
  have hrow21 : 1 ≤ (YoungDiagram.rectangle 2 1).rowLen 1 := by
    rw [YoungDiagram.rowLen_rectangle]; decide
  have hS22 := seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_pow
    (by decide : 0 < 2) V hdim hcol22 hrow1
  have hS21 := seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_pow
    (by decide : 0 < 2) V hdim hcol21 hrow21
  rw [hpeel] at hS22
  rw [peelColumn_rectangle, YoungDiagram.rectangle_zero_right, seventhSchur_bot, one_pow,
    mul_one] at hS21
  rw [hS22, hS21]
  have hpi_ne : nonzeroProd (ZMod 2) V ≠ 0 := nonzeroProd_ne_zero V
  have hsign_ne : (-1 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 ≠ 0 := by simp
  exact mul_ne_zero (mul_ne_zero hsign_ne hpi_ne)
    (pow_ne_zero _ (mul_ne_zero hsign_ne hpi_ne))

end Witness

end Papers.arxiv_2605_26775
