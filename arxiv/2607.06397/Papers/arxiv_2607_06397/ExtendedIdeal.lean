module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Demin and Fabrice Rouillier,
   "Fast Rational Univariate Representation via Gaussian Elimination", arXiv:2607.06397 (v2),
   https://arxiv.org/abs/2607.06397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.BlockElimination
public import Mathlib.Data.Fintype.WithTopBot
public import Papers.arxiv_2607_06397.ShapePosition
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases

/-!
# Extended Ideal, Bivariate Elimination Criterion (Lemma 1), and Shared Quotient Basis

This module formalizes Sections 2.2, 2.3, 3 (line 208), and 4.1 (lines 224–227) of Demin and
Rouillier, *Fast Rational Univariate Representation via Gaussian Elimination*
(`arXiv:2607.06397v2`), under standard Lean axioms. All declarations live in
`Papers.arxiv_2607_06397`.

1. **Extended ideal $I_T = I + \langle T - t \rangle$ (Section 2.2, lines 118–128)**:
   * `includeVars`, `contractExtended`, and `extendedIdeal` realize
     $k[x_\sigma] \to k[T, x_\sigma] = k[\mathrm{WithTop}\ \sigma]$ (with $T = x_\top$) and
     $I_T = I \cdot k[T, x_\sigma] + \langle T - t \rangle$.
   * `quotientExtendedIdealAlgEquiv` proves $k[T, x_\sigma]/I_T \simeq_k k[x_\sigma]/I$,
     preserving finite-dimensionality (`finiteDimensional_quotient_extendedIdeal`).
   * `zeroLocusExtendedIdealEquiv` establishes the variety bijection $V(I_T) \simeq V(I)$, and
     `IsRationalUnivariateRepr.of_extendedIdeal` transfers an RUR of $I_T$ (or $\sqrt{I_T}$) w.r.t.
     $T$ to an RUR of $I$ w.r.t. $t$.
   * `exists_isInShapePosition_radical_extendedIdeal_of_infinite` proves that over an infinite
     perfect field $k$, there exists $a : \sigma \to k$ such that $\sqrt{I_T}$ is in shape
     position with respect to $T$, yielding an RUR of $I$
     (`exists_rur_via_extendedIdeal_of_infinite`).

2. **Verifying the linear form and bivariate elimination criterion — Lemma 1 (Section 2.3,
   lines 132, 134–141)**:
   * `injOn_linearFormEval_iff_exists_isInShapePosition_radical_extendedIdeal` proves the
     Section 2.3 equivalence (line 132): over a perfect field $k$ and algebraically closed
     extension $K / k$, $t$ is injective on $V(I)$ iff $\sqrt{I_T}$ is in shape position
     w.r.t. $T$.
   * `bivarInclude` embeds $k[x_i, T]$ into $k[T, x_\sigma]$ ($x_0 \mapsto x_i$, $x_1 \mapsto T$),
     and `bivarElimIdeal J i` defines $J \cap k[T, x_i]$.
   * `isInShapePosition_iff_forall_bivarElimIdeal` and the existential form
     `exists_isInShapePosition_iff_forall_exists_bivarElimIdeal` prove Lemma 1 (lines 134–141):
     $J$ is in shape position w.r.t. $T$ iff every bivariate elimination ideal
     $J \cap k[T, x_i]$ is in shape position w.r.t. $T$.
   * `injOn_linearFormEval_iff_forall_exists_isInShapePosition_bivarElimIdeal_radical` combines
     both results: $t$ is injective on $V(I)$ iff every $\sqrt{I_T} \cap k[T, x_i]$ is in shape
     position w.r.t. $T$.

3. **Shared monomial basis and coinciding multiplication matrices (Section 3, line 208;
   Section 4.1, lines 224–227)**:
   * `extendedMonomialOrder m` lifts `m : MonomialOrder σ` via `MonomialOrder.optionLex` so
     $T = x_\top$ is eliminated first (`degree (X ⊤ - includeVars t) = Finsupp.single ⊤ 1`).
   * `standardMonomials_extendedIdeal_eq` and `standardMonomialsEquivExtended` prove that
     $k[T, x_\sigma]/I_T$ and $k[x_\sigma]/I$ share the same standard monomial basis $\mathcal{B}$.
   * `quotientNormalForm_extendedIdeal_includeVars`, `quotientReprVec_extendedIdeal`,
     `varMulMatrix_extendedIdeal_some`, and `varMulMatrix_extendedIdeal_top` prove that
     $M_{x_i}$ coincides on $k[x_\sigma]/I$ and $k[T, x_\sigma]/I_T$ while $M_T$ on $I_T$ equals
     `linearFormMulMatrix m I a`.

## Main declarations

* `includeVars`, `contractExtended`, `extendedIdeal`, `includeVars_mem_extendedIdeal_iff`,
  `quotientExtendedIdealAlgEquiv`, `finiteDimensional_quotient_extendedIdeal`
* `extendPoint`, `mem_zeroLocus_extendedIdeal_iff`, `zeroLocusExtendedIdealEquiv`,
  `IsRationalUnivariateRepr.of_extendedIdeal`,
  `isRationalUnivariateRepr_of_isInShapePosition_extendedIdeal`,
  `isRationalUnivariateRepr_of_isInShapePosition_radical_extendedIdeal`,
  `injOn_linearFormEval_iff_exists_isInShapePosition_radical_extendedIdeal`,
  `exists_isInShapePosition_radical_extendedIdeal_of_infinite`,
  `exists_rur_via_extendedIdeal_of_infinite`
* `bivarEmbed`, `bivarInclude`, `bivarElimIdeal`,
  `isInShapePosition_iff_forall_bivarElimIdeal`,
  `exists_isInShapePosition_iff_forall_exists_bivarElimIdeal`,
  `injOn_linearFormEval_iff_forall_exists_isInShapePosition_bivarElimIdeal_radical`
* `withTopEquivOption`, `extendedMonomialOrder`, `extendedMonomialOrder_le_iff`,
  `extendedMonomialOrder_lt_iff`, `degree_extendedMonomialOrder_top_sub_includeVars`,
  `standardMonomials_extendedIdeal_eq`, `standardMonomialsEquivExtended`,
  `quotientNormalForm_extendedIdeal_eq`, `quotientReprVec_extendedIdeal_eq`,
  `varMulMatrix_extendedIdeal_some`, `varMulMatrix_extendedIdeal_top`

## Source correspondence

* Section 2.2 (lines 118–128): `includeVars`, `contractExtended`,
  `extendedIdeal`, `quotientExtendedIdealAlgEquiv`, `zeroLocusExtendedIdealEquiv`,
  `IsRationalUnivariateRepr.of_extendedIdeal`,
  `exists_isInShapePosition_radical_extendedIdeal_of_infinite`,
  `exists_rur_via_extendedIdeal_of_infinite`.
* Section 2.3 (line 132; Lemma 1 at lines 134–141):
  `injOn_linearFormEval_iff_exists_isInShapePosition_radical_extendedIdeal`,
  `bivarInclude`, `bivarElimIdeal`,
  `isInShapePosition_iff_forall_bivarElimIdeal`,
  `exists_isInShapePosition_iff_forall_exists_bivarElimIdeal`,
  `injOn_linearFormEval_iff_forall_exists_isInShapePosition_bivarElimIdeal_radical`.
* Section 3 (line 208) & Section 4.1 (lines 224–227):
  `extendedMonomialOrder`, `standardMonomials_extendedIdeal_eq`,
  `standardMonomialsEquivExtended`, `quotientNormalForm_extendedIdeal_eq`,
  `quotientReprVec_extendedIdeal_eq`, `varMulMatrix_extendedIdeal_some`,
  `varMulMatrix_extendedIdeal_top`.
-/

public section

namespace Papers.arxiv_2607_06397

open scoped Matrix MonomialOrder
open MvPolynomial MonomialOrder

/-! ### 1. Extended Ideal $I_T = I + \langle T - t \rangle$ (Section 2.2) -/

section ExtendedIdeal

variable {σ k K : Type*}

/-- The `k`-algebra inclusion $k[x_\sigma] \to k[T, x_\sigma]$ into `MvPolynomial (WithTop σ) k`,
mapping `X i ↦ X (WithTop.some i)` while reserving `X (⊤ : WithTop σ)` for the new indeterminate
$T$. -/
noncomputable def includeVars [CommSemiring k] :
    MvPolynomial σ k →ₐ[k] MvPolynomial (WithTop σ) k :=
  rename WithTop.some

theorem includeVars_def [CommSemiring k] :
    (includeVars : MvPolynomial σ k →ₐ[k] MvPolynomial (WithTop σ) k) = rename WithTop.some := by
  rfl

@[simp, grind =]
theorem includeVars_X [CommSemiring k] (i : σ) :
    includeVars (X i : MvPolynomial σ k) = X (WithTop.some i) := by
  simp [includeVars]

@[grind =]
theorem includeVars_C [CommSemiring k] (c : k) :
    includeVars (C c : MvPolynomial σ k) = C c := by
  simp [includeVars]

@[simp, grind =]
theorem includeVars_monomial [CommSemiring k] (d : σ →₀ ℕ) (c : k) :
    includeVars (monomial d c : MvPolynomial σ k) = monomial (d.mapDomain WithTop.some) c := by
  simp [includeVars, rename_monomial]

theorem includeVars_injective [CommSemiring k] :
    Function.Injective (includeVars : MvPolynomial σ k →ₐ[k] MvPolynomial (WithTop σ) k) :=
  rename_injective WithTop.some WithTop.coe_injective

@[simp]
theorem includeVars_eq_zero_iff [CommSemiring k] (p : MvPolynomial σ k) :
    includeVars p = 0 ↔ p = 0 :=
  map_eq_zero_iff includeVars includeVars_injective

@[simp, grind =]
theorem aeval_includeVars [CommSemiring k] [CommSemiring K] [Algebra k K]
    (y : WithTop σ → K) (p : MvPolynomial σ k) :
    aeval y (includeVars p) = aeval (fun i ↦ y (WithTop.some i)) p := by
  simp [includeVars, aeval_rename, Function.comp_def]

variable [Fintype σ]

/-- The `k`-algebra retraction $k[T, x_\sigma] \to k[x_\sigma]$ substituting
$T \mapsto t = \sum_i a_i x_i$ and $x_i \mapsto x_i$. -/
noncomputable def contractExtended [CommSemiring k] (a : σ → k) :
    MvPolynomial (WithTop σ) k →ₐ[k] MvPolynomial σ k :=
  aeval (WithTop.recTopCoe (linearFormPoly a) X)

theorem contractExtended_def [CommSemiring k] (a : σ → k) :
    contractExtended a = aeval (WithTop.recTopCoe (linearFormPoly a) X) := by
  rfl

@[simp, grind =]
theorem contractExtended_X_top [CommSemiring k] (a : σ → k) :
    contractExtended a (X (⊤ : WithTop σ)) = linearFormPoly a := by
  simp [contractExtended]

@[simp, grind =]
theorem contractExtended_X_some [CommSemiring k] (a : σ → k) (i : σ) :
    contractExtended a (X (WithTop.some i)) = X i := by
  simp [contractExtended]

@[simp]
theorem contractExtended_comp_includeVars [CommSemiring k] (a : σ → k) :
    (contractExtended a).comp includeVars = AlgHom.id k (MvPolynomial σ k) := by
  ext i
  simp

@[simp, grind =]
theorem contractExtended_includeVars [CommSemiring k] (a : σ → k) (p : MvPolynomial σ k) :
    contractExtended a (includeVars p) = p :=
  AlgHom.congr_fun (contractExtended_comp_includeVars a) p

/-- The extended ideal $I_T := I + \langle T - t \rangle \subseteq k[T, x_1, \dots, x_n]$
(`arXiv:2607.06397v2`, Section 2.2, lines 122–126), where $T$ is `X (⊤ : WithTop σ)` and
$t = \sum_{i \in \sigma} a_i x_i$ is `includeVars (linearFormPoly a)`. -/
noncomputable def extendedIdeal [CommRing k] (I : Ideal (MvPolynomial σ k)) (a : σ → k) :
    Ideal (MvPolynomial (WithTop σ) k) :=
  I.map includeVars + Ideal.span {X (⊤ : WithTop σ) - includeVars (linearFormPoly a)}

theorem extendedIdeal_def [CommRing k] (I : Ideal (MvPolynomial σ k)) (a : σ → k) :
    extendedIdeal I a =
      I.map includeVars + Ideal.span {X (⊤ : WithTop σ) - includeVars (linearFormPoly a)} := by
  rfl

theorem contractExtended_mem_of_mem_extendedIdeal [CommRing k] {I : Ideal (MvPolynomial σ k)}
    {a : σ → k} {P : MvPolynomial (WithTop σ) k} (hP : P ∈ extendedIdeal I a) :
    contractExtended a P ∈ I := by
  have hle : extendedIdeal I a ≤ I.comap (contractExtended a).toRingHom := by
    rw [extendedIdeal, Ideal.add_eq_sup, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le]
    refine ⟨fun p hp ↦ by simp [hp], ?_⟩
    rintro P (rfl : P = _)
    simp
  exact hle hP

/-- The contraction of `extendedIdeal I a` along `includeVars` recovers `I`:
$I_T \cap k[x_1, \dots, x_n] = I$. -/
@[simp]
theorem includeVars_mem_extendedIdeal_iff [CommRing k] (I : Ideal (MvPolynomial σ k))
    (a : σ → k) (p : MvPolynomial σ k) :
    includeVars p ∈ extendedIdeal I a ↔ p ∈ I :=
  ⟨fun h ↦ by simpa using contractExtended_mem_of_mem_extendedIdeal h,
    fun h ↦ Submodule.mem_sup_left (Ideal.mem_map_of_mem includeVars.toRingHom h)⟩

theorem comap_includeVars_extendedIdeal [CommRing k] (I : Ideal (MvPolynomial σ k))
    (a : σ → k) :
    (extendedIdeal I a).comap includeVars.toRingHom = I :=
  Ideal.ext (includeVars_mem_extendedIdeal_iff I a)

theorem sub_includeVars_contractExtended_mem_extendedIdeal [CommRing k]
    (I : Ideal (MvPolynomial σ k)) (a : σ → k) (P : MvPolynomial (WithTop σ) k) :
    P - includeVars (contractExtended a P) ∈ extendedIdeal I a := by
  let q := Ideal.Quotient.mkₐ k (extendedIdeal I a)
  have hcomp : q = (q.comp includeVars).comp (contractExtended a) := by
    ext u
    cases u using WithTop.recTopCoe with
    | top =>
      simp only [AlgHom.comp_apply, contractExtended_X_top]
      exact Ideal.Quotient.eq.2
        (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    | coe i => simp
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun hcomp P)

/-- The canonical `k`-algebra isomorphism
$k[T, x_1, \dots, x_n] / I_T \simeq_k k[x_1, \dots, x_n] / I$ between the quotient by the
extended ideal `extendedIdeal I a` and the quotient by `I`. -/
noncomputable def quotientExtendedIdealAlgEquiv [CommRing k] (I : Ideal (MvPolynomial σ k))
    (a : σ → k) :
    (MvPolynomial (WithTop σ) k ⧸ extendedIdeal I a) ≃ₐ[k] (MvPolynomial σ k ⧸ I) :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (extendedIdeal I a)
      ((Ideal.Quotient.mkₐ k I).comp (contractExtended a))
      fun _ hP ↦ by
        simp [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
          contractExtended_mem_of_mem_extendedIdeal hP])
    (Ideal.Quotient.liftₐ I
      ((Ideal.Quotient.mkₐ k (extendedIdeal I a)).comp includeVars)
      fun _ hp ↦ by simp [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hp])
    (AlgHom.ext <| by
      rintro ⟨p⟩
      change Ideal.Quotient.mk I (contractExtended a (includeVars p)) = Ideal.Quotient.mk I p
      rw [contractExtended_includeVars])
    (AlgHom.ext <| by
      rintro ⟨P⟩
      change Ideal.Quotient.mk (extendedIdeal I a) (includeVars (contractExtended a P)) =
        Ideal.Quotient.mk (extendedIdeal I a) P
      symm
      exact Ideal.Quotient.eq.2 (sub_includeVars_contractExtended_mem_extendedIdeal I a P))

@[simp, grind =]
theorem quotientExtendedIdealAlgEquiv_mk [CommRing k] (I : Ideal (MvPolynomial σ k))
    (a : σ → k) (P : MvPolynomial (WithTop σ) k) :
    quotientExtendedIdealAlgEquiv I a (Ideal.Quotient.mk (extendedIdeal I a) P) =
      Ideal.Quotient.mk I (contractExtended a P) := by
  rfl

@[simp, grind =]
theorem quotientExtendedIdealAlgEquiv_symm_mk [CommRing k] (I : Ideal (MvPolynomial σ k))
    (a : σ → k) (p : MvPolynomial σ k) :
    (quotientExtendedIdealAlgEquiv I a).symm (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk (extendedIdeal I a) (includeVars p) := by
  rfl

/-- Extending a zero-dimensional ideal `I` to `extendedIdeal I a` preserves finite-dimensionality
of the quotient algebra. -/
theorem finiteDimensional_quotient_extendedIdeal [Field k] (I : Ideal (MvPolynomial σ k))
    (a : σ → k) [FiniteDimensional k (MvPolynomial σ k ⧸ I)] :
    FiniteDimensional k (MvPolynomial (WithTop σ) k ⧸ extendedIdeal I a) :=
  Module.Finite.equiv (quotientExtendedIdealAlgEquiv I a).symm.toLinearEquiv

/-- Properness transfers from `I` to `extendedIdeal I a`. -/
theorem extendedIdeal_ne_top [Field k] {I : Ideal (MvPolynomial σ k)} (hI : I ≠ ⊤)
    (a : σ → k) :
    extendedIdeal I a ≠ ⊤ := by
  have _ : Nontrivial (MvPolynomial σ k ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have _ : Nontrivial (MvPolynomial (WithTop σ) k ⧸ extendedIdeal I a) :=
    (quotientExtendedIdealAlgEquiv I a).symm.injective.nontrivial
  exact Ideal.Quotient.nontrivial_iff.1 inferInstance

variable (K) in
/-- Extension of a point `x : σ → K` to `WithTop σ → K` by setting the `⊤` ($T$) coordinate to
`linearFormEval K a x` and the `WithTop.some i` ($x_i$) coordinate to `x i`. -/
def extendPoint [CommSemiring k] [CommSemiring K] [Algebra k K] (a : σ → k)
    (x : σ → K) : WithTop σ → K :=
  WithTop.recTopCoe (linearFormEval K a x) x

theorem extendPoint_def [CommSemiring k] [CommSemiring K] [Algebra k K] (a : σ → k)
    (x : σ → K) :
    extendPoint K a x = WithTop.recTopCoe (linearFormEval K a x) x := by
  rfl

@[simp, grind =]
theorem extendPoint_top [CommSemiring k] [CommSemiring K] [Algebra k K] (a : σ → k)
    (x : σ → K) :
    extendPoint K a x ⊤ = linearFormEval K a x := by
  rfl

@[simp, grind =]
theorem extendPoint_some [CommSemiring k] [CommSemiring K] [Algebra k K] (a : σ → k)
    (x : σ → K) (i : σ) :
    extendPoint K a x (WithTop.some i) = x i := by
  rfl

/-- A point `y : WithTop σ → K` lies in `zeroLocus K (extendedIdeal I a)` if and only if its
restriction `fun i ↦ y (WithTop.some i)` lies in `zeroLocus K I` and
`y ⊤ = linearFormEval K a (fun i ↦ y (WithTop.some i))`. -/
theorem mem_zeroLocus_extendedIdeal_iff [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) (a : σ → k) (y : WithTop σ → K) :
    y ∈ zeroLocus K (extendedIdeal I a) ↔
      (fun i ↦ y (WithTop.some i)) ∈ zeroLocus K I ∧
        y ⊤ = linearFormEval K a (fun i ↦ y (WithTop.some i)) := by
  refine ⟨fun hy ↦ ⟨fun p hp ↦ ?_, ?_⟩, fun ⟨hx, hy_top⟩ ↦ ?_⟩
  · simpa using hy (includeVars p) ((includeVars_mem_extendedIdeal_iff I a p).2 hp)
  · have h0 := hy (X (⊤ : WithTop σ) - includeVars (linearFormPoly a))
      (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    rw [map_sub, aeval_X, aeval_includeVars, aeval_linearFormPoly, sub_eq_zero] at h0
    exact h0
  · have hle : extendedIdeal I a ≤ RingHom.ker (aeval y).toRingHom := by
      rw [extendedIdeal, Ideal.add_eq_sup, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le]
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · change aeval y (includeVars p) = 0
        rw [aeval_includeVars]
        exact hx p hp
      · rintro P (rfl : P = _)
        change aeval y (X (⊤ : WithTop σ) - includeVars (linearFormPoly a)) = 0
        rw [map_sub, aeval_X, aeval_includeVars, aeval_linearFormPoly, hy_top, sub_self]
    exact fun P hP ↦ hle hP

variable (K) in
/-- Explicit bijection between `zeroLocus K (extendedIdeal I a)` and `zeroLocus K I`
(`arXiv:2607.06397v2`, Section 2.2, line 128), projecting `y ↦ fun i ↦ y (WithTop.some i)` with
inverse `x ↦ extendPoint K a x`. -/
def zeroLocusExtendedIdealEquiv [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) (a : σ → k) :
    zeroLocus K (extendedIdeal I a) ≃ zeroLocus K I where
  toFun y := ⟨fun i ↦ y.1 (WithTop.some i), (mem_zeroLocus_extendedIdeal_iff I a y.1).1 y.2 |>.1⟩
  invFun x := ⟨extendPoint K a x.1, (mem_zeroLocus_extendedIdeal_iff I a _).2 ⟨x.2, rfl⟩⟩
  left_inv y := Subtype.ext <| by
    ext u
    cases u using WithTop.recTopCoe with
    | top => exact ((mem_zeroLocus_extendedIdeal_iff I a y.1).1 y.2).2.symm
    | coe i => rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =]
theorem coe_zeroLocusExtendedIdealEquiv_apply [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) (a : σ → k) (y : zeroLocus K (extendedIdeal I a)) (i : σ) :
    (zeroLocusExtendedIdealEquiv K I a y : σ → K) i = y.1 (WithTop.some i) := by
  rfl

@[simp, grind =]
theorem coe_zeroLocusExtendedIdealEquiv_symm_apply [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) (a : σ → k) (x : zeroLocus K I) :
    ((zeroLocusExtendedIdealEquiv K I a).symm x : WithTop σ → K) = extendPoint K a x.1 := by
  rfl

/-- **RUR transfer from the extended ideal** (`arXiv:2607.06397v2`, Section 2.2, line 128):
any Rational Univariate Representation of `extendedIdeal I a` (or its radical) with respect to the
coordinate linear form $T$ (`Pi.single ⊤ 1`) restricts along `WithTop.some` to a Rational
Univariate Representation of `I` with linear form `a`. -/
theorem IsRationalUnivariateRepr.of_extendedIdeal [DecidableEq (WithTop σ)]
    [Field k] [Field K] [Algebra k K] {I : Ideal (MvPolynomial σ k)} {a : σ → k}
    {f : Polynomial k} {F_coord : WithTop σ → Polynomial k}
    (h : IsRationalUnivariateRepr K (extendedIdeal I a) (Pi.single (⊤ : WithTop σ) 1)
      f F_coord) :
    IsRationalUnivariateRepr K I a f (fun i ↦ F_coord (WithTop.some i)) := by
  have hrur (β : K) :
      rurPoint K f (fun i ↦ F_coord (WithTop.some i)) β =
        fun i ↦ rurPoint K f F_coord β (WithTop.some i) := by
    ext i
    simp [rurPoint_apply]
  refine IsRationalUnivariateRepr.of_parametrization
    h.aeval_derivative_ne_zero (fun β hβ ↦ ?_) (fun β hβ ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [hrur]
    exact ((mem_zeroLocus_extendedIdeal_iff I a _).1 (h.rurPoint_mem_zeroLocus β hβ)).1
  · have hmem := (mem_zeroLocus_extendedIdeal_iff I a _).1 (h.rurPoint_mem_zeroLocus β hβ)
    have htop := h.linearFormEval_rurPoint β hβ
    rw [linearFormEval_single] at htop
    rw [hrur, ← hmem.2, htop]
  · have hy : extendPoint K a x ∈ zeroLocus K (extendedIdeal I a) :=
      (mem_zeroLocus_extendedIdeal_iff I a _).2 ⟨hx, rfl⟩
    have hroot := h.aeval_linearFormEval_eq_zero (extendPoint K a x) hy
    rwa [linearFormEval_single, extendPoint_top] at hroot
  · have hy : extendPoint K a x ∈ zeroLocus K (extendedIdeal I a) :=
      (mem_zeroLocus_extendedIdeal_iff I a _).2 ⟨hx, rfl⟩
    have hrec := h.eq_rurPoint_linearFormEval (extendPoint K a x) hy
    rw [linearFormEval_single, extendPoint_top] at hrec
    ext i
    simpa [hrur] using congrFun hrec (WithTop.some i)

variable (K) in
/-- If `extendedIdeal I a` is in shape position with respect to `⊤ : WithTop σ` with `(g, g_coord)`
and `f ∣ g` has the same roots in `K` as `g` with all roots simple, then
`(a, f, fun i ↦ shapeRurCoord f g_coord (WithTop.some i))` is an RUR of `I` over `K`. -/
theorem isRationalUnivariateRepr_of_isInShapePosition_extendedIdeal
    [LinearOrder σ] [WellFoundedGT σ] [Field k] [Field K] [Algebra k K]
    {I : Ideal (MvPolynomial σ k)} {a : σ → k} {g f : Polynomial k}
    {g_coord : WithTop σ → Polynomial k}
    (h : IsInShapePosition (⊤ : WithTop σ) (extendedIdeal I a) g g_coord)
    (hfg : f ∣ g)
    (hroots : ∀ β : K, Polynomial.aeval β g = 0 →
      Polynomial.aeval β f = 0 ∧ Polynomial.aeval β (Polynomial.derivative f) ≠ 0) :
    IsRationalUnivariateRepr K I a f
      (fun i ↦ shapeRurCoord f g_coord (WithTop.some i)) := by
  classical
  exact IsRationalUnivariateRepr.of_extendedIdeal (h.isRationalUnivariateRepr K hfg hroots)

variable (K) in
/-- If `(extendedIdeal I a).radical` is in shape position with respect to `⊤ : WithTop σ` with
`(g, g_coord)` and `f ∣ g` has the same roots in `K` as `g` with all roots simple, then
`(a, f, fun i ↦ shapeRurCoord f g_coord (WithTop.some i))` is an RUR of `I` over `K`
(`arXiv:2607.06397v2`, Section 2.2, lines 127–128). -/
theorem isRationalUnivariateRepr_of_isInShapePosition_radical_extendedIdeal
    [LinearOrder σ] [WellFoundedGT σ] [Field k] [Field K] [Algebra k K]
    {I : Ideal (MvPolynomial σ k)} {a : σ → k} {g f : Polynomial k}
    {g_coord : WithTop σ → Polynomial k}
    (h : IsInShapePosition (⊤ : WithTop σ) (extendedIdeal I a).radical g g_coord)
    (hfg : f ∣ g)
    (hroots : ∀ β : K, Polynomial.aeval β g = 0 →
      Polynomial.aeval β f = 0 ∧ Polynomial.aeval β (Polynomial.derivative f) ≠ 0) :
    IsRationalUnivariateRepr K I a f
      (fun i ↦ shapeRurCoord f g_coord (WithTop.some i)) := by
  classical
  have hrad := h.isRationalUnivariateRepr K hfg hroots
  rw [isRationalUnivariateRepr_radical_iff] at hrad
  exact IsRationalUnivariateRepr.of_extendedIdeal hrad

/-- **Section 2.3 Equivalence (`arXiv:2607.06397v2`, line 132)**: for a proper zero-dimensional
ideal `I` over a perfect field `k` and an algebraically closed extension `K / k`, a linear form
`t = ∑ i, a i * x_i` is injective on `V(I)` if and only if the radical of the extended ideal
`I_T = I + ⟨T - t⟩` is in shape position with respect to `T` (`⊤ : WithTop σ`). -/
theorem injOn_linearFormEval_iff_exists_isInShapePosition_radical_extendedIdeal
    [LinearOrder σ] [Field k] [PerfectField k] [Field K] [Algebra k K] [IsAlgClosed K]
    (I : Ideal (MvPolynomial σ k)) [FiniteDimensional k (MvPolynomial σ k ⧸ I)]
    (hI : I ≠ ⊤) (a : σ → k) :
    Set.InjOn (linearFormEval K a) (zeroLocus K I) ↔
      ∃ (g : Polynomial k) (g_coord : WithTop σ → Polynomial k),
        IsInShapePosition (⊤ : WithTop σ) (extendedIdeal I a).radical g g_coord := by
  have _ : FiniteDimensional k (MvPolynomial (WithTop σ) k ⧸ extendedIdeal I a) :=
    finiteDimensional_quotient_extendedIdeal I a
  have _ : FiniteDimensional k (MvPolynomial (WithTop σ) k ⧸ (extendedIdeal I a).radical) :=
    Module.Finite.of_surjective
      (Ideal.Quotient.factorₐ k (extendedIdeal I a).le_radical).toLinearMap
      (Ideal.Quotient.factor_surjective (extendedIdeal I a).le_radical)
  have hrad_ne : (extendedIdeal I a).radical ≠ ⊤ :=
    Ideal.radical_eq_top.not.2 (extendedIdeal_ne_top hI a)
  rw [← injOn_last_iff_exists_isInShapePosition_of_isRadical (K := K)
    (x_n := (⊤ : WithTop σ)) (fun _ ↦ le_top) hrad_ne (Ideal.radical_isRadical _),
    zeroLocus_radical]
  refine ⟨fun ha y₁ hy₁ y₂ hy₂ htop ↦ ?_, fun hinj x₁ hx₁ x₂ hx₂ hlin ↦ ?_⟩
  · dsimp only at htop
    obtain ⟨hx₁, h₁⟩ := (mem_zeroLocus_extendedIdeal_iff I a y₁).1 hy₁
    obtain ⟨hx₂, h₂⟩ := (mem_zeroLocus_extendedIdeal_iff I a y₂).1 hy₂
    have hlin : linearFormEval K a (fun i ↦ y₁ (WithTop.some i)) =
        linearFormEval K a (fun i ↦ y₂ (WithTop.some i)) := by
      rw [← h₁, ← h₂, htop]
    have hsome := ha hx₁ hx₂ hlin
    ext u
    cases u using WithTop.recTopCoe with
    | top => exact htop
    | coe i => exact congrFun hsome i
  · have hy₁ : extendPoint K a x₁ ∈ zeroLocus K (extendedIdeal I a) :=
      (mem_zeroLocus_extendedIdeal_iff I a _).2 ⟨hx₁, rfl⟩
    have hy₂ : extendPoint K a x₂ ∈ zeroLocus K (extendedIdeal I a) :=
      (mem_zeroLocus_extendedIdeal_iff I a _).2 ⟨hx₂, rfl⟩
    have heq := hinj hy₁ hy₂ hlin
    ext i
    exact congrFun heq (WithTop.some i)

/-- **Existence of a separating extended ideal in shape position over an infinite field**
(`arXiv:2607.06397v2`, Section 2.2, line 127): if `k` is an infinite perfect field and `I` is a
proper zero-dimensional ideal in `MvPolynomial σ k`, then there exist `a : σ → k`,
`g : Polynomial k`, and `g_coord : WithTop σ → Polynomial k` such that `(extendedIdeal I a).radical`
is in shape position with respect to `⊤ : WithTop σ`. -/
theorem exists_isInShapePosition_radical_extendedIdeal_of_infinite
    [LinearOrder σ] [Field k] [PerfectField k] [Infinite k]
    (I : Ideal (MvPolynomial σ k)) [FiniteDimensional k (MvPolynomial σ k ⧸ I)]
    (hI : I ≠ ⊤) :
    ∃ (a : σ → k) (g : Polynomial k) (g_coord : WithTop σ → Polynomial k),
      IsInShapePosition (⊤ : WithTop σ) (extendedIdeal I a).radical g g_coord := by
  let K := AlgebraicClosure k
  obtain ⟨a, ha⟩ := exists_injOn_linearFormEval_zeroLocus_of_infinite (K := K) I
  exact ⟨a, (injOn_linearFormEval_iff_exists_isInShapePosition_radical_extendedIdeal
    (K := K) I hI a).1 ha⟩

/-- Over an infinite perfect field `k`, every proper zero-dimensional ideal `I` admits a separating
linear form `a` such that `(extendedIdeal I a).radical` is in shape position and yields a
Rational Univariate Representation of `I` over every field extension `K / k`
(`arXiv:2607.06397v2`, Section 2.2, lines 127–128). -/
theorem exists_rur_via_extendedIdeal_of_infinite
    [LinearOrder σ] [Field k] [PerfectField k] [Infinite k]
    (I : Ideal (MvPolynomial σ k)) [FiniteDimensional k (MvPolynomial σ k ⧸ I)]
    (hI : I ≠ ⊤) :
    ∃ (a : σ → k) (g : Polynomial k) (g_coord : WithTop σ → Polynomial k),
      IsInShapePosition (⊤ : WithTop σ) (extendedIdeal I a).radical g g_coord ∧
        ∀ (K : Type*) [Field K] [Algebra k K],
          IsRationalUnivariateRepr K I a g
            (fun i ↦ shapeRurCoord g g_coord (WithTop.some i)) := by
  classical
  obtain ⟨a, g, g_coord, hshape⟩ := exists_isInShapePosition_radical_extendedIdeal_of_infinite I hI
  refine ⟨a, g, g_coord, hshape, fun K _ _ ↦ ?_⟩
  have hrad := hshape.isRationalUnivariateRepr_of_isRadical K (Ideal.radical_isRadical _)
  rw [isRationalUnivariateRepr_radical_iff] at hrad
  exact IsRationalUnivariateRepr.of_extendedIdeal hrad

end ExtendedIdeal

/-! ### 2. Bivariate Elimination Criterion — Lemma 1 (Section 2.3) -/

section BivariateElimination

variable {σ k K : Type*}

/-- The embedding `Fin 2 → WithTop σ` mapping `0 ↦ (i : WithTop σ)` ($x_i$) and `1 ↦ ⊤` ($T$). -/
def bivarEmbed (i : σ) : Fin 2 → WithTop σ :=
  ![(i : WithTop σ), ⊤]

theorem bivarEmbed_def (i : σ) : bivarEmbed i = ![(i : WithTop σ), ⊤] := by
  rfl

@[simp, grind =]
theorem bivarEmbed_zero (i : σ) : bivarEmbed i 0 = (i : WithTop σ) := by
  rfl

@[simp, grind =]
theorem bivarEmbed_one (i : σ) : bivarEmbed i 1 = ⊤ := by
  rfl

/-- The `k`-algebra inclusion $k[x_i, T] \to k[T, x_1, \dots, x_n]$ from `MvPolynomial (Fin 2) k`
to `MvPolynomial (WithTop σ) k` mapping `X 0 ↦ X (WithTop.some i)` and `X 1 ↦ X ⊤`. -/
noncomputable def bivarInclude [CommSemiring k] (i : σ) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (WithTop σ) k :=
  rename (bivarEmbed i)

theorem bivarInclude_def [CommSemiring k] (i : σ) :
    (bivarInclude i : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (WithTop σ) k) =
      rename (bivarEmbed i) := by
  rfl

@[simp, grind =]
theorem bivarInclude_X_zero [CommSemiring k] (i : σ) :
    bivarInclude i (X 0 : MvPolynomial (Fin 2) k) = X (WithTop.some i) := by
  simp [bivarInclude]

@[simp, grind =]
theorem bivarInclude_X_one [CommSemiring k] (i : σ) :
    bivarInclude i (X 1 : MvPolynomial (Fin 2) k) = X (⊤ : WithTop σ) := by
  simp [bivarInclude]

@[simp, grind =]
theorem bivarInclude_univarToMv_one [CommSemiring k] (i : σ) (p : Polynomial k) :
    bivarInclude i (univarToMv (1 : Fin 2) p) = univarToMv (⊤ : WithTop σ) p := by
  simp [bivarInclude]

theorem bivarInclude_shapeCoordGen_zero [CommRing k]
    (g_coord : WithTop σ → Polynomial k) (i : σ) :
    bivarInclude i (shapeCoordGen (1 : Fin 2) ![g_coord (WithTop.some i), Polynomial.X] 0) =
      shapeCoordGen (⊤ : WithTop σ) g_coord (WithTop.some i) := by
  simp [shapeCoordGen_def]

/-- The $i$-th bivariate elimination ideal $J \cap k[T, x_i]$, defined as the contraction
`J.comap (bivarInclude i)` in `MvPolynomial (Fin 2) k` (`arXiv:2607.06397v2`, Section 2.3). -/
noncomputable def bivarElimIdeal [CommSemiring k] (J : Ideal (MvPolynomial (WithTop σ) k))
    (i : σ) : Ideal (MvPolynomial (Fin 2) k) :=
  J.comap (bivarInclude i).toRingHom

theorem bivarElimIdeal_def [CommSemiring k] (J : Ideal (MvPolynomial (WithTop σ) k)) (i : σ) :
    bivarElimIdeal J i = J.comap (bivarInclude i).toRingHom := by
  rfl

@[simp, grind =]
theorem mem_bivarElimIdeal_iff [CommSemiring k] {J : Ideal (MvPolynomial (WithTop σ) k)}
    {i : σ} {f : MvPolynomial (Fin 2) k} :
    f ∈ bivarElimIdeal J i ↔ bivarInclude i f ∈ J := by
  rw [bivarElimIdeal_def]
  rfl

theorem univarToMv_one_mem_bivarElimIdeal_iff [CommSemiring k]
    (J : Ideal (MvPolynomial (WithTop σ) k)) (i : σ) (p : Polynomial k) :
    univarToMv (1 : Fin 2) p ∈ bivarElimIdeal J i ↔ univarToMv (⊤ : WithTop σ) p ∈ J := by
  rw [mem_bivarElimIdeal_iff, bivarInclude_univarToMv_one]

/-- **Lemma 1 (explicit form)** (`arXiv:2607.06397v2`, Section 2.3, lines 134–141): for a
nonempty variable index type `σ`, an ideal `J : Ideal (MvPolynomial (WithTop σ) k)` is in shape
position with respect to `⊤ : WithTop σ` ($T$) with polynomials `(g, g_coord)` (where
`g_coord ⊤ = Polynomial.X`) if and only if for every `i : σ`, the bivariate elimination ideal
`bivarElimIdeal J i` ($J \cap k[T, x_i]$) is in shape position with respect to `(1 : Fin 2)` ($T$)
with polynomials `(g, ![g_coord (WithTop.some i), Polynomial.X])`. -/
theorem isInShapePosition_iff_forall_bivarElimIdeal
    [LinearOrder σ] [WellFoundedGT σ] [Nonempty σ] [CommRing k] [Nontrivial k]
    (J : Ideal (MvPolynomial (WithTop σ) k)) (g : Polynomial k)
    (g_coord : WithTop σ → Polynomial k) (hlast : g_coord ⊤ = Polynomial.X) :
    IsInShapePosition (⊤ : WithTop σ) J g g_coord ↔
      ∀ i : σ, IsInShapePosition (1 : Fin 2) (bivarElimIdeal J i) g
        ![g_coord (WithTop.some i), Polynomial.X] := by
  refine ⟨fun hJ i ↦ ?_, fun hBiv ↦ ?_⟩
  · have hdeg_i : ∀ j : Fin 2, j ≠ 1 →
        (![g_coord (WithTop.some i), Polynomial.X] j).degree < g.degree := by
      intro j hj
      fin_cases j
      · exact hJ.degree_coord_lt (WithTop.some i) WithTop.coe_ne_top
      · exact (hj rfl).elim
    have hsub_i :
        shapeBasis (1 : Fin 2) g ![g_coord (WithTop.some i), Polynomial.X] ⊆
          (bivarElimIdeal J i : Set (MvPolynomial (Fin 2) k)) := by
      rintro b hb
      rw [SetLike.mem_coe, mem_bivarElimIdeal_iff]
      rcases mem_shapeBasis_iff.1 hb with rfl | ⟨j, hj, rfl⟩
      · rw [bivarInclude_univarToMv_one]
        exact hJ.isReducedGroebnerBasis.isGroebnerBasis.subset
          (mem_shapeBasis_iff.2 (Or.inl rfl))
      · fin_cases j
        · change bivarInclude i
            (shapeCoordGen (1 : Fin 2) ![g_coord (WithTop.some i), Polynomial.X] 0) ∈ J
          rw [bivarInclude_shapeCoordGen_zero]
          exact hJ.isReducedGroebnerBasis.isGroebnerBasis.subset
            (mem_shapeBasis_iff.2 (Or.inr ⟨WithTop.some i, WithTop.coe_ne_top, rfl⟩))
        · exact (hj rfl).elim
    have hdvd_i : ∀ q : Polynomial k,
        univarToMv (1 : Fin 2) q ∈ bivarElimIdeal J i → g ∣ q := fun q hq ↦
      (hJ.univarToMv_mem_iff_dvd q).1 ((univarToMv_one_mem_bivarElimIdeal_iff J i q).1 hq)
    rw [eq_span_shapeBasis_of_subset_of_univarToMv_mem_imp_dvd
      (fun j ↦ by fin_cases j <;> decide) hJ.monic_poly hJ.one_le_natDegree hsub_i hdvd_i]
    exact isInShapePosition_span_shapeBasis (fun j ↦ by fin_cases j <;> decide)
      hJ.monic_poly hJ.one_le_natDegree hdeg_i rfl
  · obtain ⟨i₀⟩ := ‹Nonempty σ›
    have h0 := hBiv i₀
    have hdeg_J : ∀ u : WithTop σ, u ≠ ⊤ → (g_coord u).degree < g.degree := by
      intro u hu
      cases u using WithTop.recTopCoe with
      | top => exact (hu rfl).elim
      | coe i => simpa using (hBiv i).degree_coord_lt 0 (by decide)
    have hsub_J :
        shapeBasis (⊤ : WithTop σ) g g_coord ⊆
          (J : Set (MvPolynomial (WithTop σ) k)) := by
      rintro b hb
      rcases mem_shapeBasis_iff.1 hb with rfl | ⟨u, hu, rfl⟩
      · exact (univarToMv_one_mem_bivarElimIdeal_iff J i₀ g).1
          (h0.isReducedGroebnerBasis.isGroebnerBasis.subset (mem_shapeBasis_iff.2 (Or.inl rfl)))
      · cases u using WithTop.recTopCoe with
        | top => exact (hu rfl).elim
        | coe i =>
          have hmem_i :
              shapeCoordGen (1 : Fin 2) ![g_coord (WithTop.some i), Polynomial.X] 0 ∈
                bivarElimIdeal J i :=
            (hBiv i).isReducedGroebnerBasis.isGroebnerBasis.subset
              (mem_shapeBasis_iff.2 (Or.inr ⟨0, by decide, rfl⟩))
          rwa [mem_bivarElimIdeal_iff, bivarInclude_shapeCoordGen_zero] at hmem_i
    have hdvd_J : ∀ q : Polynomial k, univarToMv (⊤ : WithTop σ) q ∈ J → g ∣ q := fun q hq ↦
      (h0.univarToMv_mem_iff_dvd q).1 ((univarToMv_one_mem_bivarElimIdeal_iff J i₀ q).2 hq)
    rw [eq_span_shapeBasis_of_subset_of_univarToMv_mem_imp_dvd
      (fun _ ↦ le_top) h0.monic_poly h0.one_le_natDegree hsub_J hdvd_J]
    exact isInShapePosition_span_shapeBasis (fun _ ↦ le_top)
      h0.monic_poly h0.one_le_natDegree hdeg_J hlast

private theorem eq_of_monic_of_dvd_of_dvd {R : Type*} [CommRing R] [Nontrivial R]
    {p q : Polynomial R} (hp : p.Monic) (hq : q.Monic) (hpq : p ∣ q) (hqp : q ∣ p) :
    p = q := by
  rcases hpq with ⟨u, hqu⟩
  rcases hqp with ⟨v, hpv⟩
  have hu0 : u ≠ 0 := by
    intro hu
    rw [hu, mul_zero] at hqu
    exact hq.ne_zero hqu
  have hv0 : v ≠ 0 := by
    intro hv
    rw [hv, mul_zero] at hpv
    exact hp.ne_zero hpv
  have hdeg_q : q.natDegree = p.natDegree + u.natDegree := by
    rw [hqu]
    exact Polynomial.natDegree_mul' (by simp [hp.leadingCoeff, hu0])
  have hdeg_p : p.natDegree = q.natDegree + v.natDegree := by
    rw [hpv]
    exact Polynomial.natDegree_mul' (by simp [hq.leadingCoeff, hv0])
  have hu_deg : u.natDegree = 0 := by omega
  have hu_eq : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
  have hu_one : u.coeff 0 = 1 := by
    have hcoeff := congrArg (fun r : Polynomial R ↦ r.coeff p.natDegree) hqu
    rw [show p.natDegree = q.natDegree by omega, hq.coeff_natDegree,
      show q.natDegree = p.natDegree by omega, hu_eq, Polynomial.coeff_mul_C,
      hp.coeff_natDegree, one_mul] at hcoeff
    exact hcoeff.symm
  rw [hu_eq, hu_one, map_one, mul_one] at hqu
  exact hqu.symm

/-- **Lemma 1 (existential form)** (`arXiv:2607.06397v2`, Section 2.3, lines 134–141): an ideal
`J : Ideal (MvPolynomial (WithTop σ) k)` (for nonempty `σ`) is in shape position with respect to
`⊤ : WithTop σ` ($T$) if and only if every bivariate elimination ideal `bivarElimIdeal J i`
($J \cap k[T, x_i]$) is in shape position with respect to `(1 : Fin 2)` ($T$). -/
theorem exists_isInShapePosition_iff_forall_exists_bivarElimIdeal
    [LinearOrder σ] [WellFoundedGT σ] [Nonempty σ] [CommRing k] [Nontrivial k]
    (J : Ideal (MvPolynomial (WithTop σ) k)) :
    (∃ (g : Polynomial k) (g_coord : WithTop σ → Polynomial k),
        IsInShapePosition (⊤ : WithTop σ) J g g_coord) ↔
      ∀ i : σ, ∃ (g : Polynomial k) (g_coord : Fin 2 → Polynomial k),
        IsInShapePosition (1 : Fin 2) (bivarElimIdeal J i) g g_coord := by
  constructor
  · rintro ⟨g, g_coord, hJ⟩ i
    have hBiv := (isInShapePosition_iff_forall_bivarElimIdeal J g g_coord hJ.coord_last).1 hJ i
    exact ⟨g, ![g_coord (WithTop.some i), Polynomial.X], hBiv⟩
  · intro hforall
    choose g_i fc_i h_i using hforall
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    let g := g_i i₀
    let g_coord : WithTop σ → Polynomial k := WithTop.recTopCoe Polynomial.X (fun i ↦ fc_i i 0)
    have hg_eq : ∀ i : σ, g_i i = g := fun i ↦ by
      have hdvd1 : g_i i ∣ g := by
        rw [← (h_i i).univarToMv_mem_iff_dvd, univarToMv_one_mem_bivarElimIdeal_iff,
          ← univarToMv_one_mem_bivarElimIdeal_iff (i := i₀), (h_i i₀).univarToMv_mem_iff_dvd]
      have hdvd2 : g ∣ g_i i := by
        rw [← (h_i i₀).univarToMv_mem_iff_dvd, univarToMv_one_mem_bivarElimIdeal_iff,
          ← univarToMv_one_mem_bivarElimIdeal_iff (i := i), (h_i i).univarToMv_mem_iff_dvd]
      exact eq_of_monic_of_dvd_of_dvd (h_i i).monic_poly (h_i i₀).monic_poly hdvd1 hdvd2
    refine ⟨g, g_coord, (isInShapePosition_iff_forall_bivarElimIdeal J g g_coord rfl).2 fun i ↦ ?_⟩
    have hfc_eq : ![g_coord (WithTop.some i), Polynomial.X] = fc_i i := by
      funext j
      fin_cases j
      · rfl
      · exact (h_i i).coord_last.symm
    rw [hfc_eq, ← hg_eq i]
    exact h_i i

/-- Combining Section 2.3 (`main.tex:132`) with Lemma 1 (`main.tex:134–141`): over a perfect
field `k` and algebraically closed extension `K / k`, a linear form `t` is injective on `V(I)`
if and only if every bivariate elimination ideal `(extendedIdeal I a).radical ∩ k[T, x_i]` is in
shape position with respect to `T`. -/
theorem injOn_linearFormEval_iff_forall_exists_isInShapePosition_bivarElimIdeal_radical
    [Fintype σ] [LinearOrder σ] [Nonempty σ] [Field k] [PerfectField k]
    [Field K] [Algebra k K] [IsAlgClosed K]
    (I : Ideal (MvPolynomial σ k)) [FiniteDimensional k (MvPolynomial σ k ⧸ I)]
    (hI : I ≠ ⊤) (a : σ → k) :
    Set.InjOn (linearFormEval K a) (zeroLocus K I) ↔
      ∀ i : σ, ∃ (g : Polynomial k) (g_coord : Fin 2 → Polynomial k),
        IsInShapePosition (1 : Fin 2) (bivarElimIdeal (extendedIdeal I a).radical i) g g_coord := by
  rw [injOn_linearFormEval_iff_exists_isInShapePosition_radical_extendedIdeal (K := K) I hI a]
  exact exists_isInShapePosition_iff_forall_exists_bivarElimIdeal (extendedIdeal I a).radical

end BivariateElimination

/-! ### 3. Shared Monomial Basis and Coinciding Multiplication Matrices (Sections 3 & 4.1) -/

section SharedMonomialBasis

variable {σ k : Type*}

/-- Canonical equivalence `WithTop σ ≃ Option σ` sending `⊤ ↦ none` and
`WithTop.some i ↦ Option.some i`. -/
def withTopEquivOption : WithTop σ ≃ Option σ where
  toFun := WithTop.recTopCoe none Option.some
  invFun := Option.elim' ⊤ WithTop.some
  left_inv u := by cases u using WithTop.recTopCoe <;> rfl
  right_inv u := by cases u <;> rfl

theorem withTopEquivOption_def :
    (withTopEquivOption : WithTop σ ≃ Option σ).toFun = WithTop.recTopCoe none Option.some := by
  rfl

@[simp, grind =]
theorem withTopEquivOption_top :
    (withTopEquivOption : WithTop σ ≃ Option σ) ⊤ = none := by
  rfl

@[simp, grind =]
theorem withTopEquivOption_some (i : σ) :
    (withTopEquivOption : WithTop σ ≃ Option σ) (WithTop.some i) = Option.some i := by
  rfl

@[simp, grind =]
theorem withTopEquivOption_symm_none :
    (withTopEquivOption : WithTop σ ≃ Option σ).symm none = ⊤ := by
  rfl

@[simp, grind =]
theorem withTopEquivOption_symm_some (i : σ) :
    (withTopEquivOption : WithTop σ ≃ Option σ).symm (Option.some i) = WithTop.some i := by
  rfl

private noncomputable def mapDomainWithTopEquiv :
    (WithTop σ →₀ ℕ) ≃+ (Option σ →₀ ℕ) where
  toFun d := d.mapDomain withTopEquivOption
  invFun d := d.mapDomain withTopEquivOption.symm
  left_inv d := by
    dsimp only
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  right_inv d := by
    dsimp only
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  map_add' _ _ := Finsupp.mapDomain_add

/-- Block-elimination monomial order on `WithTop σ` lifting `m : MonomialOrder σ` via
`MonomialOrder.optionLex`: compares the $T$-exponent (`⊤`) first, breaking ties on `WithTop.some`
coordinates via `m`. -/
noncomputable def extendedMonomialOrder (m : MonomialOrder σ) : MonomialOrder (WithTop σ) where
  syn := m.optionLex.syn
  toSyn := mapDomainWithTopEquiv.trans m.optionLex.toSyn
  toSyn_monotone a b hab := by
    apply m.optionLex.toSyn_monotone
    intro u
    rcases withTopEquivOption.surjective u with ⟨v, rfl⟩
    simp only [mapDomainWithTopEquiv, Equiv.coe_fn_mk,
      Finsupp.mapDomain_apply_of_injective withTopEquivOption.injective]
    exact hab v

private theorem extendedMonomialOrder_toSyn (m : MonomialOrder σ) (a : WithTop σ →₀ ℕ) :
    (extendedMonomialOrder m).toSyn a =
      m.optionLex.toSyn (a.mapDomain withTopEquivOption) := by
  rfl

private theorem mapDomainWithTop_none (a : WithTop σ →₀ ℕ) :
    (a.mapDomain (withTopEquivOption : WithTop σ → Option σ)) none = a ⊤ := by
  rw [← withTopEquivOption_top,
    Finsupp.mapDomain_apply_of_injective withTopEquivOption.injective]

private theorem mapDomainWithTop_some (a : WithTop σ →₀ ℕ) :
    (a.mapDomain (withTopEquivOption : WithTop σ → Option σ)).some =
      a.comapDomain WithTop.some WithTop.coe_injective.injOn := by
  ext i
  rw [Finsupp.some_apply, ← withTopEquivOption_some i,
    Finsupp.mapDomain_apply_of_injective withTopEquivOption.injective, Finsupp.comapDomain_apply]

/-- Weak comparison in `extendedMonomialOrder m` compares the `⊤`-exponent first and breaks ties
on `WithTop.some` coordinates via `m`. -/
theorem extendedMonomialOrder_le_iff {m : MonomialOrder σ} {a b : WithTop σ →₀ ℕ} :
    a ≼[extendedMonomialOrder m] b ↔
      a ⊤ < b ⊤ ∨
        a ⊤ = b ⊤ ∧
          a.comapDomain WithTop.some WithTop.coe_injective.injOn ≼[m]
            b.comapDomain WithTop.some WithTop.coe_injective.injOn := by
  rw [extendedMonomialOrder_toSyn, extendedMonomialOrder_toSyn]
  change (a.mapDomain withTopEquivOption) ≼[m.optionLex] (b.mapDomain withTopEquivOption) ↔ _
  rw [optionLex_le_iff, mapDomainWithTop_none, mapDomainWithTop_none,
    mapDomainWithTop_some, mapDomainWithTop_some]

/-- Strict comparison in `extendedMonomialOrder m` compares the `⊤`-exponent first and breaks ties
on `WithTop.some` coordinates via `m`. -/
theorem extendedMonomialOrder_lt_iff {m : MonomialOrder σ} {a b : WithTop σ →₀ ℕ} :
    a ≺[extendedMonomialOrder m] b ↔
      a ⊤ < b ⊤ ∨
        a ⊤ = b ⊤ ∧
          a.comapDomain WithTop.some WithTop.coe_injective.injOn ≺[m]
            b.comapDomain WithTop.some WithTop.coe_injective.injOn := by
  rw [extendedMonomialOrder_toSyn, extendedMonomialOrder_toSyn]
  change (a.mapDomain withTopEquivOption) ≺[m.optionLex] (b.mapDomain withTopEquivOption) ↔ _
  rw [optionLex_lt_iff, mapDomainWithTop_none, mapDomainWithTop_none,
    mapDomainWithTop_some, mapDomainWithTop_some]

private theorem comapDomain_mapDomain_some (a : σ →₀ ℕ) :
    (a.mapDomain (WithTop.some : σ → WithTop σ)).comapDomain WithTop.some
      WithTop.coe_injective.injOn = a := by
  ext i
  rw [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective WithTop.coe_injective]

private theorem mapDomain_some_apply_top (a : σ →₀ ℕ) :
    (a.mapDomain (WithTop.some : σ → WithTop σ)) ⊤ = 0 := by
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨i, hi⟩
  exact WithTop.coe_ne_top hi

@[simp]
theorem mapDomain_some_extendedMonomialOrder_le_iff {m : MonomialOrder σ} {a b : σ →₀ ℕ} :
    a.mapDomain WithTop.some ≼[extendedMonomialOrder m] b.mapDomain WithTop.some ↔ a ≼[m] b := by
  rw [extendedMonomialOrder_le_iff, mapDomain_some_apply_top, mapDomain_some_apply_top,
    comapDomain_mapDomain_some, comapDomain_mapDomain_some]
  simp

@[simp]
theorem mapDomain_some_extendedMonomialOrder_lt_iff {m : MonomialOrder σ} {a b : σ →₀ ℕ} :
    a.mapDomain WithTop.some ≺[extendedMonomialOrder m] b.mapDomain WithTop.some ↔ a ≺[m] b := by
  rw [extendedMonomialOrder_lt_iff, mapDomain_some_apply_top, mapDomain_some_apply_top,
    comapDomain_mapDomain_some, comapDomain_mapDomain_some]
  simp

@[simp]
theorem degree_extendedMonomialOrder_includeVars [CommSemiring k] (m : MonomialOrder σ)
    (p : MvPolynomial σ k) :
    (extendedMonomialOrder m).degree (includeVars p) = (m.degree p).mapDomain WithTop.some := by
  rw [includeVars_def]
  exact degree_rename (m := extendedMonomialOrder m) (m' := m)
    (fun _ _ ↦ mapDomain_some_extendedMonomialOrder_le_iff.symm) p

/-- Under `extendedMonomialOrder m`, the leading monomial of the extension generator
$T - t = X_\top - \mathrm{includeVars}(t)$ is `Finsupp.single ⊤ 1` ($T$). -/
theorem degree_extendedMonomialOrder_top_sub_includeVars [CommRing k] [Nontrivial k]
    [Fintype σ] (m : MonomialOrder σ) (a : σ → k) :
    (extendedMonomialOrder m).degree (X (⊤ : WithTop σ) - includeVars (linearFormPoly a)) =
      Finsupp.single ⊤ 1 := by
  have hdegX : (extendedMonomialOrder m).degree (X (⊤ : WithTop σ) : MvPolynomial (WithTop σ) k) =
      Finsupp.single ⊤ 1 :=
    (extendedMonomialOrder m).degree_X
  rcases eq_or_ne (includeVars (linearFormPoly a)) 0 with h0 | hne
  · rw [h0, sub_zero, hdegX]
  · have hlt : (extendedMonomialOrder m).degree (includeVars (linearFormPoly a)) ≺[
        extendedMonomialOrder m]
        (extendedMonomialOrder m).degree (X (⊤ : WithTop σ) : MvPolynomial (WithTop σ) k) := by
      rw [hdegX, degree_extendedMonomialOrder_includeVars, extendedMonomialOrder_lt_iff,
        mapDomain_some_apply_top, Finsupp.single_eq_same]
      exact Or.inl Nat.zero_lt_one
    rw [(extendedMonomialOrder m).degree_sub_of_lt hlt, hdegX]

private theorem exists_includeVars_eq_of_forall_top_eq_zero [CommSemiring k]
    {P : MvPolynomial (WithTop σ) k} (hP : ∀ d ∈ P.support, d ⊤ = 0) :
    ∃ p : MvPolynomial σ k, includeVars p = P := by
  classical
  refine ⟨∑ d ∈ P.support,
    monomial (d.comapDomain WithTop.some WithTop.coe_injective.injOn) (P.coeff d), ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [includeVars_monomial]
  refine congrArg (fun e ↦ monomial e (P.coeff d)) ?_
  ext u
  cases u using WithTop.recTopCoe with
  | top =>
    rw [mapDomain_some_apply_top, hP d hd]
  | coe i =>
    rw [Finsupp.mapDomain_apply_of_injective WithTop.coe_injective, Finsupp.comapDomain_apply]

private theorem top_eq_zero_of_degree_top_eq_zero [CommSemiring k] (m : MonomialOrder σ)
    {P : MvPolynomial (WithTop σ) k}
    (hdeg : (extendedMonomialOrder m).degree P ⊤ = 0) :
    ∀ d ∈ P.support, d ⊤ = 0 := by
  intro d hd
  have hle := (extendedMonomialOrder m).le_degree hd
  rw [extendedMonomialOrder_le_iff, hdeg] at hle
  rcases hle with hlt | ⟨heq, -⟩
  · exact False.elim (Nat.not_lt_zero _ hlt)
  · exact heq

/-- **Shared standard monomials (`main.tex:208, 224–227`)**: under `extendedMonomialOrder m`, an
exponent `w : WithTop σ →₀ ℕ` is a standard monomial of `extendedIdeal I a` if and only if
`w ⊤ = 0` and its restriction to `σ` is a standard monomial of `I` under `m`. -/
theorem mem_standardMonomials_extendedIdeal_iff [Field k] [Fintype σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (a : σ → k)
    {w : WithTop σ →₀ ℕ} :
    w ∈ (extendedMonomialOrder m).standardMonomials (extendedIdeal I a) ↔
      w ⊤ = 0 ∧
        w.comapDomain WithTop.some WithTop.coe_injective.injOn ∈ m.standardMonomials I := by
  constructor
  · intro hw
    rw [mem_standardMonomials_iff] at hw
    have hw_top : w ⊤ = 0 := by
      let P₀ : MvPolynomial (WithTop σ) k := X (⊤ : WithTop σ) - includeVars (linearFormPoly a)
      have hP₀_mem : P₀ ∈ extendedIdeal I a :=
        Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
      have hdegP₀ := degree_extendedMonomialOrder_top_sub_includeVars (k := k) m a
      have hP₀_ne : P₀ ≠ 0 := by
        intro h0
        have h0' : (X (⊤ : WithTop σ) - includeVars (linearFormPoly a) :
            MvPolynomial (WithTop σ) k) = 0 := h0
        have h1 : (Finsupp.single (⊤ : WithTop σ) 1 : WithTop σ →₀ ℕ) = 0 := by
          rw [← hdegP₀, h0', degree_zero]
        have := congrArg (fun f : WithTop σ →₀ ℕ ↦ f ⊤) h1
        simp at this
      have hnot := hw P₀ hP₀_mem hP₀_ne
      change ¬ (extendedMonomialOrder m).degree P₀ ≤ w at hnot
      rw [hdegP₀] at hnot
      by_contra hne
      apply hnot
      intro u
      cases u using WithTop.recTopCoe with
      | top => simp; omega
      | coe i => simp
    refine ⟨hw_top, ?_⟩
    rw [mem_standardMonomials_iff]
    intro p hp hp0 hdeg
    have hP_mem : includeVars p ∈ extendedIdeal I a :=
      (includeVars_mem_extendedIdeal_iff I a p).2 hp
    have hP_ne : includeVars p ≠ 0 := by rwa [ne_eq, includeVars_eq_zero_iff]
    refine hw (includeVars p) hP_mem hP_ne ?_
    rw [degree_extendedMonomialOrder_includeVars]
    intro u
    cases u using WithTop.recTopCoe with
    | top => rw [mapDomain_some_apply_top, hw_top]
    | coe i =>
      rw [Finsupp.mapDomain_apply_of_injective WithTop.coe_injective]
      exact hdeg i
  · rintro ⟨hw_top, hres⟩
    rw [mem_standardMonomials_iff] at hres ⊢
    intro P hP hP0 hdeg
    have hdeg_top : (extendedMonomialOrder m).degree P ⊤ = 0 := by
      have h0 := hdeg ⊤
      rw [hw_top] at h0
      exact Nat.eq_zero_of_le_zero h0
    obtain ⟨p, rfl⟩ := exists_includeVars_eq_of_forall_top_eq_zero
      (top_eq_zero_of_degree_top_eq_zero m hdeg_top)
    have hp_mem : p ∈ I := (includeVars_mem_extendedIdeal_iff I a p).1 hP
    have hp_ne : p ≠ 0 := fun h0 ↦ hP0 (by simp [h0])
    refine hres p hp_mem hp_ne ?_
    intro i
    have hi := hdeg (WithTop.some i)
    rw [degree_extendedMonomialOrder_includeVars,
      Finsupp.mapDomain_apply_of_injective WithTop.coe_injective] at hi
    simpa [Finsupp.comapDomain_apply] using hi

/-- Characterization of `(extendedMonomialOrder m).standardMonomials (extendedIdeal I a)` as the
image of `m.standardMonomials I` under `Finsupp.mapDomain WithTop.some`. -/
theorem standardMonomials_extendedIdeal_eq [Field k] [Fintype σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (a : σ → k) :
    (extendedMonomialOrder m).standardMonomials (extendedIdeal I a) =
      (fun c : σ →₀ ℕ ↦ c.mapDomain WithTop.some) '' m.standardMonomials I := by
  ext w
  rw [mem_standardMonomials_extendedIdeal_iff, Set.mem_image]
  constructor
  · rintro ⟨hw_top, hw_res⟩
    refine ⟨w.comapDomain WithTop.some WithTop.coe_injective.injOn, hw_res, ?_⟩
    ext u
    cases u using WithTop.recTopCoe with
    | top => rw [mapDomain_some_apply_top, hw_top]
    | coe i =>
      rw [Finsupp.mapDomain_apply_of_injective WithTop.coe_injective, Finsupp.comapDomain_apply]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨mapDomain_some_apply_top c, ?_⟩
    rwa [comapDomain_mapDomain_some]

/-- Canonical bijection between the standard monomial basis $\mathcal{B}$ of `k[x_\sigma]/I` and
the standard monomial basis of `k[T, x_\sigma]/I_T` (`arXiv:2607.06397v2`, lines 208, 224–227). -/
noncomputable def standardMonomialsEquivExtended [Field k] [Fintype σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (a : σ → k) :
    m.standardMonomials I ≃
      (extendedMonomialOrder m).standardMonomials (extendedIdeal I a) where
  toFun c := ⟨c.1.mapDomain WithTop.some,
    (standardMonomials_extendedIdeal_eq m I a).symm ▸ ⟨c.1, c.2, rfl⟩⟩
  invFun w := ⟨w.1.comapDomain WithTop.some WithTop.coe_injective.injOn,
    ((mem_standardMonomials_extendedIdeal_iff m I a).1 w.2).2⟩
  left_inv c := Subtype.ext (comapDomain_mapDomain_some c.1)
  right_inv w := Subtype.ext <| Finsupp.ext fun u ↦ by
    dsimp
    have hw_top := ((mem_standardMonomials_extendedIdeal_iff m I a).1 w.2).1
    cases u using WithTop.recTopCoe with
    | top => rw [mapDomain_some_apply_top, hw_top]
    | coe i =>
      rw [Finsupp.mapDomain_apply_of_injective WithTop.coe_injective, Finsupp.comapDomain_apply]

@[simp, grind =]
theorem coe_standardMonomialsEquivExtended_apply [Field k] [Fintype σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (a : σ → k)
    (c : m.standardMonomials I) :
    (standardMonomialsEquivExtended m I a c : WithTop σ →₀ ℕ) = c.1.mapDomain WithTop.some := by
  rfl

@[simp, grind =]
theorem coe_standardMonomialsEquivExtended_symm_apply [Field k] [Fintype σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (a : σ → k)
    (w : (extendedMonomialOrder m).standardMonomials (extendedIdeal I a)) :
    ((standardMonomialsEquivExtended m I a).symm w : σ →₀ ℕ) =
      w.1.comapDomain WithTop.some WithTop.coe_injective.injOn := by
  rfl

private theorem includeVars_mem_restrictSupport_extended [Field k] [Fintype σ]
    {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)} {a : σ → k} {r : MvPolynomial σ k}
    (hr : r ∈ restrictSupport k (m.standardMonomials I)) :
    includeVars r ∈
      restrictSupport k ((extendedMonomialOrder m).standardMonomials (extendedIdeal I a)) := by
  classical
  rw [mem_restrictSupport_iff] at hr ⊢
  intro d hd
  have hsub : (includeVars r).support ⊆ r.support.image (Finsupp.mapDomain WithTop.some) := by
    rw [includeVars_def]
    exact (support_rename_of_injective WithTop.coe_injective).subset
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (hsub hd)
  rw [standardMonomials_extendedIdeal_eq]
  exact ⟨c, hr hc, rfl⟩

/-- The canonical normal form of any `P : MvPolynomial (WithTop σ) k` modulo `extendedIdeal I a`
equals `includeVars (quotientNormalForm m I (contractExtended a P))`. -/
theorem quotientNormalForm_extendedIdeal_eq [Field k] [Fintype σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (a : σ → k)
    (P : MvPolynomial (WithTop σ) k) :
    quotientNormalForm (extendedMonomialOrder m) (extendedIdeal I a) P =
      includeVars (quotientNormalForm m I (contractExtended a P)) := by
  refine quotientNormalForm_eq_iff.2
    ⟨includeVars_mem_restrictSupport_extended (quotientNormalForm_mem_restrictSupport _), ?_⟩
  have h1 := sub_includeVars_contractExtended_mem_extendedIdeal I a P
  have h2 : includeVars (contractExtended a P) -
      includeVars (quotientNormalForm m I (contractExtended a P)) ∈ extendedIdeal I a := by
    rw [← map_sub, includeVars_mem_extendedIdeal_iff]
    exact sub_quotientNormalForm_mem _
  simpa using (extendedIdeal I a).add_mem h1 h2

/-- The coordinate representation vector of `P` modulo `extendedIdeal I a` coincides under
`standardMonomialsEquivExtended` with the coordinate representation vector of
`contractExtended a P` modulo `I`. -/
theorem quotientReprVec_extendedIdeal_eq [Field k] [Fintype σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (a : σ → k)
    (P : MvPolynomial (WithTop σ) k) (w : m.standardMonomials I) :
    quotientReprVec (extendedMonomialOrder m) (extendedIdeal I a) P
        (standardMonomialsEquivExtended m I a w) =
      quotientReprVec m I (contractExtended a P) w := by
  rw [quotientReprVec_apply, quotientReprVec_apply, quotientNormalForm_extendedIdeal_eq,
    coe_standardMonomialsEquivExtended_apply, includeVars_def]
  exact coeff_rename_mapDomain (R := k) WithTop.some WithTop.coe_injective
    (quotientNormalForm m I (contractExtended a P)) w.1

/-- **Coincidence of multiplication matrices for $x_1, \dots, x_n$ (`main.tex:208`)**:
for every $i \in \sigma$, the multiplication matrix $M_{x_i}$ on $k[T, x_\sigma]/I_T$ coincides
entrywise with the multiplication matrix $M_{x_i}$ on $k[x_\sigma]/I$ under the shared standard
monomial basis `standardMonomialsEquivExtended m I a`. -/
theorem varMulMatrix_extendedIdeal_some [Field k] [Fintype σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (a : σ → k)
    [Fintype (m.standardMonomials I)]
    [DecidableEq (m.standardMonomials I)]
    [Fintype ((extendedMonomialOrder m).standardMonomials (extendedIdeal I a))]
    [DecidableEq ((extendedMonomialOrder m).standardMonomials (extendedIdeal I a))]
    (i : σ) (w w_j : m.standardMonomials I) :
    varMulMatrix (extendedMonomialOrder m) (extendedIdeal I a) (WithTop.some i)
        (standardMonomialsEquivExtended m I a w) (standardMonomialsEquivExtended m I a w_j) =
      varMulMatrix m I i w w_j := by
  rw [varMulMatrix_def, quotientMulMatrix_apply, quotientReprVec_extendedIdeal_eq,
    coe_standardMonomialsEquivExtended_apply, map_mul, contractExtended_X_some,
    ← includeVars_monomial, contractExtended_includeVars, varMulMatrix_def,
    quotientMulMatrix_apply]

/-- **Multiplication matrix of $T$ (`main.tex:208`)**: the multiplication matrix of the new
indeterminate $T$ (`⊤ : WithTop σ`) on $k[T, x_\sigma]/I_T$ coincides entrywise with
`linearFormMulMatrix m I a` ($M_T = \sum_i a_i M_{x_i}$) on $k[x_\sigma]/I$ under the shared
standard monomial basis `standardMonomialsEquivExtended m I a`. -/
theorem varMulMatrix_extendedIdeal_top [Field k] [Fintype σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (a : σ → k)
    [Fintype (m.standardMonomials I)]
    [DecidableEq (m.standardMonomials I)]
    [Fintype ((extendedMonomialOrder m).standardMonomials (extendedIdeal I a))]
    [DecidableEq ((extendedMonomialOrder m).standardMonomials (extendedIdeal I a))]
    (w w_j : m.standardMonomials I) :
    varMulMatrix (extendedMonomialOrder m) (extendedIdeal I a) (⊤ : WithTop σ)
        (standardMonomialsEquivExtended m I a w) (standardMonomialsEquivExtended m I a w_j) =
      linearFormMulMatrix m I a w w_j := by
  rw [varMulMatrix_def, quotientMulMatrix_apply, quotientReprVec_extendedIdeal_eq,
    coe_standardMonomialsEquivExtended_apply, map_mul, contractExtended_X_top,
    ← includeVars_monomial, contractExtended_includeVars, linearFormMulMatrix_apply,
    linearFormPoly_def]

end SharedMonomialBasis

end Papers.arxiv_2607_06397
