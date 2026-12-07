module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ton That Quoc Tan, "Independence
   Polynomials of graphs and degree of $h$-polynomials of edge ideals", arXiv:2602.12169v2,
   https://arxiv.org/abs/2602.12169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12169.Defs
public import Mathlib.Algebra.Polynomial.Derivative

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Hilbert Series, $h$-Polynomial Bounds, and Characteristic Criterion (`arXiv:2602.12169v2`)

Formalizes the Herzog–Hibi Hilbert series formula for edge rings and Section 2's derivative
characterization of $\deg h_{R/I(G)}(t) = \alpha(G)$.

## Source correspondence

`h-polynomialV5.tex:241-304`:
- Herzog–Hibi formula (`L241`, `\cite[Proposition 6.2.1]{Herzog2}`):
  `edgeRingHilbertSeries_eq_sum_indepFinsets`, `edgeRingHilbertSeries_mul_one_sub_X_pow`.
- Degree bound and non-positivity of $a$-invariant (`L244-247`): `eval_one_hPoly_ne_zero`,
  `natDegree_hPoly_le_indepNum`, `aInvariant_nonpos`.
- `Lemma \ref{Lemmamain}` (`L252-288`): `hPoly_eq_sum_hasseDeriv`,
  `edgeRingHilbertSeries_mul_one_sub_X_pow_eq_hasseDeriv`.
- `Theorem \ref{chacracteristic}` (`L290-303`): `natDegree_hPoly_eq_indepNum_iff`,
  `natDegree_hPoly_lt_indepNum_iff`, `aInvariant_eq_zero_iff`,
  `natDegree_hPoly_eq_indepNum_sub_min`.
-/

public section

namespace Papers.arxiv_2602_12169

open SimpleGraph

/-! ### Graded Dimension and Herzog–Hibi Hilbert Series Formula -/

section HilbertSeriesFormula

/-- The formal power series `(1 - t)⁻¹ = ∑_{n ≥ 0} t^n` in `PowerSeries ℤ`. -/
def invOneSubX : PowerSeries ℤ :=
  PowerSeries.mk fun _ ↦ 1

/-- Definitional expansion of `invOneSubX`. -/
lemma invOneSubX_def : invOneSubX = PowerSeries.mk fun _ ↦ 1 := by rfl

/-- The coefficient of `t^n` in `invOneSubX` is `1`. -/
@[simp]
lemma coeff_invOneSubX (n : ℕ) : PowerSeries.coeff n invOneSubX = 1 :=
  PowerSeries.coeff_mk n _

/-- `invOneSubX` is the multiplicative inverse of `1 - PowerSeries.X` in `PowerSeries ℤ`. -/
theorem invOneSubX_mul_one_sub_X : invOneSubX * (1 - PowerSeries.X) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul]
  cases n with
  | zero =>
    have h0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    rw [h0, Finset.sum_singleton]
    simp [coeff_invOneSubX]
  | succ m =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
    have hcoeff : ∀ p : ℕ × ℕ, p ∈ Finset.antidiagonal (m + 1) →
        PowerSeries.coeff p.1 invOneSubX * PowerSeries.coeff p.2 (1 - PowerSeries.X) =
          if p.2 = 0 then 1 else if p.2 = 1 then (-1 : ℤ) else 0 := by
      intro p _
      rw [coeff_invOneSubX, one_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
      rcases p with ⟨a, b⟩
      rcases b with _ | _ | b <;> simp
    rw [Finset.sum_congr rfl hcoeff]
    have h0 : (m + 1, 0) ∈ Finset.antidiagonal (m + 1) := by simp
    have h1 : (m, 1) ∈ Finset.antidiagonal (m + 1) := by simp
    have hne : (m + 1, 0) ≠ (m, 1) := by simp
    rw [Finset.sum_eq_add (m + 1, 0) (m, 1) hne]
    · simp
    · intro p hp ⟨hne1, hne2⟩
      rcases p with ⟨a, b⟩
      rcases b with _ | _ | b
      · exfalso; apply hne1; ext <;> simp_all
      · exfalso; apply hne2; ext <;> simp_all
      · simp
    · intro hnot; exact absurd h0 hnot
    · intro hnot; exact absurd h1 hnot

private lemma coeff_X_mul_invOneSubX (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * invOneSubX) = if 1 ≤ n then 1 else 0 := by
  rw [PowerSeries.coeff_mul]
  cases n with
  | zero =>
    have h0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    rw [h0]
    simp
  | succ m =>
    rw [ite_eq_left (by omega : 1 ≤ m + 1)]
    have h1 : (1, m) ∈ Finset.antidiagonal (m + 1) := by simp [add_comm]
    rw [Finset.sum_eq_single_of_mem (1, m) h1]
    · simp [coeff_invOneSubX]
    · intro p hp hne
      rcases p with ⟨a, b⟩
      by_cases ha : a = 1
      · exfalso; apply hne; ext
        · exact ha
        · simp only [Finset.mem_antidiagonal] at hp; omega
      · simp [PowerSeries.coeff_X, ha]

private lemma finite_finsupp_degree_eq {V : Type*} [Finite V] (d : ℕ) :
    Finite {m : V →₀ ℕ // Finsupp.degree m = d} := by
  let : Fintype V := Fintype.ofFinite V
  refine Finite.of_injective
    (fun m : {m : V →₀ ℕ // Finsupp.degree m = d} ↦ (fun v : V ↦ (⟨m.1 v, ?_⟩ : Fin (d + 1))))
    (fun m₁ m₂ h ↦ Subtype.ext (Finsupp.ext fun v ↦ congrArg Fin.val (congrFun h v)))
  have hle : m.1 v ≤ Finsupp.degree m.1 := by
    by_cases hv : v ∈ m.1.support
    · exact Finset.single_le_sum (f := fun x ↦ m.1 x) (fun _ _ ↦ Nat.zero_le _) hv
    · rw [Finsupp.notMem_support_iff.mp hv]
      exact Nat.zero_le _
  exact Nat.lt_succ_of_le (hle.trans_eq m.2)

private lemma finite_indepDegMonomial {V : Type*} [Finite V] (G : SimpleGraph V) (d : ℕ) :
    Finite {m : V →₀ ℕ // G.IsIndepSet (m.support : Set V) ∧ Finsupp.degree m = d} := by
  have : Finite {m : V →₀ ℕ // Finsupp.degree m = d} := finite_finsupp_degree_eq d
  refine Finite.of_injective
    (fun m ↦ (⟨m.1, m.2.2⟩ : {m : V →₀ ℕ // Finsupp.degree m = d})) ?_
  rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h
  simp only [Subtype.mk.injEq] at h ⊢
  exact h

private lemma finite_support_deg_eq {V : Type*} [Finite V] (σ : Finset V) (d : ℕ) :
    Finite {m : V →₀ ℕ // m.support = σ ∧ Finsupp.degree m = d} := by
  have : Finite {m : V →₀ ℕ // Finsupp.degree m = d} := finite_finsupp_degree_eq d
  refine Finite.of_injective
    (fun m ↦ (⟨m.1, m.2.2⟩ : {m : V →₀ ℕ // Finsupp.degree m = d})) ?_
  rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h
  simp only [Subtype.mk.injEq] at h ⊢
  exact h

private lemma monomial_mem_edgeRingPiece {V : Type*} (k : Type*) [Field k] (G : SimpleGraph V)
    {m : V →₀ ℕ} {d : ℕ} (hm : Finsupp.degree m = d) :
    G.edgeRingMk k (MvPolynomial.monomial m 1) ∈ edgeRingPiece V k G d := by
  rw [edgeRingPiece_def, SimpleGraph.edgeRingMk_def]
  refine TauCeti.GradedAlgebra.mk_mem_quotientPiece
    (MvPolynomial.homogeneousSubmodule V k) (G.edgeIdeal k) ?_
  rw [MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.isHomogeneous_monomial 1 hm

private lemma finrank_edgeRingPiece_eq {V : Type*} [Finite V] (k : Type*) [Field k]
    (G : SimpleGraph V) (d : ℕ) :
    Module.finrank k (edgeRingPiece V k G d) =
      Nat.card {m : V →₀ ℕ // G.IsIndepSet (m.support : Set V) ∧ Finsupp.degree m = d} := by
  classical
  let e : G.EdgeRing k ≃ₐ[k] G.indepComplex.StanleyReisnerRing k :=
    G.edgeRingAlgEquivStanleyReisnerRing k
  let eSR :
      G.indepComplex.StanleyReisnerRing k ≃ₐ[k] MvPolynomial.StanleyReisnerRing k G.indepLowerSet :=
    Ideal.quotientEquivAlgOfEq k
      (congrArg (MvPolynomial.stanleyReisnerIdeal k) G.faceIdeal_indepComplex)
  let eTot : G.EdgeRing k ≃ₗ[k] MvPolynomial.StanleyReisnerRing k G.indepLowerSet :=
    (e.trans eSR).toLinearEquiv
  let b := MvPolynomial.stanleyReisnerMonomialBasis k G.indepLowerSet
  let ι := {m : V →₀ ℕ // G.IsIndepSet (m.support : Set V) ∧ Finsupp.degree m = d}
  let v : ι → edgeRingPiece V k G d :=
    fun m ↦ ⟨G.edgeRingMk k (MvPolynomial.monomial m.1 1), monomial_mem_edgeRingPiece k G m.2.2⟩
  have hv_apply : ∀ m : ι, eTot (v m).1 = b ⟨m.1, G.mem_indepLowerSet_iff.mpr m.2.1⟩ := by
    intro m
    simp only [eTot, e, eSR, AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply, v]
    rw [SimpleGraph.edgeRingAlgEquivStanleyReisnerRing_mk,
      MvPolynomial.stanleyReisnerMonomialBasis_apply,
      MvPolynomial.stanleyReisnerMk_def, MvPolynomial.stanleyReisnerMk_def,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.quotientEquivAlgOfEq_mk]
  have hv_linIndep : LinearIndependent k v := by
    have hcomp : LinearIndependent k (fun m : ι ↦ b ⟨m.1, G.mem_indepLowerSet_iff.mpr m.2.1⟩) :=
      b.linearIndependent.comp
        (fun m : ι ↦ (⟨m.1, G.mem_indepLowerSet_iff.mpr m.2.1⟩ :
          {m : V →₀ ℕ // (m.support : Set V) ∈ G.indepLowerSet}))
        (by
          intro m₁ m₂ h
          dsimp only at h
          exact Subtype.ext (Subtype.mk.inj h))
    have hcongr :
        (fun m : ι ↦ b ⟨m.1, G.mem_indepLowerSet_iff.mpr m.2.1⟩) =
          (eTot.toLinearMap.comp (edgeRingPiece V k G d).subtype) ∘ v := by
      ext m
      exact (hv_apply m).symm
    rw [hcongr] at hcomp
    exact LinearIndependent.of_comp _ hcomp
  have hv_span : ⊤ ≤ Submodule.span k (Set.range v) := by
    intro x _
    rcases x with ⟨x, hx⟩
    rw [edgeRingPiece_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hx_piece : G.edgeRingMk k p ∈ edgeRingPiece V k G d := by
      rw [edgeRingPiece_def, SimpleGraph.edgeRingMk_def]
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hp
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    have hext : eTot (G.edgeRingMk k p) =
        MvPolynomial.stanleyReisnerMk k G.indepLowerSet p := by
      simp only [eTot, e, eSR, AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply]
      rw [SimpleGraph.edgeRingAlgEquivStanleyReisnerRing_mk, MvPolynomial.stanleyReisnerMk_def,
        MvPolynomial.stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.quotientEquivAlgOfEq_mk]
    let s : Finset {m : V →₀ ℕ // (m.support : Set V) ∈ G.indepLowerSet} :=
      p.support.subtype fun m ↦ (m.support : Set V) ∈ G.indepLowerSet
    have hsum : eTot (G.edgeRingMk k p) = ∑ m ∈ s, p.coeff m.1 • b m := by
      have htot := (b.linearCombination_repr (eTot (G.edgeRingMk k p))).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at htot
      rw [htot]
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun m _ ↦ ?_)
      · intro m hm
        rw [Finsupp.mem_support_iff, hext,
          MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply] at hm
        exact Finset.mem_subtype.mpr (Finsupp.mem_support_iff.mpr hm)
      · intro m hm
        rw [Finset.mem_sdiff, Finsupp.mem_support_iff, not_not, hext,
          MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply] at hm
        rw [hm.2, zero_smul]
      · rw [hext, MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply]
    have hsum2 : eTot (G.edgeRingMk k p) =
        ∑ m ∈ s.attach, p.coeff m.1.1 • b m.1 := by
      rw [hsum, Finset.sum_attach s (fun m ↦ p.coeff m.1 • b m)]
    have hmem : ∀ m ∈ s.attach,
        p.coeff m.1.1 • G.edgeRingMk k (MvPolynomial.monomial m.1.1 1) ∈
          Submodule.span k (Set.range (fun i : ι ↦ (v i).1)) := by
      intro m _
      have hm_supp : m.1.1 ∈ p.support := Finset.mem_subtype.mp m.2
      have hm_deg : Finsupp.degree m.1.1 = d := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hm_supp (hp.coeff_eq_zero hne)
      let i : ι := ⟨m.1.1, G.mem_indepLowerSet_iff.mp m.1.2, hm_deg⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hlift : G.edgeRingMk k p =
        ∑ m ∈ s.attach, p.coeff m.1.1 • G.edgeRingMk k (MvPolynomial.monomial m.1.1 1) := by
      apply eTot.injective
      rw [hsum2, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul]
      congr 1
      simp only [eTot, e, eSR, AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply]
      rw [SimpleGraph.edgeRingAlgEquivStanleyReisnerRing_mk,
        MvPolynomial.stanleyReisnerMonomialBasis_apply, MvPolynomial.stanleyReisnerMk_def,
        MvPolynomial.stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.quotientEquivAlgOfEq_mk]
    have hin : G.edgeRingMk k p ∈ Submodule.span k (Set.range (fun i : ι ↦ (v i).1)) := by
      rw [hlift]
      exact Submodule.sum_mem _ fun m hm ↦ hmem m hm
    have himg : Submodule.span k (Set.range (fun i : ι ↦ (v i).1)) =
        (Submodule.span k (Set.range v)).map (edgeRingPiece V k G d).subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [himg, Submodule.mem_map] at hin
    obtain ⟨y, hy, hy_eq⟩ := hin
    have hy' : y = ⟨G.edgeRingMk k p, hx_piece⟩ := Subtype.ext hy_eq
    have hfin_eq : (⟨Ideal.Quotient.mk (G.edgeIdeal k) p, by
        rw [edgeRingPiece_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
        exact ⟨p, by rw [MvPolynomial.mem_homogeneousSubmodule]; exact hp, rfl⟩⟩ :
        edgeRingPiece V k G d) = ⟨G.edgeRingMk k p, hx_piece⟩ := by
      apply Subtype.ext
      dsimp only
      rw [SimpleGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
    rw [hfin_eq, ← hy']
    exact hy
  let bPiece : Module.Basis ι k (edgeRingPiece V k G d) :=
    Module.Basis.mk hv_linIndep hv_span
  have : Finite ι := finite_indepDegMonomial G d
  exact Module.finrank_eq_nat_card_basis bPiece

private noncomputable def insertSupportEquiv {V : Type*} [DecidableEq V] {v : V} {σ : Finset V}
    (hv : v ∉ σ) (d : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ a b, (a, b) ∈ S ↔ a + b = d ∧ 1 ≤ a) :
    {m : V →₀ ℕ // m.support = insert v σ ∧ Finsupp.degree m = d} ≃
      Σ p : S, {m : V →₀ ℕ // m.support = σ ∧ Finsupp.degree m = p.1.2} where
  toFun m :=
    ⟨⟨(m.1 v, Finsupp.degree (m.1.erase v)), (hS _ _).mpr ⟨by
      have hadd : m.1.erase v + Finsupp.single v (m.1 v) = m.1 := by
        ext x
        by_cases hx : x = v
        · subst hx; simp
        · simp [hx]
      have hd := m.2.2
      rw [← hadd, map_add, Finsupp.degree_single] at hd
      omega, by
      have hvmem : v ∈ m.1.support := by rw [m.2.1]; exact Finset.mem_insert_self v σ
      exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvmem))⟩⟩,
    ⟨m.1.erase v, by rw [Finsupp.support_erase, m.2.1, Finset.erase_insert hv], rfl⟩⟩
  invFun := fun ⟨⟨⟨a, b⟩, hp⟩, ⟨m', hm'_supp, hm'_deg⟩⟩ ↦
    ⟨m' + Finsupp.single v a, by
      have hvnot : v ∉ m'.support := by rw [hm'_supp]; exact hv
      have hm'0 : m' v = 0 := Finsupp.notMem_support_iff.mp hvnot
      have ha0 : a ≠ 0 := by have := ((hS a b).mp hp).2; omega
      ext x
      by_cases hx : x = v
      · subst hx; simp [Finsupp.mem_support_iff, hm'0, ha0]
      · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hx,
          add_zero, Finset.mem_insert, ← Finsupp.mem_support_iff, hm'_supp]
        exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hx⟩, by
      dsimp only at hm'_deg
      have hanti : a + b = d := ((hS a b).mp hp).1
      simp only [map_add, Finsupp.degree_single]
      rw [hm'_deg, add_comm]
      exact hanti⟩
  left_inv m := by
    apply Subtype.ext
    ext x
    by_cases hx : x = v
    · subst hx; simp
    · simp [hx]
  right_inv := fun ⟨⟨⟨a, b⟩, hp⟩, ⟨m', hm'_supp, hm'_deg⟩⟩ ↦ by
    dsimp only at hm'_deg ⊢
    have hvnot : v ∉ m'.support := by rw [hm'_supp]; exact hv
    have hm'0 : m' v = 0 := Finsupp.notMem_support_iff.mp hvnot
    have hm_eq : (m' + Finsupp.single v a).erase v = m' := by
      ext x
      by_cases hx : x = v
      · subst hx; simp [hm'0]
      · simp [hx]
    have hm_val : (m' + Finsupp.single v a) v = a := by simp [hm'0]
    refine Sigma.ext (Subtype.ext (Prod.ext hm_val ?_)) ?_
    · dsimp only
      rw [hm_eq]
      exact hm'_deg
    · refine (Subtype.heq_iff_coe_eq fun _ ↦ ?_).mpr hm_eq
      dsimp only
      rw [hm_eq, hm'_deg]

private lemma natCard_support_deg_eq_coeff {V : Type*} [Finite V]
    (σ : Finset V) (d : ℕ) :
    (Nat.card {m : V →₀ ℕ // m.support = σ ∧ Finsupp.degree m = d} : ℤ) =
      PowerSeries.coeff d (PowerSeries.X ^ σ.card * invOneSubX ^ σ.card) := by
  classical
  induction σ using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.card_empty, pow_zero, pow_zero, one_mul, PowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd
      rw [ite_eq_left rfl]
      have : Unique {m : V →₀ ℕ // m.support = ∅ ∧ Finsupp.degree m = 0} :=
        ⟨⟨⟨0, by simp, by simp⟩⟩, fun m ↦ Subtype.ext (Finsupp.support_eq_empty.mp m.2.1)⟩
      rw [Nat.card_unique, Nat.cast_one]
    · rw [ite_eq_right hd]
      have hemp : IsEmpty {m : V →₀ ℕ // m.support = ∅ ∧ Finsupp.degree m = d} :=
        ⟨fun m ↦ by
          have h0 : m.1 = 0 := Finsupp.support_eq_empty.mp m.2.1
          have hdeg := m.2.2
          rw [h0, map_zero] at hdeg
          exact hd hdeg.symm⟩
      rw [@Nat.card_of_isEmpty _ hemp, Nat.cast_zero]
  | @insert v σ hv ih =>
    rw [Finset.card_insert_of_notMem hv]
    have hpow :
        PowerSeries.X ^ (σ.card + 1) * invOneSubX ^ (σ.card + 1) =
          (PowerSeries.X * invOneSubX) * (PowerSeries.X ^ σ.card * invOneSubX ^ σ.card) := by
      ring
    rw [hpow, PowerSeries.coeff_mul]
    have hstep : ∀ p : ℕ × ℕ, p ∈ Finset.antidiagonal d →
        PowerSeries.coeff p.1 (PowerSeries.X * invOneSubX) *
          PowerSeries.coeff p.2 (PowerSeries.X ^ σ.card * invOneSubX ^ σ.card) =
          if 1 ≤ p.1 then
            (Nat.card {m : V →₀ ℕ // m.support = σ ∧ Finsupp.degree m = p.2} : ℤ)
          else 0 := by
      intro p _
      rw [coeff_X_mul_invOneSubX, ih p.2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hstep]
    let S : Finset (ℕ × ℕ) := (Finset.antidiagonal d).filter fun p ↦ 1 ≤ p.1
    let eSplit := insertSupportEquiv (V := V) (v := v) (σ := σ) hv d S
      (fun a b ↦ by simp [S, Finset.mem_filter, Finset.mem_antidiagonal])
    have : ∀ p : S, Finite {m : V →₀ ℕ // m.support = σ ∧ Finsupp.degree m = p.1.2} :=
      fun p ↦ finite_support_deg_eq σ p.1.2
    have hcard_nat :
        Nat.card {m : V →₀ ℕ // m.support = insert v σ ∧ Finsupp.degree m = d} =
          ∑ p ∈ S, Nat.card {m : V →₀ ℕ // m.support = σ ∧ Finsupp.degree m = p.2} := by
      rw [Nat.card_congr eSplit, Nat.card_sigma, ← Finset.sum_coe_sort S]
    have hcard_int :
        (Nat.card {m : V →₀ ℕ // m.support = insert v σ ∧ Finsupp.degree m = d} : ℤ) =
          ∑ p ∈ Finset.antidiagonal d,
            if 1 ≤ p.1 then
              (Nat.card {m : V →₀ ℕ // m.support = σ ∧ Finsupp.degree m = p.2} : ℤ)
            else 0 := by
      rw [hcard_nat, Nat.cast_sum]
      dsimp only [S]
      rw [Finset.sum_filter]
    exact hcard_int

/-- Herzog–Hibi Hilbert series formula: the Hilbert series of the edge ring `G.EdgeRing k`
equals `∑ σ ∈ G.indepFinsets, t ^ σ.card / (1 - t) ^ σ.card`. -/
theorem edgeRingHilbertSeries_eq_sum_indepFinsets {V : Type*} [Fintype V] (k : Type*) [Field k]
    (G : SimpleGraph V) :
    edgeRingHilbertSeries V k G =
      ∑ σ ∈ G.indepFinsets, PowerSeries.X ^ σ.card * invOneSubX ^ σ.card := by
  classical
  ext d
  rw [coeff_edgeRingHilbertSeries, finrank_edgeRingPiece_eq, map_sum]
  let ePart :
      {m : V →₀ ℕ // G.IsIndepSet (m.support : Set V) ∧ Finsupp.degree m = d} ≃
        Σ σ : G.indepFinsets, {m : V →₀ ℕ // m.support = σ.1 ∧ Finsupp.degree m = d} :=
    { toFun := fun m ↦
        ⟨⟨m.1.support, (mem_indepFinsets G m.1.support).mpr m.2.1⟩, ⟨m.1, rfl, m.2.2⟩⟩
      invFun := fun ⟨σ, m⟩ ↦
        ⟨m.1, by rw [m.2.1]; exact (mem_indepFinsets G σ.1).mp σ.2, m.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨σ, hσ⟩, ⟨m, hm1, hm2⟩⟩ ↦ by
        dsimp only
        refine Sigma.ext (Subtype.ext hm1) ?_
        refine (Subtype.heq_iff_coe_eq fun _ ↦ ?_).mpr rfl
        dsimp only
        rw [hm1] }
  have : ∀ σ : G.indepFinsets,
      Finite {m : V →₀ ℕ // m.support = σ.1 ∧ Finsupp.degree m = d} :=
    fun σ ↦ finite_support_deg_eq σ.1 d
  have hnat :
      Nat.card {m : V →₀ ℕ // G.IsIndepSet (m.support : Set V) ∧ Finsupp.degree m = d} =
        ∑ σ ∈ G.indepFinsets, Nat.card {m : V →₀ ℕ // m.support = σ ∧ Finsupp.degree m = d} := by
    rw [Nat.card_congr ePart, Nat.card_sigma, ← Finset.sum_coe_sort G.indepFinsets]
  rw [hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact natCard_support_deg_eq_coeff σ d

/-- Every independent set of a finite graph has cardinality at most `G.indepNum`. -/
private lemma card_le_indepNum_of_mem_indepFinsets {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Finset V} (hσ : σ ∈ G.indepFinsets) : σ.card ≤ G.indepNum :=
  SimpleGraph.IsIndepSet.card_le_indepNum ((mem_indepFinsets G σ).mp hσ)

private lemma coe_finset_sum_powerSeries {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    ((∑ i ∈ s, f i : Polynomial ℤ) : PowerSeries ℤ) =
      ∑ i ∈ s, ((f i : Polynomial ℤ) : PowerSeries ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coe_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]

/-- Multiplication of `edgeRingHilbertSeries V k G` by `(1 - t) ^ α(G)` equals the
combinatorial $h$-polynomial `hPoly G`. -/
theorem edgeRingHilbertSeries_mul_one_sub_X_pow {V : Type*} [Finite V] (k : Type*) [Field k]
    (G : SimpleGraph V) :
    edgeRingHilbertSeries V k G * (1 - PowerSeries.X) ^ G.indepNum =
      ((hPoly G : Polynomial ℤ) : PowerSeries ℤ) := by
  let : Fintype V := Fintype.ofFinite V
  rw [edgeRingHilbertSeries_eq_sum_indepFinsets, Finset.sum_mul, hPoly_def]
  have hA : ∀ σ, σ ∈ G.indepFinsets ↔ σ = ∅ ∨ σ ∈ G.indepComplex := by
    intro σ
    rw [mem_indepFinsets, mem_indepComplex_iff]
    by_cases hne : σ = ∅
    · subst hne; simp [IsIndepSet]
    · simp [hne, Finset.nonempty_iff_ne_empty.mpr hne]
  have hd : ∀ σ ∈ G.indepComplex, σ.card ≤ G.indepNum := fun σ hσ ↦
    card_le_indepNum_of_mem_indepFinsets ((mem_indepFinsets G σ).mpr (mem_indepComplex_iff.mp hσ).2)
  rw [PreAbstractSimplicialComplex.hPolynomial_eq_sum_augFaces hA hd, coe_finset_sum_powerSeries]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X]
  have hle : σ.card ≤ G.indepNum := card_le_indepNum_of_mem_indepFinsets hσ
  have hsplit : G.indepNum = σ.card + (G.indepNum - σ.card) := (Nat.add_sub_cancel' hle).symm
  conv_lhs => rw [hsplit, pow_add]
  have hassoc : PowerSeries.X ^ σ.card * invOneSubX ^ σ.card *
      ((1 - PowerSeries.X) ^ σ.card * (1 - PowerSeries.X) ^ (G.indepNum - σ.card)) =
      PowerSeries.X ^ σ.card * (invOneSubX * (1 - PowerSeries.X)) ^ σ.card *
        (1 - PowerSeries.X) ^ (G.indepNum - σ.card) := by
    rw [mul_pow]; ring
  rw [hassoc, invOneSubX_mul_one_sub_X, one_pow, mul_one]

/-- The augmented face counts of `G.indepComplex` equal `G.indepSetCount`. -/
lemma augFaceCount_indepComplex_eq_indepSetCount {V : Type*} (G : SimpleGraph V) (i : ℕ) :
    G.indepComplex.augFaceCount i = G.indepSetCount i := by
  cases i with
  | zero =>
    rw [PreAbstractSimplicialComplex.augFaceCount_zero, indepSetCount_zero]
  | succ k =>
    rw [PreAbstractSimplicialComplex.augFaceCount_succ, PreAbstractSimplicialComplex.faceCount_def,
      ← Nat.card_coe_set_eq]
    have e :
        (↑{σ : Finset V | σ ∈ G.indepComplex.toPreAbstractSimplicialComplex ∧ σ.card = k + 1} :
          Type _) ≃ {σ : Finset V // G.IsNIndepSet (k + 1) σ} :=
      { toFun := fun ⟨σ, hσ, hc⟩ ↦ ⟨σ, ⟨(mem_indepComplex_iff.mp hσ).2, hc⟩⟩
        invFun := fun ⟨σ, hind, hc⟩ ↦
          ⟨σ, mem_indepComplex_iff.mpr ⟨Finset.card_pos.mp (by omega), hind⟩, hc⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, ← indepSetCount_def]

/-- `hPoly G` evaluated at `1` equals `s_{α(G)}(G) ≠ 0`, confirming `(1 - t) ^ α(G)` is the
exact reduced denominator of `H_{R/I(G)}(t)`. -/
theorem eval_one_hPoly_ne_zero {V : Type*} [Finite V] (G : SimpleGraph V) :
    (hPoly G).eval 1 ≠ 0 := by
  by_cases hV : Nonempty V
  · have hpos : 1 ≤ G.indepNum := by
      obtain ⟨v⟩ := hV
      have hind : G.IsIndepSet ({v} : Finset V) := by simp [IsIndepSet]
      have h1 := SimpleGraph.IsIndepSet.card_le_indepNum hind
      simpa using h1
    rw [hPoly_def, PreAbstractSimplicialComplex.eval_one_hPolynomial hpos,
      ← PreAbstractSimplicialComplex.augFaceCount_succ, Nat.sub_add_cancel hpos,
      augFaceCount_indepComplex_eq_indepSetCount]
    exact_mod_cast (PaperLib.SimpleGraph.indepSetCount_indepNum_pos G).ne'
  · rw [not_nonempty_iff] at hV
    have hbot : G.indepNum = 0 := by
      have : IsEmpty V := hV
      exact G.indepNum_of_isEmpty
    rw [hPoly_def, hbot, PreAbstractSimplicialComplex.hPolynomial_def]
    simp

/-- For any simple graph `G`, `deg h_{R/I(G)}(t) ≤ α(G)`. -/
theorem natDegree_hPoly_le_indepNum {V : Type*} (G : SimpleGraph V) :
    (hPoly G).natDegree ≤ G.indepNum := by
  rw [hPoly_def, PreAbstractSimplicialComplex.hPolynomial_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hi_le : i ≤ G.indepNum := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (Polynomial.C (G.indepComplex.augFaceCount i : ℤ) * Polynomial.X ^ i *
      (1 - Polynomial.X : Polynomial ℤ) ^ (G.indepNum - i)).natDegree ≤
      (Polynomial.C (G.indepComplex.augFaceCount i : ℤ) * Polynomial.X ^ i).natDegree +
        ((1 - Polynomial.X : Polynomial ℤ) ^ (G.indepNum - i)).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (Polynomial.C (G.indepComplex.augFaceCount i : ℤ) * Polynomial.X ^ i).natDegree ≤
      (Polynomial.C (G.indepComplex.augFaceCount i : ℤ)).natDegree +
        (Polynomial.X ^ i : Polynomial ℤ).natDegree :=
    Polynomial.natDegree_mul_le
  have h3 : ((1 - Polynomial.X : Polynomial ℤ) ^ (G.indepNum - i)).natDegree ≤
      (G.indepNum - i) * (1 - Polynomial.X : Polynomial ℤ).natDegree :=
    Polynomial.natDegree_pow_le
  have hdeg1 : (1 - Polynomial.X : Polynomial ℤ).natDegree = 1 := by
    rw [← neg_sub, Polynomial.natDegree_neg, ← Polynomial.C_1, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_X]
  rw [hdeg1, mul_one] at h3
  have hdegC : (Polynomial.C (G.indepComplex.augFaceCount i : ℤ)).natDegree = 0 :=
    Polynomial.natDegree_C _
  have hdegX : (Polynomial.X ^ i : Polynomial ℤ).natDegree ≤ i := Polynomial.natDegree_X_pow_le i
  omega

/-- The $a$-invariant of any edge ring is non-positive (`a(R/I(G)) ≤ 0`). -/
theorem aInvariant_nonpos {V : Type*} (G : SimpleGraph V) :
    aInvariant G ≤ 0 := by
  rw [aInvariant_def]
  have hle := natDegree_hPoly_le_indepNum G
  omega

end HilbertSeriesFormula

/-! ### Section 2: `Lemma \ref{Lemmamain}` and `Theorem \ref{chacracteristic}` -/

section CharacteristicTheorem

private noncomputable def homogEval (α : ℕ) (P : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (α + 1),
    Polynomial.C (P.coeff j) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (α - j)

private lemma homogEval_add (α : ℕ) (P Q : Polynomial ℤ) :
    homogEval α (P + Q) = homogEval α P + homogEval α Q := by
  simp only [homogEval, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

private lemma homogEval_C_mul (α : ℕ) (c : ℤ) (P : Polynomial ℤ) :
    homogEval α (Polynomial.C c * P) = Polynomial.C c * homogEval α P := by
  simp only [homogEval, Polynomial.coeff_C_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma homogEval_sum {ι : Type*} (s : Finset ι) (α : ℕ) (f : ι → Polynomial ℤ) :
    homogEval α (∑ i ∈ s, f i) = ∑ i ∈ s, homogEval α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homogEval]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, homogEval_add, ih]

private lemma homogEval_X_add_one_pow {α i : ℕ} (hi : i ≤ α) :
    homogEval α ((Polynomial.X + 1) ^ i) = (1 - Polynomial.X) ^ (α - i) := by
  rw [homogEval]
  have hadd_one : (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (1 : ℤ) := by
    simp
  have hcoeff : ∀ j, ((Polynomial.X + 1 : Polynomial ℤ) ^ i).coeff j =
      if j ≤ i then (i.choose j : ℤ) else 0 := by
    intro j
    rw [hadd_one, Polynomial.coeff_X_add_C_pow, one_pow, one_mul]
    split_ifs with hji
    · rfl
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hji)]
  have hterm : ∀ j ∈ Finset.range (α + 1),
      Polynomial.C (((Polynomial.X + 1 : Polynomial ℤ) ^ i).coeff j) *
        Polynomial.X ^ j * (1 - Polynomial.X) ^ (α - j) =
        if j ≤ i then
          Polynomial.C (i.choose j : ℤ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (α - j)
        else 0 := by
    intro j _
    rw [hcoeff j]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.range (α + 1)).filter (fun j ↦ j ≤ i) = Finset.range (i + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]
  have hfactor : ∀ j ∈ Finset.range (i + 1),
      Polynomial.C (i.choose j : ℤ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (α - j) =
        (1 - Polynomial.X) ^ (α - i) *
          (Polynomial.X ^ j * (1 - Polynomial.X) ^ (i - j) * ((i.choose j : ℕ) : Polynomial ℤ)) :=
    fun j hj ↦ by
      have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : α - j = (α - i) + (i - j) := by omega
      rw [hexp, pow_add, ← Polynomial.C_eq_natCast]
      ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, ← add_pow, add_sub_cancel, one_pow, mul_one]

private lemma natDegree_taylor_le (r : ℤ) (P : Polynomial ℤ) :
    (Polynomial.taylor r P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_eq_zero_of_lt_natDegree P n hn,
    Polynomial.eval_zero]

/-- The combinatorial $h$-polynomial expressed via Hasse derivatives of `I(G, t)` at `-1`:
`hPoly G = ∑ i ∈ Finset.range (α(G) + 1), (hasseDeriv i I(G, ·))(-1) * (1 - t)^(α(G) - i)`. -/
theorem hPoly_eq_sum_hasseDeriv {V : Type*} [Fintype V] (G : SimpleGraph V) :
    hPoly G = ∑ i ∈ Finset.range (G.indepNum + 1),
      Polynomial.C ((Polynomial.hasseDeriv i G.independencePolynomial).eval (-1)) *
        (1 - Polynomial.X) ^ (G.indepNum - i) := by
  let I := G.independencePolynomial
  let α := G.indepNum
  have hI_deg : I.natDegree = α :=
    PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum G
  have hhomog : homogEval α I = hPoly G := by
    rw [homogEval, hPoly_def, PreAbstractSimplicialComplex.hPolynomial_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_independencePolynomial, augFaceCount_indepComplex_eq_indepSetCount]
  have htay : I = ∑ i ∈ Finset.range (α + 1),
      Polynomial.C ((Polynomial.taylor (-1) I).coeff i) * (Polynomial.X + 1) ^ i := by
    have hsum := (Polynomial.sum_taylor_eq I (-1)).symm
    have hsub : (Polynomial.taylor (-1) I).support ⊆ Finset.range (α + 1) := by
      intro n hn
      rw [Finset.mem_range]
      have hle : (Polynomial.taylor (-1) I).natDegree ≤ α :=
        (natDegree_taylor_le (-1) I).trans hI_deg.le
      have hlt := Polynomial.le_natDegree_of_mem_supp n hn
      omega
    rw [Polynomial.sum_def] at hsum
    conv_lhs => rw [hsum]
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub_neg : Polynomial.X - Polynomial.C (-1 : ℤ) = Polynomial.X + 1 := by
        simp [sub_neg_eq_add]
      rw [hsub_neg]
    · intro i _ hi_supp
      simp [Polynomial.notMem_support_iff.mp hi_supp]
  rw [← hhomog]
  conv_lhs => rw [htay]
  rw [homogEval_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [homogEval_C_mul, homogEval_X_add_one_pow hi_le, Polynomial.taylor_coeff]

/-- Hilbert series identity expressing `(1 - t)^{α(G)} H_{R/I(G)}(t)` in terms of Hasse
derivatives of `I(G, t)` evaluated at `-1`. -/
theorem edgeRingHilbertSeries_mul_one_sub_X_pow_eq_hasseDeriv {V : Type*} [Fintype V]
    (k : Type*) [Field k] (G : SimpleGraph V) :
    edgeRingHilbertSeries V k G * (1 - PowerSeries.X) ^ G.indepNum =
      ((∑ i ∈ Finset.range (G.indepNum + 1),
        Polynomial.C ((Polynomial.hasseDeriv i G.independencePolynomial).eval (-1)) *
          (1 - Polynomial.X) ^ (G.indepNum - i) : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [edgeRingHilbertSeries_mul_one_sub_X_pow, hPoly_eq_sum_hasseDeriv]

/-- Cleared-denominator identity tying `Polynomial.hasseDeriv i P` to the `i`-th iterated
formal derivative `Polynomial.derivative^[i] P`. -/
lemma factorial_mul_hasseDeriv_eval_eq_iterate_derivative (i : ℕ) (P : Polynomial ℤ) (r : ℤ) :
    (i.factorial : ℤ) * (Polynomial.hasseDeriv i P).eval r =
      (Polynomial.derivative^[i] P).eval r := by
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℤ) i) P
  rw [LinearMap.smul_apply, nsmul_eq_mul] at h
  have heval := congrArg (Polynomial.eval r) h
  simpa using heval

private lemma hasseDeriv_indepNum_eval_neg_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Polynomial.hasseDeriv G.indepNum G.independencePolynomial).eval (-1) =
      (G.indepSetCount G.indepNum : ℤ) := by
  let I := G.independencePolynomial
  let α := G.indepNum
  have hdeg : I.natDegree = α :=
    PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum G
  have hdeg_deriv : (Polynomial.hasseDeriv α I).natDegree = 0 := by
    have hle := Polynomial.natDegree_hasseDeriv_le I α
    rw [hdeg, Nat.sub_self] at hle
    exact Nat.eq_zero_of_le_zero hle
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_deriv, Polynomial.eval_C,
    Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    coeff_independencePolynomial]

private lemma hPoly_comp_one_sub_X {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (hPoly G).comp (1 - Polynomial.X) =
      ∑ j ∈ Finset.range (G.indepNum + 1),
        Polynomial.C
          ((Polynomial.hasseDeriv (G.indepNum - j) G.independencePolynomial).eval (-1)) *
          Polynomial.X ^ j := by
  rw [hPoly_eq_sum_hasseDeriv, Polynomial.sum_comp]
  have hcomp_term : ∀ i ∈ Finset.range (G.indepNum + 1),
      (Polynomial.C ((Polynomial.hasseDeriv i G.independencePolynomial).eval (-1)) *
        (1 - Polynomial.X) ^ (G.indepNum - i)).comp (1 - Polynomial.X) =
        Polynomial.C ((Polynomial.hasseDeriv i G.independencePolynomial).eval (-1)) *
          Polynomial.X ^ (G.indepNum - i) := by
    intro i _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.one_comp, Polynomial.X_comp]
    congr 2
    ring
  rw [Finset.sum_congr rfl hcomp_term]
  refine Finset.sum_bij (fun i _ ↦ G.indepNum - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi_le : i ≤ G.indepNum := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    have ha_le : a ≤ G.indepNum := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb_le : b ≤ G.indepNum := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    omega
  · intro j hj
    have hj_le : j ≤ G.indepNum := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ⟨G.indepNum - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hi_le : i ≤ G.indepNum := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show G.indepNum - (G.indepNum - i) = i by omega]

private lemma coeff_hPoly_comp_one_sub_X {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    ((hPoly G).comp (1 - Polynomial.X)).coeff j =
      if j ≤ G.indepNum then
        (Polynomial.hasseDeriv (G.indepNum - j) G.independencePolynomial).eval (-1)
      else 0 := by
  rw [hPoly_comp_one_sub_X, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hj : j ≤ G.indepNum
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ G.indepNum := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

private lemma natDegree_hPoly_eq_comp {V : Type*} (G : SimpleGraph V) :
    (hPoly G).natDegree = ((hPoly G).comp (1 - Polynomial.X)).natDegree := by
  have h1 : (1 - Polynomial.X : Polynomial ℤ).natDegree = 1 := by
    rw [← neg_sub, Polynomial.natDegree_neg, ← Polynomial.C_1, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_X]
  rw [Polynomial.natDegree_comp, h1, mul_one]

/-- For every finite simple graph `G`, some iterated derivative `I^{(i)}(G, -1)` is nonzero
(in particular at `i = α(G)`). -/
lemma exists_iterate_derivative_eval_neg_one_ne_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ i : ℕ, (Polynomial.derivative^[i] G.independencePolynomial).eval (-1) ≠ 0 := by
  refine ⟨G.indepNum, ?_⟩
  rw [← factorial_mul_hasseDeriv_eval_eq_iterate_derivative, hasseDeriv_indepNum_eval_neg_one]
  refine mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero G.indepNum) ?_
  exact_mod_cast (PaperLib.SimpleGraph.indepSetCount_indepNum_pos G).ne'

/-- Characterization of equality in the degree bound: `deg h_{R/I(G)}(t) = α(G)` if and only if
`I(G, -1) ≠ 0`. -/
theorem natDegree_hPoly_eq_indepNum_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (hPoly G).natDegree = G.indepNum ↔ G.independencePolynomial.eval (-1) ≠ 0 := by
  rw [natDegree_hPoly_eq_comp]
  let Q := (hPoly G).comp (1 - Polynomial.X)
  have hle : Q.natDegree ≤ G.indepNum := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_hPoly_comp_one_sub_X, ite_eq_right (by omega)]
  have hcα : Q.coeff G.indepNum = G.independencePolynomial.eval (-1) := by
    rw [coeff_hPoly_comp_one_sub_X, ite_eq_left le_rfl, Nat.sub_self, Polynomial.hasseDeriv_zero,
      LinearMap.id_apply]
  have hc0 : Q.coeff 0 ≠ 0 := by
    rw [coeff_hPoly_comp_one_sub_X, ite_eq_left (Nat.zero_le _), Nat.sub_zero,
      hasseDeriv_indepNum_eval_neg_one]
    exact_mod_cast (PaperLib.SimpleGraph.indepSetCount_indepNum_pos G).ne'
  have hQne : Q ≠ 0 := fun h0 ↦ hc0 (by simp [h0])
  constructor
  · intro hdeg
    rw [← hcα, ← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQne
  · intro hne
    rw [← hcα] at hne
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

/-- Strict inequality characterization: `deg h_{R/I(G)}(t) < α(G)` if and only if
`I(G, -1) = 0`. -/
theorem natDegree_hPoly_lt_indepNum_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (hPoly G).natDegree < G.indepNum ↔ G.independencePolynomial.eval (-1) = 0 := by
  have hle := natDegree_hPoly_le_indepNum G
  constructor
  · intro hlt
    by_contra hne
    have heq := (natDegree_hPoly_eq_indepNum_iff G).mpr hne
    omega
  · intro heq
    have hne : (hPoly G).natDegree ≠ G.indepNum := fun h ↦
      ((natDegree_hPoly_eq_indepNum_iff G).mp h) heq
    omega

/-- `$a$-invariant` characterization: `a(R/I(G)) = 0` if and only if `I(G, -1) ≠ 0`. -/
theorem aInvariant_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    aInvariant G = 0 ↔ G.independencePolynomial.eval (-1) ≠ 0 := by
  rw [aInvariant_def, sub_eq_zero, Nat.cast_inj, natDegree_hPoly_eq_indepNum_iff]

/-- Exact formula for `deg h_{R/I(G)}(t)` via the smallest nonzero derivative at `-1`:
if `k = min {i | I^{(i)}(G, -1) ≠ 0}`, then `deg h_{R/I(G)}(t) = α(G) - k`. -/
theorem natDegree_hPoly_eq_indepNum_sub_min {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun i : ℕ ↦
      (Polynomial.derivative^[i] G.independencePolynomial).eval (-1) ≠ 0] :
    (hPoly G).natDegree =
      G.indepNum - Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G) := by
  let k := Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G)
  have hk_spec :
      (Polynomial.derivative^[k] G.independencePolynomial).eval (-1) ≠ 0 :=
    Nat.find_spec (exists_iterate_derivative_eval_neg_one_ne_zero G)
  have hk_min : ∀ i < k,
      (Polynomial.derivative^[i] G.independencePolynomial).eval (-1) = 0 := fun i hi ↦
    not_ne_iff.mp (Nat.find_min (exists_iterate_derivative_eval_neg_one_ne_zero G) hi)
  have hk_le : k ≤ G.indepNum := by
    refine Nat.find_min' (exists_iterate_derivative_eval_neg_one_ne_zero G) ?_
    rw [← factorial_mul_hasseDeriv_eval_eq_iterate_derivative, hasseDeriv_indepNum_eval_neg_one]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero G.indepNum)
      (by exact_mod_cast (PaperLib.SimpleGraph.indepSetCount_indepNum_pos G).ne')
  have hhasse_nz : (Polynomial.hasseDeriv k G.independencePolynomial).eval (-1) ≠ 0 := by
    intro h0
    apply hk_spec
    rw [← factorial_mul_hasseDeriv_eval_eq_iterate_derivative, h0, mul_zero]
  have hhasse_zero : ∀ i < k,
      (Polynomial.hasseDeriv i G.independencePolynomial).eval (-1) = 0 := by
    intro i hi
    have h0 := hk_min i hi
    rw [← factorial_mul_hasseDeriv_eval_eq_iterate_derivative] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast Nat.factorial_ne_zero i)
  rw [natDegree_hPoly_eq_comp]
  let Q := (hPoly G).comp (1 - Polynomial.X)
  have hcoeff_nz : Q.coeff (G.indepNum - k) ≠ 0 := by
    rw [coeff_hPoly_comp_one_sub_X, ite_eq_left (Nat.sub_le _ _),
      show G.indepNum - (G.indepNum - k) = k by omega]
    exact hhasse_nz
  have hle : Q.natDegree ≤ G.indepNum - k := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_hPoly_comp_one_sub_X]
    split_ifs with hjle
    · exact hhasse_zero (G.indepNum - j) (by omega)
    · rfl
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_nz)

end CharacteristicTheorem

end Papers.arxiv_2602_12169
