module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijun Wang, "Finite Borel asymptotic
   dimension of bounded-to-one commutative monoid actions", arXiv:2609.17177,
   https://arxiv.org/abs/2609.17177. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.GroupTheory.Congruence.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Papers.arxiv_2609_17177.SchreierMetric

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.WellFounded
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.GrothendieckRing

/-!
# Uniform Cancellation and Rank-Lowering Collisions

This module formalizes Section 4 (*Uniform cancellation and rank-lowering collisions*) of Ruijun
Wang, *Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*
(`arXiv:2609.17177`):

1. **Hilbert basis theorem for monoid algebras & annihilator stabilization
   (`isNoetherianRing_addMonoidAlgebra_of_fg`, `exists_annihilator_pow_stabilize`)**:
   the monoid algebra $k[M]$ of a finitely generated commutative monoid over a commutative
   Noetherian ring $k$ is Noetherian, so the ascending chain of annihilators
   $\mathrm{Ann}(z^n)$ stabilizes for every $z \in k[M]$.
2. **Cancellative closure & uniform cancellation (`cancellativeClosure`, `lem_uniform`,
   `vaddImage_factors_through_cancellativeClosure`)**:
   for any congruence $\theta$ on a finitely generated commutative monoid $P$, a single
   translation $c \in P$ witnesses all cancellative-closure relations
   $a \mathrel{\theta^{\mathrm{can}}} b \implies (a + c) \mathrel{\theta} (b + c)$, so any
   $\theta$-respecting action on $A$ restricts on $c +ᵥ A$ to a bounded-to-one action of
   $P / \theta^{\mathrm{can}}$ with the identical Schreier graph.
3. **Cancellation reduction (`cancellativeQuotient`, `cor_cancellation`)**:
   every bounded-to-one action of a finitely generated commutative monoid $M$ is quasi-isometric
   to a bounded-to-one action of the cancellative monoid $\mathrm{im}(M \to M^{\mathrm{gp}})$,
   which has the same Grothendieck rank.
4. **One collision lowers rank (`collisionSet`, `collisionQuotient`, `lem_collision`,
   `grothendieckRank_collisionQuotient_of_equiv_pi_int`)**:
   for a finitely generated cancellative commutative monoid $P$ acting bounded-to-one on $X$, the
   collision locus $A_{p,q} = \{x \in X : p +ᵥ x = q +ᵥ x\}$ is $P$-invariant and quasi-isometric
   to a bounded-to-one action of $Q_{p,q} = \mathrm{im}(P \to \Gamma / \mathbb{Z}(p - q))$,
   and when $\Gamma \simeq_+ \mathbb{Z}^r$ and $p \ne q$, $\mathrm{rank}(Q_{p,q}) = r - 1$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2609_17177

universe u

open scoped ENNReal TensorProduct

section HilbertBasisAndAnnihilators

/-- **Hilbert basis theorem for monoid algebras** (Lemma 4.1): if $M$ is a finitely generated
commutative monoid and $k$ is a commutative Noetherian ring, then the monoid algebra $k[M]$ is
a Noetherian ring. -/
theorem isNoetherianRing_addMonoidAlgebra_of_fg {M k : Type*} [AddCommMonoid M]
    (hM : (⊤ : AddSubmonoid M).FG) [CommRing k] [IsNoetherianRing k] :
    IsNoetherianRing (AddMonoidAlgebra k M) := by
  classical
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hM
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let φ : MvPolynomial (Fin (Fintype.card S)) k →ₐ[k] AddMonoidAlgebra k M :=
    MvPolynomial.aeval fun i ↦ AddMonoidAlgebra.single ((e.symm i : S) : M) (1 : k)
  have hsingle_one : ∀ m : M, AddMonoidAlgebra.single m (1 : k) ∈ Set.range φ := by
    intro m
    have hm : m ∈ AddSubmonoid.closure (S : Set M) := hS ▸ trivial
    induction hm using AddSubmonoid.closure_induction with
    | mem s hs =>
      refine ⟨MvPolynomial.X (e ⟨s, hs⟩), ?_⟩
      simp [φ]
    | zero =>
      refine ⟨1, ?_⟩
      rw [map_one]
      rfl
    | add a b _ _ iha ihb =>
      obtain ⟨pa, hpa⟩ := iha
      obtain ⟨pb, hpb⟩ := ihb
      refine ⟨pa * pb, ?_⟩
      rw [map_mul, hpa, hpb, AddMonoidAlgebra.single_mul_single, one_mul]
  have hsingle : ∀ (m : M) (c : k), AddMonoidAlgebra.single m c ∈ Set.range φ := by
    intro m c
    obtain ⟨p, hp⟩ := hsingle_one m
    refine ⟨c • p, ?_⟩
    rw [map_smul, hp, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hsurj : Function.Surjective φ := by
    intro x
    have hfinsupp : ∀ f : M →₀ k, AddMonoidAlgebra.ofCoeff f ∈ Set.range φ := by
      intro f
      induction f using Finsupp.induction with
      | zero =>
        refine ⟨0, ?_⟩
        rw [map_zero]
        rfl
      | single_add a b f _ _ ih =>
        obtain ⟨p₁, hp₁⟩ := hsingle a b
        obtain ⟨p₂, hp₂⟩ := ih
        refine ⟨p₁ + p₂, ?_⟩
        rw [map_add, hp₁, hp₂]
        rfl
    exact hfinsupp x.coeff
  have : IsNoetherianRing (MvPolynomial (Fin (Fintype.card S)) k) :=
    MvPolynomial.isNoetherianRing_fin
  exact isNoetherianRing_of_surjective _ _ φ.toRingHom hsurj

/-- **Stabilization of power annihilators** (Lemma 4.1): in a commutative Noetherian ring $R$,
for every $z \in R$ there exists $N \in \mathbb{N}$ such that
$\mathrm{Ann}(z^n) = \mathrm{Ann}(z^N)$ for all $n \ge N$. -/
theorem exists_annihilator_pow_stabilize {R : Type*} [CommRing R] [IsNoetherianRing R]
    (z : R) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r : R, r * z ^ n = 0 ↔ r * z ^ N = 0 := by
  let annIdeal (n : ℕ) : Ideal R :=
    { carrier := {r : R | r * z ^ n = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) * z ^ n = 0
        rw [add_mul, ha, hb, add_zero]
      zero_mem' := by
        change (0 : R) * z ^ n = 0
        rw [zero_mul]
      smul_mem' := fun c {a} ha ↦ by
        change (c • a) * z ^ n = 0
        rw [smul_eq_mul, mul_assoc, ha, mul_zero] }
  let chain : ℕ →o Ideal R :=
    { toFun := fun n ↦ Ideal.span {r : R | r * z ^ n = 0}
      monotone' := fun m n hmn ↦ Ideal.span_mono fun r (hr : r * z ^ m = 0) ↦ by
        change r * z ^ n = 0
        rw [← Nat.add_sub_of_le hmn, pow_add, ← mul_assoc, hr, zero_mul] }
  have hspan_le : ∀ n : ℕ, chain n ≤ annIdeal n := fun n ↦ Ideal.span_le.mpr fun _ hr ↦ hr
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition chain
  refine ⟨N, fun n hn r ↦ ⟨fun hrn ↦ ?_, fun hrN ↦ ?_⟩⟩
  · have hmem : r ∈ chain n := Ideal.subset_span hrn
    rw [← hN n hn] at hmem
    exact hspan_le N hmem
  · have hmem : r ∈ chain N := Ideal.subset_span hrN
    rw [hN n hn] at hmem
    exact hspan_le n hmem

end HilbertBasisAndAnnihilators

section UniformCancellation

/-- The **cancellative closure** $\theta^{\mathrm{can}}$ of an additive congruence $\theta$ on a
commutative monoid $P$ (Equation `\eqref{eq:can}`):
$a \mathrel{\theta^{\mathrm{can}}} b \iff \exists u \in P,\ (a + u) \mathrel{\theta} (b + u)$. -/
def cancellativeClosure {P : Type*} [AddCommMonoid P] (θ : AddCon P) : AddCon P where
  r a b := ∃ u : P, θ (a + u) (b + u)
  iseqv :=
    { refl := fun a ↦ ⟨0, θ.refl _⟩
      symm := fun ⟨u, hu⟩ ↦ ⟨u, θ.symm hu⟩
      trans := fun {a b c} ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by
        have h1 : θ (a + (u + v)) (b + (u + v)) := by
          simpa only [add_assoc] using θ.add hu (θ.refl v)
        have h2 : θ (b + (u + v)) (c + (u + v)) := by
          have hbv : b + (u + v) = (b + v) + u := by ac_rfl
          have hcv : c + (u + v) = (c + v) + u := by ac_rfl
          rw [hbv, hcv]
          exact θ.add hv (θ.refl u)
        exact θ.trans h1 h2⟩ }
  add' := fun {a₁ a₂ b₁ b₂} ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ + u₂, by
    have h1 : (a₁ + b₁) + (u₁ + u₂) = (a₁ + u₁) + (b₁ + u₂) := by ac_rfl
    have h2 : (a₂ + b₂) + (u₁ + u₂) = (a₂ + u₁) + (b₂ + u₂) := by ac_rfl
    rw [h1, h2]
    exact θ.add hu₁ hu₂⟩

/-- Definitional characterization of `cancellativeClosure`. -/
lemma cancellativeClosure_def {P : Type*} [AddCommMonoid P] (θ : AddCon P) (a b : P) :
    cancellativeClosure θ a b ↔ ∃ u : P, θ (a + u) (b + u) :=
  Iff.rfl

/-- Characterization of equivalence in `cancellativeClosure θ`. -/
@[simp]
lemma cancellativeClosure_iff {P : Type*} [AddCommMonoid P] (θ : AddCon P) (a b : P) :
    cancellativeClosure θ a b ↔ ∃ u : P, θ (a + u) (b + u) :=
  Iff.rfl

private lemma addSubmonoid_closure_image_eq_top {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [DecidableEq Q] (f : P →+ Q) (hf : Function.Surjective f)
    {S : Finset P} (hS : AddSubmonoid.closure (S : Set P) = ⊤) :
    AddSubmonoid.closure ((S.image f : Finset Q) : Set Q) = ⊤ := by
  have hmem : ∀ p ∈ AddSubmonoid.closure (S : Set P),
      f p ∈ AddSubmonoid.closure ((S.image f : Finset Q) : Set Q) := by
    intro p hp
    induction hp using AddSubmonoid.closure_induction with
    | mem s hs =>
      exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
    | zero =>
      rw [map_zero]
      exact AddSubmonoid.zero_mem _
    | add a b _ _ iha ihb =>
      rw [map_add]
      exact AddSubmonoid.add_mem _ iha ihb
  ext q
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hf q
  exact hmem p (hS ▸ trivial)

private lemma addConQuotient_fg_of_fg {P : Type*} [AddCommMonoid P]
    (hP : (⊤ : AddSubmonoid P).FG) (κ : AddCon P) :
    (⊤ : AddSubmonoid κ.Quotient).FG := by
  classical
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hP
  exact AddSubmonoid.isAddFG_iff.mpr
    ⟨S.image κ.mk', addSubmonoid_closure_image_eq_top κ.mk' κ.mk'_surjective hS⟩

/-- **Uniform cancellation** (Lemma 4.2, Equation `\eqref{eq:uniform}`): if $P$ is a finitely
generated commutative monoid and $\theta$ is an additive congruence on $P$, there exists
$c \in P$ such that $a \mathrel{\theta^{\mathrm{can}}} b \implies (a + c) \mathrel{\theta} (b + c)$
for all $a, b \in P$. -/
theorem lem_uniform {P : Type*} [AddCommMonoid P] (hP : (⊤ : AddSubmonoid P).FG)
    (θ : AddCon P) :
    ∃ c : P, ∀ a b : P, cancellativeClosure θ a b → θ (a + c) (b + c) := by
  classical
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hP
  let h : P := ∑ g ∈ S, g
  have hQ_fg : (⊤ : AddSubmonoid θ.Quotient).FG := addConQuotient_fg_of_fg hP θ
  have : IsNoetherianRing (AddMonoidAlgebra ℚ θ.Quotient) :=
    isNoetherianRing_addMonoidAlgebra_of_fg hQ_fg
  let z : AddMonoidAlgebra ℚ θ.Quotient := AddMonoidAlgebra.single (θ.mk' h) (1 : ℚ)
  have hz_pow : ∀ k : ℕ, z ^ k = AddMonoidAlgebra.single (θ.mk' (k • h)) (1 : ℚ) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, zero_nsmul, map_zero]
      rfl
    | succ k ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, ← map_add, succ_nsmul]
  obtain ⟨N, hstab⟩ := exists_annihilator_pow_stabilize z
  have hex_dom : ∀ u ∈ AddSubmonoid.closure (S : Set P), ∃ (n₀ : ℕ) (v₀ : P), u + v₀ = n₀ • h := by
    intro u hu_mem
    induction hu_mem using AddSubmonoid.closure_induction with
    | mem g hg =>
      refine ⟨1, ∑ g' ∈ S.erase g, g', ?_⟩
      rw [one_nsmul]
      exact Finset.add_sum_erase S (fun x ↦ x) hg
    | zero =>
      exact ⟨0, 0, by simp⟩
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      obtain ⟨n₁, v₁, hv₁⟩ := ih₁
      obtain ⟨n₂, v₂, hv₂⟩ := ih₂
      refine ⟨n₁ + n₂, v₁ + v₂, ?_⟩
      calc (u₁ + u₂) + (v₁ + v₂) = (u₁ + v₁) + (u₂ + v₂) := by ac_rfl
        _ = n₁ • h + n₂ • h := by rw [hv₁, hv₂]
        _ = (n₁ + n₂) • h := (add_nsmul h n₁ n₂).symm
  refine ⟨N • h, fun a b ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨n₀, v₀, hv₀⟩ := hex_dom u (hS ▸ trivial)
  let n : ℕ := max N n₀
  let v : P := v₀ + (n - n₀) • h
  have hn_ge : N ≤ n := le_max_left N n₀
  have huv_eq : u + v = n • h := by
    calc u + v = (u + v₀) + (n - n₀) • h := (add_assoc u v₀ _).symm
      _ = n₀ • h + (n - n₀) • h := by rw [hv₀]
      _ = (n₀ + (n - n₀)) • h := (add_nsmul h n₀ (n - n₀)).symm
      _ = n • h := by rw [Nat.add_sub_of_le (le_max_right N n₀)]
  have hθ_n : θ (a + n • h) (b + n • h) := by
    rw [← huv_eq, ← add_assoc a u v, ← add_assoc b u v]
    exact θ.add hu (θ.refl v)
  have hmk_n : θ.mk' (a + n • h) = θ.mk' (b + n • h) := Quotient.sound hθ_n
  let r : AddMonoidAlgebra ℚ θ.Quotient :=
    AddMonoidAlgebra.single (θ.mk' a) (1 : ℚ) - AddMonoidAlgebra.single (θ.mk' b) (1 : ℚ)
  have hrz_n : r * z ^ n = 0 := by
    simp only [r, hz_pow, sub_mul, AddMonoidAlgebra.single_mul_single, one_mul, ← map_add,
      hmk_n, sub_self]
  have hrz_N : r * z ^ N = 0 := (hstab n hn_ge r).mp hrz_n
  have hsingle_eq :
      AddMonoidAlgebra.single (θ.mk' (a + N • h)) (1 : ℚ) =
        AddMonoidAlgebra.single (θ.mk' (b + N • h)) (1 : ℚ) := by
    have hsub :
        AddMonoidAlgebra.single (θ.mk' (a + N • h)) (1 : ℚ) -
          AddMonoidAlgebra.single (θ.mk' (b + N • h)) (1 : ℚ) = 0 := by
      simpa only [r, hz_pow, sub_mul, AddMonoidAlgebra.single_mul_single, one_mul, ← map_add]
        using hrz_N
    exact sub_eq_zero.mp hsub
  have hmk_N : θ.mk' (a + N • h) = θ.mk' (b + N • h) :=
    (AddMonoidAlgebra.single_left_inj (one_ne_zero : (1 : ℚ) ≠ 0)).mp hsingle_eq
  exact Quotient.exact hmk_N

/-- Induced additive action of a congruence quotient `κ.Quotient` on `Y` when the action of `P`
on `Y` respects `κ`. -/
@[instance_reducible]
def quotientAddConAddAction {P Y : Type*} [AddCommMonoid P] [AddAction P Y] (κ : AddCon P)
    (hκ : ∀ a b : P, κ a b → ∀ y : Y, a +ᵥ y = b +ᵥ y) : AddAction κ.Quotient Y where
  vadd q y := Quotient.liftOn' q (fun p ↦ p +ᵥ y) (fun a b hab ↦ hκ a b hab y)
  zero_vadd y := zero_vadd P y
  add_vadd q₁ q₂ y := Quotient.inductionOn₂' q₁ q₂ fun a b ↦ add_vadd a b y

/-- Action of a congruence class `(p : κ.Quotient)` under `quotientAddConAddAction`. -/
@[simp]
lemma quotientAddConAddAction_vadd_mk {P Y : Type*} [AddCommMonoid P] [AddAction P Y]
    (κ : AddCon P) (hκ : ∀ a b : P, κ a b → ∀ y : Y, a +ᵥ y = b +ᵥ y) (p : P) (y : Y) :
    @VAdd.vadd κ.Quotient Y (quotientAddConAddAction κ hκ).toVAdd (p : κ.Quotient) y = p +ᵥ y :=
  rfl

/-- **Factored action on the uniform-cancellation image** (Lemma 4.2): if $P \curvearrowright A$
respects $\theta$ and $c \in P$ witnesses uniform cancellation for $\theta^{\mathrm{can}}$, then
the induced action of $P$ on $c +ᵥ A$ descends to $(P / \theta^{\mathrm{can}}) \curvearrowright
(c +ᵥ A)$, preserves bounded-to-one fibers, and yields the exact same Schreier graph and Schreier
extended metric for every pushed-forward finite subset $S \subseteq P$. -/
theorem vaddImage_factors_through_cancellativeClosure {P A : Type*} [AddCommMonoid P]
    [AddAction P A] (θ : AddCon P)
    (hθ : ∀ a b : P, θ a b → ∀ x : A, a +ᵥ x = b +ᵥ x)
    {c : P} (hc : ∀ a b : P, cancellativeClosure θ a b → θ (a + c) (b + c)) :
    let cA : Set A := (fun x : A ↦ c +ᵥ x) '' Set.univ
    let hInvC : ∀ (m : P) {y : A}, y ∈ cA → m +ᵥ y ∈ cA :=
      vaddImage_invariant (fun _ {_} _ ↦ trivial) c
    ∃ instQ : AddAction (cancellativeClosure θ).Quotient cA,
      (∀ (p : P) (y : cA),
        @VAdd.vadd (cancellativeClosure θ).Quotient cA instQ.toVAdd
          ((cancellativeClosure θ).mk' p) y =
        @VAdd.vadd P cA (subtypeAddAction cA hInvC).toVAdd p y) ∧
      (IsBoundedToOneAction P A →
        @IsBoundedToOneAction (cancellativeClosure θ).Quotient _ cA instQ) ∧
      (∀ (S : Finset P) (S_Q : Finset (cancellativeClosure θ).Quotient),
        (S_Q : Set (cancellativeClosure θ).Quotient) =
          (cancellativeClosure θ).mk' '' (S : Set P) →
        @schreierGraph (cancellativeClosure θ).Quotient _ S_Q cA instQ =
          @schreierGraph P _ S cA (subtypeAddAction cA hInvC)) ∧
      (∀ (S : Finset P) (S_Q : Finset (cancellativeClosure θ).Quotient),
        (S_Q : Set (cancellativeClosure θ).Quotient) =
          (cancellativeClosure θ).mk' '' (S : Set P) →
        @schreierEMetricSpace (cancellativeClosure θ).Quotient _ S_Q cA instQ =
          @schreierEMetricSpace P _ S cA (subtypeAddAction cA hInvC)) := by
  classical
  let cA : Set A := (fun x : A ↦ c +ᵥ x) '' Set.univ
  let hInvC : ∀ (m : P) {y : A}, y ∈ cA → m +ᵥ y ∈ cA :=
    vaddImage_invariant (fun _ {_} _ ↦ trivial) c
  let instSub : AddAction P cA := subtypeAddAction cA hInvC
  have hcan : ∀ a b : P, cancellativeClosure θ a b →
      ∀ y : cA, @VAdd.vadd P cA instSub.toVAdd a y = @VAdd.vadd P cA instSub.toVAdd b y := by
    intro a b hab y
    rcases y.2 with ⟨x, _, hxy⟩
    apply Subtype.ext
    change a +ᵥ y.1 = b +ᵥ y.1
    rw [← hxy, ← add_vadd, ← add_vadd]
    exact hθ (a + c) (b + c) (hc a b hab) x
  let instQ : AddAction (cancellativeClosure θ).Quotient cA :=
    quotientAddConAddAction (cancellativeClosure θ) hcan
  have hgraph : ∀ (S : Finset P) (S_Q : Finset (cancellativeClosure θ).Quotient),
      (S_Q : Set (cancellativeClosure θ).Quotient) =
        (cancellativeClosure θ).mk' '' (S : Set P) →
      @schreierGraph (cancellativeClosure θ).Quotient _ S_Q cA instQ =
        @schreierGraph P _ S cA instSub := by
    intro S S_Q hSQ
    ext y₁ y₂
    simp only [schreierGraph_adj]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨q, hqS, hstep⟩
      have hqmem : q ∈ (S_Q : Set (cancellativeClosure θ).Quotient) := hqS
      rw [hSQ] at hqmem
      rcases hqmem with ⟨s, hs, rfl⟩
      exact ⟨s, hs, hstep⟩
    · rintro ⟨s, hs, hstep⟩
      have hqmem : (cancellativeClosure θ).mk' s ∈
          (S_Q : Set (cancellativeClosure θ).Quotient) := by
        rw [hSQ]
        exact ⟨s, hs, rfl⟩
      exact ⟨(cancellativeClosure θ).mk' s, hqmem, hstep⟩
  refine ⟨instQ, fun p y ↦ rfl, fun hAct ↦ ?_, hgraph, fun S S_Q hSQ ↦ ?_⟩
  · have hActSub : @IsBoundedToOneAction P _ cA instSub :=
      IsBoundedToOneAction.subtype hAct cA hInvC
    intro q
    obtain ⟨p, rfl⟩ := (cancellativeClosure θ).mk'_surjective q
    exact hActSub p
  · ext y₁ y₂
    change ((@schreierGraph (cancellativeClosure θ).Quotient _ S_Q cA instQ).edist
        y₁ y₂).toENNReal =
      ((@schreierGraph P _ S cA instSub).edist y₁ y₂).toENNReal
    rw [hgraph S S_Q hSQ]

end UniformCancellation

section QuasiIsometryHelpers

private lemma isEMetricQuasiIsometric_of_addEquiv {Q₁ Q₂ Y : Type*} [AddCommMonoid Q₁]
    [AddCommMonoid Q₂] (e : Q₁ ≃+ Q₂) (inst₁ : AddAction Q₁ Y) (inst₂ : AddAction Q₂ Y)
    (he : ∀ (q : Q₁) (y : Y),
      @VAdd.vadd Q₂ Y inst₂.toVAdd (e q) y = @VAdd.vadd Q₁ Y inst₁.toVAdd q y)
    (S₁ : Finset Q₁) (S₂ : Finset Q₂)
    (hS₁ : AddSubmonoid.closure (S₁ : Set Q₁) = ⊤)
    (hS₂ : AddSubmonoid.closure (S₂ : Set Q₂) = ⊤) :
    @IsQuasiIsometric Y Y
      (@schreierEMetricSpace Q₁ _ S₁ Y inst₁)
      (@schreierEMetricSpace Q₂ _ S₂ Y inst₂) := by
  classical
  let S₁' : Finset Q₂ := S₁.image e
  have hS₁' : AddSubmonoid.closure (S₁' : Set Q₂) = ⊤ :=
    addSubmonoid_closure_image_eq_top e.toAddMonoidHom e.surjective hS₁
  have hgraph :
      @schreierGraph Q₂ _ S₁' Y inst₂ = @schreierGraph Q₁ _ S₁ Y inst₁ := by
    ext y₁ y₂
    simp only [schreierGraph_adj, S₁', Finset.mem_image, exists_exists_and_eq_and]
    refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
    have h1 : e a +ᵥ y₁ = a +ᵥ y₁ := he a y₁
    have h2 : e a +ᵥ y₂ = a +ᵥ y₂ := he a y₂
    rw [h1, h2]
  have heq :
      @schreierEMetricSpace Q₂ _ S₁' Y inst₂ = @schreierEMetricSpace Q₁ _ S₁ Y inst₁ := by
    ext y₁ y₂
    change ((@schreierGraph Q₂ _ S₁' Y inst₂).edist y₁ y₂).toENNReal =
      ((@schreierGraph Q₁ _ S₁ Y inst₁).edist y₁ y₂).toENNReal
    rw [hgraph]
  rw [← heq]
  exact @id_isEMetricQuasiIsometric_schreier Q₂ Y _ inst₂ S₁' S₂ hS₁' hS₂

private lemma isEMetricQuasiIsometric_univ_of_vaddImage {M X : Type*} [AddCommMonoid M]
    [AddAction M X] (S : Finset M) {c : M} (hc : c ∈ AddSubmonoid.closure (S : Set M)) :
    let cX : Set X := (fun x : X ↦ c +ᵥ x) '' Set.univ
    let hInvC : ∀ (m : M) {y : X}, y ∈ cX → m +ᵥ y ∈ cX :=
      vaddImage_invariant (fun _ {_} _ ↦ trivial) c
    @IsQuasiIsometric X cX
      (schreierEMetricSpace S X)
      (@schreierEMetricSpace M _ S cX (subtypeAddAction cX hInvC)) := by
  let cX : Set X := (fun x : X ↦ c +ᵥ x) '' Set.univ
  let hInvC : ∀ (m : M) {y : X}, y ∈ cX → m +ᵥ y ∈ cX :=
    vaddImage_invariant (fun _ {_} _ ↦ trivial) c
  let hInvU : ∀ (m : M) {y : X}, y ∈ (Set.univ : Set X) → m +ᵥ y ∈ (Set.univ : Set X) :=
    fun _ {_} _ ↦ trivial
  let instX : PseudoEMetricSpace X := schreierEMetricSpace S X
  let instU : PseudoEMetricSpace (Set.univ : Set X) :=
    @schreierEMetricSpace M _ S (Set.univ : Set X) (subtypeAddAction Set.univ hInvU)
  let instC : PseudoEMetricSpace cX :=
    @schreierEMetricSpace M _ S cX (subtypeAddAction cX hInvC)
  have hUniv : @IsQuasiIsometric X (Set.univ : Set X) instX instU := by
    rw [isQuasiIsometric_iff]
    refine ⟨1, 0, 0, fun x ↦ ⟨x, trivial⟩, ?_⟩
    rw [isQuasiIsometry_iff, isQuasiIsometricEmbedding_iff]
    refine ⟨⟨le_rfl, fun x x' ↦ ?_⟩, fun y ↦ ⟨y.1, ?_⟩⟩
    · have hdist :
          @edist (Set.univ : Set X) instU.toEDist ⟨x, trivial⟩ ⟨x', trivial⟩ =
            @edist X instX.toEDist x x' := by
        change ((@schreierGraph M _ S (Set.univ : Set X) (subtypeAddAction Set.univ hInvU)).edist
          ⟨x, trivial⟩ ⟨x', trivial⟩).toENNReal =
          ((schreierGraph S X).edist x x').toENNReal
        rw [schreierGraph_edist_subtype_eq S Set.univ hInvU trivial trivial]
      rw [hdist]
      simp
    · simp only [ENNReal.coe_zero]
      change ((@schreierGraph M _ S (Set.univ : Set X) (subtypeAddAction Set.univ hInvU)).edist
        ⟨y.1, trivial⟩ y).toENNReal ≤ 0
      simp
  have hImg : @IsQuasiIsometric (Set.univ : Set X) cX instU instC := by
    let D : ℕ := finWordLength S c
    rw [isQuasiIsometric_iff]
    refine ⟨1, ((2 * D : ℕ) : NNReal), 0, fun y ↦ ⟨c +ᵥ y.1, ⟨y.1, trivial, rfl⟩⟩, ?_⟩
    rw [isQuasiIsometry_iff, isQuasiIsometricEmbedding_iff]
    refine ⟨⟨le_rfl, fun y₁ y₂ ↦ ?_⟩, fun z ↦ ?_⟩
    · have hdist_fy :
          @edist cX instC.toEDist ⟨c +ᵥ y₁.1, ⟨y₁.1, trivial, rfl⟩⟩
            ⟨c +ᵥ y₂.1, ⟨y₂.1, trivial, rfl⟩⟩ =
          ((schreierGraph S X).edist (c +ᵥ y₁.1) (c +ᵥ y₂.1)).toENNReal := by
        change ((@schreierGraph M _ S cX (subtypeAddAction cX hInvC)).edist
          ⟨c +ᵥ y₁.1, ⟨y₁.1, trivial, rfl⟩⟩ ⟨c +ᵥ y₂.1, ⟨y₂.1, trivial, rfl⟩⟩).toENNReal =
          ((schreierGraph S X).edist (c +ᵥ y₁.1) (c +ᵥ y₂.1)).toENNReal
        exact congrArg ENat.toENNReal
          (schreierGraph_edist_subtype_eq S cX hInvC ⟨y₁.1, trivial, rfl⟩ ⟨y₂.1, trivial, rfl⟩)
      have hdist_y :
          @edist (Set.univ : Set X) instU.toEDist y₁ y₂ =
            ((schreierGraph S X).edist y₁.1 y₂.1).toENNReal := by
        change ((@schreierGraph M _ S (Set.univ : Set X) (subtypeAddAction Set.univ hInvU)).edist
          y₁ y₂).toENNReal = ((schreierGraph S X).edist y₁.1 y₂.1).toENNReal
        exact congrArg ENat.toENNReal
          (schreierGraph_edist_subtype_eq S Set.univ hInvU y₁.2 y₂.2)
      have hle_fwd :
          (schreierGraph S X).edist (c +ᵥ y₁.1) (c +ᵥ y₂.1) ≤
            (schreierGraph S X).edist y₁.1 y₂.1 := by
        rw [schreierGraph_edist_eq_iInf_wordLength, schreierGraph_edist_eq_iInf_wordLength]
        refine le_sInf ?_
        rintro n ⟨a, b, hab, rfl⟩
        refine sInf_le ⟨a, b, ?_, rfl⟩
        calc a +ᵥ (c +ᵥ y₁.1) = (a + c) +ᵥ y₁.1 := (add_vadd a c y₁.1).symm
          _ = (c + a) +ᵥ y₁.1 := by rw [add_comm]
          _ = c +ᵥ (a +ᵥ y₁.1) := add_vadd c a y₁.1
          _ = c +ᵥ (b +ᵥ y₂.1) := by rw [hab]
          _ = (c + b) +ᵥ y₂.1 := (add_vadd c b y₂.1).symm
          _ = (b + c) +ᵥ y₂.1 := by rw [add_comm]
          _ = b +ᵥ (c +ᵥ y₂.1) := add_vadd b c y₂.1
      have hc_le : ∀ x : X, (schreierGraph S X).edist x (c +ᵥ x) ≤ (D : ℕ∞) := fun x ↦ by
        have hlen : (D : ℕ∞) = wordLength S c := coe_finWordLength_of_mem_closure hc
        rw [hlen]
        exact schreierGraph_edist_vadd_le_wordLength S c x
      have hle_bwd :
          (schreierGraph S X).edist y₁.1 y₂.1 ≤
            (schreierGraph S X).edist (c +ᵥ y₁.1) (c +ᵥ y₂.1) + ((2 * D : ℕ) : ℕ∞) := by
        calc (schreierGraph S X).edist y₁.1 y₂.1
            ≤ (schreierGraph S X).edist y₁.1 (c +ᵥ y₁.1) +
                (schreierGraph S X).edist (c +ᵥ y₁.1) y₂.1 :=
              SimpleGraph.edist_triangle
          _ ≤ (schreierGraph S X).edist y₁.1 (c +ᵥ y₁.1) +
                ((schreierGraph S X).edist (c +ᵥ y₁.1) (c +ᵥ y₂.1) +
                  (schreierGraph S X).edist (c +ᵥ y₂.1) y₂.1) :=
              add_le_add le_rfl SimpleGraph.edist_triangle
          _ ≤ (D : ℕ∞) + ((schreierGraph S X).edist (c +ᵥ y₁.1) (c +ᵥ y₂.1) + (D : ℕ∞)) := by
              have hy₂ : (schreierGraph S X).edist (c +ᵥ y₂.1) y₂.1 ≤ (D : ℕ∞) := by
                rw [SimpleGraph.edist_comm]
                exact hc_le y₂.1
              exact add_le_add (hc_le y₁.1) (add_le_add le_rfl hy₂)
          _ = (schreierGraph S X).edist (c +ᵥ y₁.1) (c +ᵥ y₂.1) + ((2 * D : ℕ) : ℕ∞) := by
              simp only [Nat.cast_mul, Nat.cast_ofNat]
              rw [two_mul]
              ac_rfl
      rw [hdist_fy, hdist_y]
      constructor
      · simp only [ENNReal.coe_one, one_mul, ENNReal.coe_natCast]
        exact le_trans (ENat.toENNReal_mono hle_fwd) le_self_add
      · simp only [ENNReal.coe_one, one_mul, ENNReal.coe_natCast]
        have hm := ENat.toENNReal_mono hle_bwd
        rw [ENat.toENNReal_add, ENat.toENNReal_coe] at hm
        exact hm
    · obtain ⟨x, _, hxz⟩ := z.2
      refine ⟨⟨x, trivial⟩, ?_⟩
      have hsub : (⟨c +ᵥ x, ⟨x, trivial, rfl⟩⟩ : cX) = z := Subtype.ext hxz
      simp only [ENNReal.coe_zero]
      change ((@schreierGraph M _ S cX (subtypeAddAction cX hInvC)).edist
        ⟨c +ᵥ x, ⟨x, trivial, rfl⟩⟩ z).toENNReal ≤ 0
      rw [hsub]
      simp
  exact @IsQuasiIsometric.trans X (Set.univ : Set X) cX instX instU instC hUniv hImg

end QuasiIsometryHelpers

section CancellationReduction

/-- The cancellative quotient $\mathrm{im}(M \to M^{\mathrm{gp}})$ of an additive
commutative monoid $M$ inside its Grothendieck group (Corollary 4.3). -/
def cancellativeQuotient (M : Type*) [AddCommMonoid M] :
    AddSubmonoid (Algebra.GrothendieckAddGroup M) :=
  AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := M))

/-- Definitional characterization of `cancellativeQuotient`. -/
lemma cancellativeQuotient_def (M : Type*) [AddCommMonoid M] :
    cancellativeQuotient M = AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := M)) :=
  rfl

private lemma of_eq_of_iff_exists_add {M : Type*} [AddCommMonoid M] (a b : M) :
    Algebra.GrothendieckAddGroup.of a = Algebra.GrothendieckAddGroup.of b ↔
      ∃ u : M, a + u = b + u := by
  change AddLocalization.mk a (0 : (⊤ : AddSubmonoid M)) =
      AddLocalization.mk b (0 : (⊤ : AddSubmonoid M)) ↔
    ∃ u : M, a + u = b + u
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
  simp only [ZeroMemClass.coe_zero, add_zero, Subtype.exists, AddSubmonoid.mem_top,
    exists_true_left, add_comm]

private noncomputable def cancellativeClosureBotEquiv (M : Type*) [AddCommMonoid M] :
    (cancellativeClosure (⊥ : AddCon M)).Quotient ≃+ cancellativeQuotient M := by
  let f : (cancellativeClosure (⊥ : AddCon M)).Quotient →+ cancellativeQuotient M :=
    AddCon.lift (cancellativeClosure (⊥ : AddCon M))
      (Algebra.GrothendieckAddGroup.of (M := M)).mrangeRestrict
      (fun a b hab ↦ Subtype.ext ((of_eq_of_iff_exists_add a b).mpr hab))
  refine
    { toFun := f
      invFun := fun y ↦ (cancellativeClosure (⊥ : AddCon M)).mk' (Classical.choose y.2)
      left_inv := fun q ↦ by
        obtain ⟨a, rfl⟩ := (cancellativeClosure (⊥ : AddCon M)).mk'_surjective q
        apply Quotient.sound
        change ∃ u : M, Classical.choose
          (⟨a, rfl⟩ : Algebra.GrothendieckAddGroup.of a ∈ cancellativeQuotient M) + u = a + u
        rw [← of_eq_of_iff_exists_add]
        exact Classical.choose_spec
          (⟨a, rfl⟩ : Algebra.GrothendieckAddGroup.of a ∈ cancellativeQuotient M)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2)
      map_add' := f.map_add }

private noncomputable def grothendieckAddGroupCancellativeQuotientEquiv (M : Type*)
    [AddCommMonoid M] :
    Algebra.GrothendieckAddGroup (cancellativeQuotient M) ≃+ Algebra.GrothendieckAddGroup M := by
  let ι : M →+ Algebra.GrothendieckAddGroup M := Algebra.GrothendieckAddGroup.of
  let ιQ : cancellativeQuotient M →+ Algebra.GrothendieckAddGroup (cancellativeQuotient M) :=
    Algebra.GrothendieckAddGroup.of
  let r : M →+ cancellativeQuotient M := ι.mrangeRestrict
  let toF :
      Algebra.GrothendieckAddGroup (cancellativeQuotient M) →+ Algebra.GrothendieckAddGroup M :=
    Algebra.GrothendieckAddGroup.lift (cancellativeQuotient M).subtype
  let invF :
      Algebra.GrothendieckAddGroup M →+ Algebra.GrothendieckAddGroup (cancellativeQuotient M) :=
    Algebra.GrothendieckAddGroup.lift (ιQ.comp r)
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun w ↦ by
        have hcomp : invF.comp toF = AddMonoidHom.id _ := by
          apply Algebra.GrothendieckAddGroup.lift.symm.injective
          ext y
          obtain ⟨a, ha⟩ := y.2
          have hy : y = r a := Subtype.ext ha.symm
          rw [hy]
          change invF (toF (ιQ (r a))) = ιQ (r a)
          dsimp only [toF, invF]
          rw [Algebra.GrothendieckAddGroup.lift_apply_of]
          change Algebra.GrothendieckAddGroup.lift (ιQ.comp r) (ι a) = ιQ (r a)
          rw [Algebra.GrothendieckAddGroup.lift_apply_of]
          rfl
        exact DFunLike.congr_fun hcomp w
      right_inv := fun z ↦ by
        have hcomp : toF.comp invF = AddMonoidHom.id _ := by
          apply Algebra.GrothendieckAddGroup.lift.symm.injective
          ext a
          change toF (invF (ι a)) = ι a
          dsimp only [toF, invF]
          rw [Algebra.GrothendieckAddGroup.lift_apply_of, AddMonoidHom.comp_apply,
            Algebra.GrothendieckAddGroup.lift_apply_of]
          rfl
        exact DFunLike.congr_fun hcomp z
      map_add' := toF.map_add }

/-- **Cancellation reduction** (Corollary 4.3): every bounded-to-one action of a finitely
generated commutative monoid $M$ is quasi-isometric to a bounded-to-one action of the finitely
generated cancellative monoid $\mathrm{im}(M \to M^{\mathrm{gp}})$, which has rank
$\mathrm{rank}(M)$. -/
theorem cor_cancellation {M : Type*} {X : Type u} [AddCommMonoid M] [AddAction M X]
    (hM : (⊤ : AddSubmonoid M).FG) (hAct : IsBoundedToOneAction M X) :
    ∃ (Y : Type u) (instY : AddAction (cancellativeQuotient M) Y),
      @IsBoundedToOneAction (cancellativeQuotient M) _ Y instY ∧
      (⊤ : AddSubmonoid (cancellativeQuotient M)).FG ∧
      IsCancelAdd (cancellativeQuotient M) ∧
      AddCommMonoid.grothendieckRank (cancellativeQuotient M) =
        AddCommMonoid.grothendieckRank M ∧
      ∀ (S_M : Finset M) (S_Q : Finset (cancellativeQuotient M)),
        AddSubmonoid.closure (S_M : Set M) = ⊤ →
        AddSubmonoid.closure (S_Q : Set (cancellativeQuotient M)) = ⊤ →
        @IsQuasiIsometric X Y
          (schreierEMetricSpace S_M X)
          (@schreierEMetricSpace (cancellativeQuotient M) _ S_Q Y instY) := by
  classical
  obtain ⟨c, hc⟩ := lem_uniform hM (⊥ : AddCon M)
  let Y : Set X := (fun x : X ↦ c +ᵥ x) '' Set.univ
  let hInvY : ∀ (m : M) {y : X}, y ∈ Y → m +ᵥ y ∈ Y :=
    vaddImage_invariant (fun _ {_} _ ↦ trivial) c
  obtain ⟨instQ₀, _, hbdd₀, hgraph₀, _⟩ :=
    vaddImage_factors_through_cancellativeClosure (A := X) (⊥ : AddCon M)
      (fun a b hab _ ↦ hab ▸ rfl) hc
  let e : (cancellativeClosure (⊥ : AddCon M)).Quotient ≃+ cancellativeQuotient M :=
    cancellativeClosureBotEquiv M
  let instY : AddAction (cancellativeQuotient M) Y :=
    { vadd := fun q y ↦ @VAdd.vadd (cancellativeClosure (⊥ : AddCon M)).Quotient Y
        instQ₀.toVAdd (e.symm q) y
      zero_vadd := fun y ↦ by
        change @VAdd.vadd (cancellativeClosure (⊥ : AddCon M)).Quotient Y
          instQ₀.toVAdd (e.symm 0) y = y
        rw [map_zero]
        exact instQ₀.zero_vadd y
      add_vadd := fun q₁ q₂ y ↦ by
        change @VAdd.vadd (cancellativeClosure (⊥ : AddCon M)).Quotient Y
          instQ₀.toVAdd (e.symm (q₁ + q₂)) y =
          @VAdd.vadd (cancellativeClosure (⊥ : AddCon M)).Quotient Y
            instQ₀.toVAdd (e.symm q₁)
            (@VAdd.vadd (cancellativeClosure (⊥ : AddCon M)).Quotient Y
              instQ₀.toVAdd (e.symm q₂) y)
        rw [map_add]
        exact instQ₀.add_vadd (e.symm q₁) (e.symm q₂) y }
  have hbddY : @IsBoundedToOneAction (cancellativeQuotient M) _ Y instY := by
    have hbdd₀' := hbdd₀ hAct
    intro q
    exact hbdd₀' (e.symm q)
  have hFG_Q : (⊤ : AddSubmonoid (cancellativeQuotient M)).FG := by
    obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hM
    refine AddSubmonoid.isAddFG_iff.mpr
      ⟨S.image (Algebra.GrothendieckAddGroup.of (M := M)).mrangeRestrict,
        addSubmonoid_closure_image_eq_top
          (Algebra.GrothendieckAddGroup.of (M := M)).mrangeRestrict
          (AddMonoidHom.mrangeRestrict_surjective _) hS⟩
  have hrank :
      AddCommMonoid.grothendieckRank (cancellativeQuotient M) =
        AddCommMonoid.grothendieckRank M := by
    rw [AddCommMonoid.grothendieckRank_def, AddCommMonoid.grothendieckRank_def]
    exact AddCommGroup.ratRank_congr (grothendieckAddGroupCancellativeQuotientEquiv M)
  refine ⟨↥Y, instY, hbddY, hFG_Q, inferInstance, hrank, fun S_M S_Q hS_M hS_Q ↦ ?_⟩
  let instX : PseudoEMetricSpace X := schreierEMetricSpace S_M X
  let instYSub : PseudoEMetricSpace Y :=
    @schreierEMetricSpace M _ S_M Y (subtypeAddAction Y hInvY)
  let instYQ : PseudoEMetricSpace Y :=
    @schreierEMetricSpace (cancellativeQuotient M) _ S_Q Y instY
  have hqi₁ : @IsQuasiIsometric X Y instX instYSub :=
    isEMetricQuasiIsometric_univ_of_vaddImage S_M (hS_M ▸ trivial)
  have hqi₂ : @IsQuasiIsometric Y Y instYSub instYQ := by
    have hqi₂a :
        @IsQuasiIsometric Y Y
          (@schreierEMetricSpace (cancellativeClosure (⊥ : AddCon M)).Quotient _
            (S_M.image (cancellativeClosure (⊥ : AddCon M)).mk') Y instQ₀)
          instYQ :=
      isEMetricQuasiIsometric_of_addEquiv e instQ₀ instY
        (fun _ _ ↦ by
          change @VAdd.vadd (cancellativeClosure (⊥ : AddCon M)).Quotient Y instQ₀.toVAdd
            (e.symm (e _)) _ = _
          rw [e.symm_apply_apply])
        (S_M.image (cancellativeClosure (⊥ : AddCon M)).mk') S_Q
        (addSubmonoid_closure_image_eq_top (cancellativeClosure (⊥ : AddCon M)).mk'
          (cancellativeClosure (⊥ : AddCon M)).mk'_surjective hS_M) hS_Q
    have hgraph_eq :
        @schreierGraph (cancellativeClosure (⊥ : AddCon M)).Quotient _
          (S_M.image (cancellativeClosure (⊥ : AddCon M)).mk') Y instQ₀ =
        @schreierGraph M _ S_M Y (subtypeAddAction Y hInvY) :=
      hgraph₀ S_M (S_M.image (cancellativeClosure (⊥ : AddCon M)).mk') Finset.coe_image
    have hmet_eq :
        @schreierEMetricSpace (cancellativeClosure (⊥ : AddCon M)).Quotient _
          (S_M.image (cancellativeClosure (⊥ : AddCon M)).mk') Y instQ₀ = instYSub := by
      ext y₁ y₂
      change ((@schreierGraph (cancellativeClosure (⊥ : AddCon M)).Quotient _
          (S_M.image (cancellativeClosure (⊥ : AddCon M)).mk') Y instQ₀).edist y₁ y₂).toENNReal =
        ((@schreierGraph M _ S_M Y (subtypeAddAction Y hInvY)).edist y₁ y₂).toENNReal
      rw [hgraph_eq]
    rw [← hmet_eq]
    exact hqi₂a
  exact @IsQuasiIsometric.trans X Y Y instX instYSub instYQ hqi₁ hqi₂

end CancellationReduction

section RankLoweringCollision

/-- The collision locus $A_{p,q} = \{x \in X : p +ᵥ x = q +ᵥ x\}$ for $p, q \in P$
(Lemma 4.4). -/
def collisionSet {P : Type*} [AddCommMonoid P] (X : Type*) [AddAction P X] (p q : P) : Set X :=
  {x : X | p +ᵥ x = q +ᵥ x}

/-- Definitional characterization of `collisionSet`. -/
lemma collisionSet_def {P : Type*} [AddCommMonoid P] (X : Type*) [AddAction P X] (p q : P) :
    collisionSet X p q = {x : X | p +ᵥ x = q +ᵥ x} :=
  rfl

/-- Characterization of membership in `collisionSet X p q`. -/
@[simp]
lemma mem_collisionSet {P : Type*} [AddCommMonoid P] (X : Type*) [AddAction P X] (p q : P)
    (x : X) : x ∈ collisionSet X p q ↔ p +ᵥ x = q +ᵥ x :=
  Iff.rfl

/-- The collision locus $A_{p,q}$ is $P$-invariant under any commutative monoid action
$P \curvearrowright X$. -/
theorem collisionSet_invariant {P : Type*} [AddCommMonoid P] (X : Type*) [AddAction P X]
    (p q : P) :
    ∀ (m : P) {x : X}, x ∈ collisionSet X p q → m +ᵥ x ∈ collisionSet X p q := by
  intro m x hx
  simp only [mem_collisionSet] at hx ⊢
  calc p +ᵥ (m +ᵥ x) = (p + m) +ᵥ x := (add_vadd p m x).symm
    _ = (m + p) +ᵥ x := by rw [add_comm]
    _ = m +ᵥ (p +ᵥ x) := add_vadd m p x
    _ = m +ᵥ (q +ᵥ x) := by rw [hx]
    _ = (m + q) +ᵥ x := (add_vadd m q x).symm
    _ = (q + m) +ᵥ x := by rw [add_comm]
    _ = q +ᵥ (m +ᵥ x) := add_vadd q m x

/-- The quotient monoid
$Q_{p,q} = \mathrm{im}(P \to \Gamma / \mathbb{Z}(\iota(p) - \iota(q)))$ obtained by
imposing the collision relation $p = q$ (Lemma 4.4, Equation `\eqref{eq:collision-monoid}`). -/
def collisionQuotient {P : Type*} [AddCommMonoid P] (p q : P) :
    AddSubmonoid
      (Algebra.GrothendieckAddGroup P ⧸
        AddSubgroup.zmultiples
          (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q)) :=
  AddMonoidHom.mrange
    ((QuotientAddGroup.mk'
        (AddSubgroup.zmultiples
          (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q))).comp
      (Algebra.GrothendieckAddGroup.of (M := P)))

/-- Definitional characterization of `collisionQuotient`. -/
lemma collisionQuotient_def {P : Type*} [AddCommMonoid P] (p q : P) :
    collisionQuotient p q =
      AddMonoidHom.mrange
        ((QuotientAddGroup.mk'
            (AddSubgroup.zmultiples
              (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q))).comp
          (Algebra.GrothendieckAddGroup.of (M := P))) :=
  rfl

private inductive CollisionRel {P : Type*} [AddCommMonoid P] (p q : P) : P → P → Prop
  | gen : CollisionRel p q p q
  | refl (a : P) : CollisionRel p q a a
  | symm {a b : P} : CollisionRel p q a b → CollisionRel p q b a
  | trans {a b c : P} : CollisionRel p q a b → CollisionRel p q b c → CollisionRel p q a c
  | add {a₁ a₂ b₁ b₂ : P} :
      CollisionRel p q a₁ a₂ → CollisionRel p q b₁ b₂ → CollisionRel p q (a₁ + b₁) (a₂ + b₂)

private def collisionAddCon {P : Type*} [AddCommMonoid P] (p q : P) : AddCon P where
  r := CollisionRel p q
  iseqv := ⟨CollisionRel.refl, CollisionRel.symm, CollisionRel.trans⟩
  add' := CollisionRel.add

private lemma collisionAddCon_vadd_eq {P X : Type*} [AddCommMonoid P] [AddAction P X] (p q : P)
    {a b : P} (hab : collisionAddCon p q a b) (y : collisionSet X p q) :
    @VAdd.vadd P (collisionSet X p q)
        (subtypeAddAction (collisionSet X p q) (collisionSet_invariant X p q)).toVAdd a y =
      @VAdd.vadd P (collisionSet X p q)
        (subtypeAddAction (collisionSet X p q) (collisionSet_invariant X p q)).toVAdd b y := by
  let instA : AddAction P (collisionSet X p q) :=
    subtypeAddAction (collisionSet X p q) (collisionSet_invariant X p q)
  change @VAdd.vadd P (collisionSet X p q) instA.toVAdd a y =
    @VAdd.vadd P (collisionSet X p q) instA.toVAdd b y
  induction hab generalizing y with
  | gen => exact Subtype.ext y.2
  | refl _ => rfl
  | symm _ ih => exact (ih y).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ y).trans (ih₂ y)
  | add _ _ ih₁ ih₂ =>
    calc @VAdd.vadd P (collisionSet X p q) instA.toVAdd (_ + _) y
        = @VAdd.vadd P (collisionSet X p q) instA.toVAdd _
            (@VAdd.vadd P (collisionSet X p q) instA.toVAdd _ y) := instA.add_vadd _ _ y
      _ = @VAdd.vadd P (collisionSet X p q) instA.toVAdd _
            (@VAdd.vadd P (collisionSet X p q) instA.toVAdd _ y) :=
          congrArg (@VAdd.vadd P (collisionSet X p q) instA.toVAdd _) (ih₂ y)
      _ = @VAdd.vadd P (collisionSet X p q) instA.toVAdd _
            (@VAdd.vadd P (collisionSet X p q) instA.toVAdd _ y) := ih₁ _
      _ = @VAdd.vadd P (collisionSet X p q) instA.toVAdd (_ + _) y :=
            (instA.add_vadd _ _ y).symm

private lemma cancellativeClosure_collisionAddCon_iff {P : Type*} [AddCommMonoid P] [IsCancelAdd P]
    (p q a b : P) :
    cancellativeClosure (collisionAddCon p q) a b ↔
      ((QuotientAddGroup.mk'
          (AddSubgroup.zmultiples
            (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q))).comp
        (Algebra.GrothendieckAddGroup.of (M := P))) a =
      ((QuotientAddGroup.mk'
          (AddSubgroup.zmultiples
            (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q))).comp
        (Algebra.GrothendieckAddGroup.of (M := P))) b := by
  let K := AddSubgroup.zmultiples
    (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q)
  let π : P →+ Algebra.GrothendieckAddGroup P ⧸ K :=
    (QuotientAddGroup.mk' K).comp (Algebra.GrothendieckAddGroup.of (M := P))
  have hπpq : π p = π q := by
    change QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of p) =
      QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)
    rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub]
    exact AddSubgroup.neg_mem K (AddSubgroup.mem_zmultiples _)
  constructor
  · rintro ⟨u, hu⟩
    have hπ_rel : ∀ {x y : P}, CollisionRel p q x y → π x = π y := by
      intro x y hxy
      induction hxy with
      | gen => exact hπpq
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    have hπ_au : π (a + u) = π (b + u) := hπ_rel hu
    rw [map_add, map_add] at hπ_au
    exact add_right_cancel hπ_au
  · intro hπ
    change QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of a) =
      QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of b) at hπ
    rw [QuotientAddGroup.eq, neg_add_eq_sub] at hπ
    have hπ' : Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b ∈ K := by
      rw [← neg_sub] at hπ
      exact (AddSubgroup.neg_mem_iff K).mp hπ
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hπ'
    have hnsmul_rel : ∀ (n : ℕ) {x y : P}, CollisionRel p q x y →
        CollisionRel p q (n • x) (n • y) := by
      intro n x y hxy
      induction n with
      | zero => simpa using CollisionRel.refl (0 : P)
      | succ n ih =>
        rw [succ_nsmul, succ_nsmul]
        exact CollisionRel.add ih hxy
    have hdiff : ∀ (m n : ℕ),
        k = (m : ℤ) - (n : ℤ) → cancellativeClosure (collisionAddCon p q) a b := by
      intro m n hmn
      have hgp :
          Algebra.GrothendieckAddGroup.of (a + (m • q + n • p)) =
            Algebra.GrothendieckAddGroup.of (b + (m • p + n • q)) := by
        apply sub_eq_zero.mp
        have hcalc :
            Algebra.GrothendieckAddGroup.of (a + (m • q + n • p)) -
              Algebra.GrothendieckAddGroup.of (b + (m • p + n • q)) =
            (Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b) -
              ((m : ℤ) - (n : ℤ)) •
                (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q) := by
          simp only [map_add, map_nsmul, ← natCast_zsmul, sub_smul, smul_sub]
          abel
        rw [hcalc, ← hmn, hk, sub_self]
      have hmon : a + (m • q + n • p) = b + (m • p + n • q) :=
        Algebra.GrothendieckAddGroup.of_injective hgp
      have hswap : CollisionRel p q (m • p + n • q) (m • q + n • p) :=
        CollisionRel.add (hnsmul_rel m CollisionRel.gen) (hnsmul_rel n CollisionRel.gen).symm
      refine ⟨m • p + n • q, ?_⟩
      have h1 : CollisionRel p q (a + (m • p + n • q)) (a + (m • q + n • p)) :=
        CollisionRel.add (CollisionRel.refl a) hswap
      rwa [hmon] at h1
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · exact hdiff m 0 (by simp)
    · exact hdiff 0 m (by simp)

private noncomputable def cancellativeClosureCollisionEquiv {P : Type*} [AddCommMonoid P]
    [IsCancelAdd P] (p q : P) :
    (cancellativeClosure (collisionAddCon p q)).Quotient ≃+ collisionQuotient p q := by
  let K := AddSubgroup.zmultiples
    (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q)
  let π : P →+ Algebra.GrothendieckAddGroup P ⧸ K :=
    (QuotientAddGroup.mk' K).comp (Algebra.GrothendieckAddGroup.of (M := P))
  let f : (cancellativeClosure (collisionAddCon p q)).Quotient →+ collisionQuotient p q :=
    AddCon.lift (cancellativeClosure (collisionAddCon p q)) π.mrangeRestrict
      (fun a b hab ↦
        Subtype.ext ((cancellativeClosure_collisionAddCon_iff p q a b).mp hab))
  refine
    { toFun := f
      invFun := fun y ↦ (cancellativeClosure (collisionAddCon p q)).mk' (Classical.choose y.2)
      left_inv := fun r ↦ by
        obtain ⟨a, rfl⟩ := (cancellativeClosure (collisionAddCon p q)).mk'_surjective r
        apply Quotient.sound
        change cancellativeClosure (collisionAddCon p q) _ a
        rw [cancellativeClosure_collisionAddCon_iff]
        exact Classical.choose_spec (⟨a, rfl⟩ : π a ∈ collisionQuotient p q)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2)
      map_add' := f.map_add }

/-- **One collision lowers rank — quasi-isometry onto collision quotient** (Lemma 4.4):
for a finitely generated cancellative commutative monoid $P$ acting bounded-to-one on $X$ and
$p, q \in P$, the collision locus $A_{p,q}$ is $P$-invariant and quasi-isometric to a
bounded-to-one action of the finitely generated monoid $Q_{p,q}$. -/
theorem lem_collision {P : Type*} {X : Type u} [AddCommMonoid P] [IsCancelAdd P]
    (hP : (⊤ : AddSubmonoid P).FG) [AddAction P X] (hAct : IsBoundedToOneAction P X) (p q : P) :
    (∀ (m : P) {x : X}, x ∈ collisionSet X p q → m +ᵥ x ∈ collisionSet X p q) ∧
    ∀ (S_P : Finset P) (S_Q : Finset (collisionQuotient p q)),
      AddSubmonoid.closure (S_P : Set P) = ⊤ →
      AddSubmonoid.closure (S_Q : Set (collisionQuotient p q)) = ⊤ →
      ∃ (Y : Type u) (instY : AddAction (collisionQuotient p q) Y),
        @IsBoundedToOneAction (collisionQuotient p q) _ Y instY ∧
        (⊤ : AddSubmonoid (collisionQuotient p q)).FG ∧
        @IsQuasiIsometric (collisionSet X p q) Y
          (@schreierEMetricSpace P _ S_P (collisionSet X p q)
            (subtypeAddAction (collisionSet X p q) (collisionSet_invariant X p q)))
          (@schreierEMetricSpace (collisionQuotient p q) _ S_Q Y instY) := by
  classical
  let A : Set X := collisionSet X p q
  let hInvA : ∀ (m : P) {x : X}, x ∈ A → m +ᵥ x ∈ A := collisionSet_invariant X p q
  let instA : AddAction P A := subtypeAddAction A hInvA
  have hActA : @IsBoundedToOneAction P _ A instA := IsBoundedToOneAction.subtype hAct A hInvA
  let θ : AddCon P := collisionAddCon p q
  obtain ⟨c, hc⟩ := lem_uniform hP θ
  let Y : Set A := (fun y : A ↦ @VAdd.vadd P A instA.toVAdd c y) '' Set.univ
  let hInvY : ∀ (m : P) {y : A}, y ∈ Y →
      @VAdd.vadd P A instA.toVAdd m y ∈ Y :=
    @vaddImage_invariant P A _ instA Set.univ (fun _ {_} _ ↦ trivial) c
  obtain ⟨instQ₀, _, hbdd₀, hgraph₀, _⟩ :=
    @vaddImage_factors_through_cancellativeClosure P A _ instA θ
      (fun a b hab y ↦ collisionAddCon_vadd_eq p q hab y) c hc
  let e : (cancellativeClosure θ).Quotient ≃+ collisionQuotient p q :=
    cancellativeClosureCollisionEquiv p q
  let instY : AddAction (collisionQuotient p q) Y :=
    { vadd := fun r y ↦ @VAdd.vadd (cancellativeClosure θ).Quotient Y
        instQ₀.toVAdd (e.symm r) y
      zero_vadd := fun y ↦ by
        change @VAdd.vadd (cancellativeClosure θ).Quotient Y instQ₀.toVAdd (e.symm 0) y = y
        rw [map_zero]
        exact instQ₀.zero_vadd y
      add_vadd := fun r₁ r₂ y ↦ by
        change @VAdd.vadd (cancellativeClosure θ).Quotient Y
          instQ₀.toVAdd (e.symm (r₁ + r₂)) y =
          @VAdd.vadd (cancellativeClosure θ).Quotient Y
            instQ₀.toVAdd (e.symm r₁)
            (@VAdd.vadd (cancellativeClosure θ).Quotient Y
              instQ₀.toVAdd (e.symm r₂) y)
        rw [map_add]
        exact instQ₀.add_vadd (e.symm r₁) (e.symm r₂) y }
  have hbddY : @IsBoundedToOneAction (collisionQuotient p q) _ Y instY := by
    have hbdd₀' := hbdd₀ hActA
    intro r
    exact hbdd₀' (e.symm r)
  let K := AddSubgroup.zmultiples
    (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q)
  let π : P →+ Algebra.GrothendieckAddGroup P ⧸ K :=
    (QuotientAddGroup.mk' K).comp (Algebra.GrothendieckAddGroup.of (M := P))
  have hFG_Q : (⊤ : AddSubmonoid (collisionQuotient p q)).FG := by
    obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hP
    exact AddSubmonoid.isAddFG_iff.mpr
      ⟨S.image π.mrangeRestrict,
        addSubmonoid_closure_image_eq_top π.mrangeRestrict
          (AddMonoidHom.mrangeRestrict_surjective _) hS⟩
  refine ⟨hInvA, fun S_P S_Q hS_P hS_Q ↦ ⟨↥Y, instY, hbddY, hFG_Q, ?_⟩⟩
  let instAMet : PseudoEMetricSpace A := @schreierEMetricSpace P _ S_P A instA
  let instYSub : PseudoEMetricSpace Y :=
    @schreierEMetricSpace P _ S_P Y (@subtypeAddAction P A _ instA Y hInvY)
  let instYQ : PseudoEMetricSpace Y :=
    @schreierEMetricSpace (collisionQuotient p q) _ S_Q Y instY
  have hqi₁ : @IsQuasiIsometric A Y instAMet instYSub :=
    @isEMetricQuasiIsometric_univ_of_vaddImage P A _ instA S_P c (hS_P ▸ trivial)
  have hqi₂ : @IsQuasiIsometric Y Y instYSub instYQ := by
    have hqi₂a :
        @IsQuasiIsometric Y Y
          (@schreierEMetricSpace (cancellativeClosure θ).Quotient _
            (S_P.image (cancellativeClosure θ).mk') Y instQ₀)
          instYQ :=
      isEMetricQuasiIsometric_of_addEquiv e instQ₀ instY
        (fun _ _ ↦ by
          change @VAdd.vadd (cancellativeClosure θ).Quotient Y instQ₀.toVAdd
            (e.symm (e _)) _ = _
          rw [e.symm_apply_apply])
        (S_P.image (cancellativeClosure θ).mk') S_Q
        (addSubmonoid_closure_image_eq_top (cancellativeClosure θ).mk'
          (cancellativeClosure θ).mk'_surjective hS_P) hS_Q
    have hgraph_eq :
        @schreierGraph (cancellativeClosure θ).Quotient _
          (S_P.image (cancellativeClosure θ).mk') Y instQ₀ =
        @schreierGraph P _ S_P Y (@subtypeAddAction P A _ instA Y hInvY) :=
      hgraph₀ S_P (S_P.image (cancellativeClosure θ).mk') Finset.coe_image
    have hmet_eq :
        @schreierEMetricSpace (cancellativeClosure θ).Quotient _
          (S_P.image (cancellativeClosure θ).mk') Y instQ₀ = instYSub := by
      ext y₁ y₂
      change ((@schreierGraph (cancellativeClosure θ).Quotient _
          (S_P.image (cancellativeClosure θ).mk') Y instQ₀).edist y₁ y₂).toENNReal =
        ((@schreierGraph P _ S_P Y (@subtypeAddAction P A _ instA Y hInvY)).edist y₁ y₂).toENNReal
      rw [hgraph_eq]
    rw [← hmet_eq]
    exact hqi₂a
  exact @IsQuasiIsometric.trans A Y Y instAMet instYSub instYQ hqi₁ hqi₂

private noncomputable def grothendieckAddGroupCollisionQuotientEquiv {P : Type*}
    [AddCommMonoid P] (p q : P) :
    Algebra.GrothendieckAddGroup (collisionQuotient p q) ≃+
      (Algebra.GrothendieckAddGroup P ⧸
        AddSubgroup.zmultiples
          (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q)) := by
  let K : AddSubgroup (Algebra.GrothendieckAddGroup P) :=
    AddSubgroup.zmultiples (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q)
  let π : P →+ Algebra.GrothendieckAddGroup P ⧸ K :=
    (QuotientAddGroup.mk' K).comp Algebra.GrothendieckAddGroup.of
  let r : P →+ collisionQuotient p q := π.mrangeRestrict
  let ιQ : collisionQuotient p q →+ Algebra.GrothendieckAddGroup (collisionQuotient p q) :=
    Algebra.GrothendieckAddGroup.of
  let ψ₀ : Algebra.GrothendieckAddGroup P →+ Algebra.GrothendieckAddGroup (collisionQuotient p q) :=
    Algebra.GrothendieckAddGroup.lift (ιQ.comp r)
  have hK : K ≤ ψ₀.ker := by
    refine AddSubgroup.zmultiples_le.mpr ?_
    rw [AddMonoidHom.mem_ker]
    have hrpq : r p = r q := by
      apply Subtype.ext
      change QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of p) =
        QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)
      rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub]
      exact AddSubgroup.neg_mem K (AddSubgroup.mem_zmultiples _)
    simp only [ψ₀, map_sub, Algebra.GrothendieckAddGroup.lift_apply_of, AddMonoidHom.comp_apply,
      hrpq, sub_self]
  let toF : Algebra.GrothendieckAddGroup (collisionQuotient p q) →+
      Algebra.GrothendieckAddGroup P ⧸ K :=
    Algebra.GrothendieckAddGroup.lift (collisionQuotient p q).subtype
  let invF : (Algebra.GrothendieckAddGroup P ⧸ K) →+
      Algebra.GrothendieckAddGroup (collisionQuotient p q) :=
    QuotientAddGroup.lift K ψ₀ hK
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun w ↦ by
        have hcomp : invF.comp toF = AddMonoidHom.id _ := by
          apply Algebra.GrothendieckAddGroup.lift.symm.injective
          ext y
          obtain ⟨a, ha⟩ := y.2
          have hy : y = r a := Subtype.ext ha.symm
          rw [hy]
          change invF (toF (ιQ (r a))) = ιQ (r a)
          dsimp only [toF, invF]
          rw [Algebra.GrothendieckAddGroup.lift_apply_of]
          change QuotientAddGroup.lift K ψ₀ hK
            (QuotientAddGroup.mk' K (Algebra.GrothendieckAddGroup.of a)) = ιQ (r a)
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk']
          dsimp only [ψ₀]
          rw [Algebra.GrothendieckAddGroup.lift_apply_of]
          rfl
        exact DFunLike.congr_fun hcomp w
      right_inv := fun z ↦ by
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K z
        have hcomp2 : (toF.comp ψ₀) = AddMonoidHom.comp (QuotientAddGroup.mk' K)
            (AddMonoidHom.id _) := by
          apply Algebra.GrothendieckAddGroup.lift.symm.injective
          ext a
          change toF (ψ₀ (Algebra.GrothendieckAddGroup.of a)) =
            QuotientAddGroup.mk' K (Algebra.GrothendieckAddGroup.of a)
          dsimp only [toF, ψ₀]
          rw [Algebra.GrothendieckAddGroup.lift_apply_of, AddMonoidHom.comp_apply,
            Algebra.GrothendieckAddGroup.lift_apply_of]
          rfl
        exact DFunLike.congr_fun hcomp2 g
      map_add' := toF.map_add }

private noncomputable def ratTensorPiIntQuotientEquiv {r : ℕ} (v : Fin r → ℤ) :
    (ℚ ⊗[ℤ] ((Fin r → ℤ) ⧸ AddSubgroup.zmultiples v)) ≃ₗ[ℚ]
      ((Fin r → ℚ) ⧸ Submodule.span ℚ ({fun i ↦ (v i : ℚ)} : Set (Fin r → ℚ))) := by
  let H : AddSubgroup (Fin r → ℤ) := AddSubgroup.zmultiples v
  let vQ : Fin r → ℚ := fun i ↦ (v i : ℚ)
  let L : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ ({vQ} : Set (Fin r → ℚ))
  let Φ_base : ℚ →ₗ[ℤ] ((Fin r → ℤ) →ₗ[ℤ] (Fin r → ℚ) ⧸ L) :=
    { toFun := fun q ↦
        { toFun := fun g ↦ Submodule.Quotient.mk (fun i ↦ q * (g i : ℚ))
          map_add' := fun g₁ g₂ ↦ by
            apply (Submodule.Quotient.eq L).mpr
            convert L.zero_mem using 1
            ext i
            simp [mul_add]
          map_smul' := fun n g ↦ by
            apply (Submodule.Quotient.eq L).mpr
            convert L.zero_mem using 1
            ext i
            simp [mul_left_comm] }
      map_add' := fun q₁ q₂ ↦ by
        ext g
        apply (Submodule.Quotient.eq L).mpr
        convert L.zero_mem using 1
        ext i
        simp [add_mul]
      map_smul' := fun n q ↦ by
        ext g
        apply (Submodule.Quotient.eq L).mpr
        convert L.zero_mem using 1
        ext i
        simp [mul_assoc] }
  let Φ_quot (q : ℚ) : ((Fin r → ℤ) ⧸ H) →+ (Fin r → ℚ) ⧸ L :=
    QuotientAddGroup.lift H (Φ_base q).toAddMonoidHom
      (AddSubgroup.zmultiples_le.mpr (by
        rw [AddMonoidHom.mem_ker]
        change Submodule.Quotient.mk (fun i ↦ q * (v i : ℚ)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have heq : (fun i ↦ q * (v i : ℚ)) = q • vQ := rfl
        rw [heq]
        exact L.smul_mem q (Submodule.subset_span (Set.mem_singleton vQ))))
  let Φ_bilin : ℚ →ₗ[ℤ] (((Fin r → ℤ) ⧸ H) →ₗ[ℤ] (Fin r → ℚ) ⧸ L) :=
    { toFun := fun q ↦ (Φ_quot q).toIntLinearMap
      map_add' := fun q₁ q₂ ↦ by
        ext z
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H z
        exact LinearMap.congr_fun (Φ_base.map_add q₁ q₂) g
      map_smul' := fun n q ↦ by
        ext z
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H z
        exact LinearMap.congr_fun (Φ_base.map_smul n q) g }
  let Φ₀ : (ℚ ⊗[ℤ] ((Fin r → ℤ) ⧸ H)) →ₗ[ℤ] (Fin r → ℚ) ⧸ L :=
    TensorProduct.lift Φ_bilin
  let Φ : (ℚ ⊗[ℤ] ((Fin r → ℤ) ⧸ H)) →ₗ[ℚ] (Fin r → ℚ) ⧸ L :=
    { toFun := Φ₀
      map_add' := Φ₀.map_add
      map_smul' := fun c t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul q z =>
          obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H z
          change Submodule.Quotient.mk (fun i ↦ (c * q) * (g i : ℚ)) =
            c • Submodule.Quotient.mk (fun i ↦ q * (g i : ℚ))
          apply (Submodule.Quotient.eq L).mpr
          convert L.zero_mem using 1
          ext i
          simp [mul_assoc]
        | add t₁ t₂ ih₁ ih₂ =>
          rw [smul_add c t₁ t₂, Φ₀.map_add, ih₁, ih₂, ← smul_add, Φ₀.map_add t₁ t₂] }
  let Ψ₀ : (Fin r → ℚ) →ₗ[ℚ] ℚ ⊗[ℤ] ((Fin r → ℤ) ⧸ H) :=
    { toFun := fun w ↦
        ∑ i : Fin r,
          (w i) ⊗ₜ[ℤ] (QuotientAddGroup.mk (Pi.single i (1 : ℤ) : Fin r → ℤ) : (Fin r → ℤ) ⧸ H)
      map_add' := fun w₁ w₂ ↦ by
        simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp [TensorProduct.smul_tmul', Finset.smul_sum] }
  have hΨ₀_vQ : Ψ₀ vQ = 0 := by
    have hterm : ∀ i : Fin r,
        (v i : ℚ) ⊗ₜ[ℤ]
            (QuotientAddGroup.mk (Pi.single i (1 : ℤ) : Fin r → ℤ) : (Fin r → ℤ) ⧸ H) =
          (1 : ℚ) ⊗ₜ[ℤ]
            (QuotientAddGroup.mk ((v i : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ)) :
              (Fin r → ℤ) ⧸ H) := by
      intro i
      have hvi : (v i : ℚ) = (v i : ℤ) • (1 : ℚ) := by simp
      rw [hvi, TensorProduct.smul_tmul]
      rfl
    simp only [Ψ₀, LinearMap.coe_mk, AddHom.coe_mk, vQ, hterm, ← TensorProduct.tmul_sum,
      ← QuotientAddGroup.mk_sum]
    have hsum : (∑ i : Fin r, (v i : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ)) = v := by
      ext j
      simp [Pi.single_apply]
    rw [hsum]
    have hv0 : (QuotientAddGroup.mk v : (Fin r → ℤ) ⧸ H) = 0 :=
      (QuotientAddGroup.eq_zero_iff v).mpr (AddSubgroup.mem_zmultiples v)
    rw [hv0, TensorProduct.tmul_zero]
  have hL : L ≤ LinearMap.ker Ψ₀ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hΨ₀_vQ)
  let Ψ : ((Fin r → ℚ) ⧸ L) →ₗ[ℚ] ℚ ⊗[ℤ] ((Fin r → ℤ) ⧸ H) :=
    Submodule.liftQ L Ψ₀ hL
  refine LinearEquiv.ofLinearMap Φ Ψ ?_ ?_
  · refine Submodule.linearMap_qext L (LinearMap.ext fun w ↦ ?_)
    have hΦ_tmul : ∀ (q : ℚ) (g : Fin r → ℤ),
        Φ (q ⊗ₜ[ℤ] (QuotientAddGroup.mk g : (Fin r → ℤ) ⧸ H)) =
          Submodule.mkQ L (fun j ↦ q * (g j : ℚ)) := fun _ _ ↦ rfl
    change Φ (Ψ (Submodule.mkQ L w)) = Submodule.mkQ L w
    have hlift : Ψ (Submodule.mkQ L w) = Ψ₀ w := rfl
    rw [hlift]
    change Φ (∑ i : Fin r,
      (w i) ⊗ₜ[ℤ] (QuotientAddGroup.mk (Pi.single i (1 : ℤ) : Fin r → ℤ) : (Fin r → ℤ) ⧸ H)) =
      Submodule.mkQ L w
    rw [map_sum]
    simp only [hΦ_tmul]
    rw [← map_sum (Submodule.mkQ L), Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    convert L.zero_mem using 1
    ext j
    simp [Pi.single_apply]
  · refine LinearMap.ext fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul q z =>
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H z
      change ∑ i : Fin r,
          (q * (g i : ℚ)) ⊗ₜ[ℤ]
            (QuotientAddGroup.mk (Pi.single i (1 : ℤ) : Fin r → ℤ) : (Fin r → ℤ) ⧸ H) =
        q ⊗ₜ[ℤ] (QuotientAddGroup.mk g : (Fin r → ℤ) ⧸ H)
      have hterm : ∀ i : Fin r,
          (q * (g i : ℚ)) ⊗ₜ[ℤ]
              (QuotientAddGroup.mk (Pi.single i (1 : ℤ) : Fin r → ℤ) : (Fin r → ℤ) ⧸ H) =
            q ⊗ₜ[ℤ]
              (QuotientAddGroup.mk ((g i : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ)) :
                (Fin r → ℤ) ⧸ H) := by
        intro i
        have hgi : q * (g i : ℚ) = (g i : ℤ) • q := by
          rw [zsmul_eq_mul, mul_comm]
        rw [hgi, TensorProduct.smul_tmul]
        rfl
      simp only [hterm, ← TensorProduct.tmul_sum, ← QuotientAddGroup.mk_sum]
      have hsum : (∑ i : Fin r, (g i : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ)) = g := by
        ext j
        simp [Pi.single_apply]
      rw [hsum]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]

/-- **One collision lowers rank — rank drop for free Grothendieck groups** (Lemma 4.4):
if $P$ is a cancellative commutative monoid with $\mathrm{Gp}(P) \simeq_+ \mathbb{Z}^r$ and
$p \ne q$ in $P$, then $\mathrm{rank}(Q_{p,q}) = r - 1$. -/
theorem grothendieckRank_collisionQuotient_of_equiv_pi_int {P : Type*} [AddCommMonoid P]
    [IsCancelAdd P] {r : ℕ} (e : Algebra.GrothendieckAddGroup P ≃+ (Fin r → ℤ))
    {p q : P} (hpq : p ≠ q) :
    AddCommMonoid.grothendieckRank (collisionQuotient p q) = r - 1 := by
  let K := AddSubgroup.zmultiples
    (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q)
  let v : Fin r → ℤ :=
    e (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hsub0 :
        Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q = 0 :=
      e.injective (hv0.trans (map_zero e).symm)
    exact hpq (Algebra.GrothendieckAddGroup.of_injective (sub_eq_zero.mp hsub0))
  have hmapK : K.map e.toAddMonoidHom = AddSubgroup.zmultiples v := by
    ext x
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, AddSubgroup.mem_zmultiples_iff, K,
      v]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, (map_zsmul e k _).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k • (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q),
        ⟨k, rfl⟩, map_zsmul e k _⟩
  let eQuot :
      (Algebra.GrothendieckAddGroup P ⧸ K) ≃+ ((Fin r → ℤ) ⧸ AddSubgroup.zmultiples v) :=
    QuotientAddGroup.congr K (AddSubgroup.zmultiples v) e hmapK
  have hrank_eq :
      AddCommMonoid.grothendieckRank (collisionQuotient p q) =
        AddCommGroup.ratRank ((Fin r → ℤ) ⧸ AddSubgroup.zmultiples v) := by
    rw [AddCommMonoid.grothendieckRank_def]
    exact AddCommGroup.ratRank_congr
      ((grothendieckAddGroupCollisionQuotientEquiv p q).trans eQuot)
  rw [hrank_eq, AddCommGroup.ratRank_def, (ratTensorPiIntQuotientEquiv v).finrank_eq]
  let vQ : Fin r → ℚ := fun i ↦ (v i : ℚ)
  let L : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ ({vQ} : Set (Fin r → ℚ))
  have hvQ_ne : vQ ≠ 0 := by
    intro hvQ0
    apply hv_ne
    ext i
    have hi := congrFun hvQ0 i
    exact Int.cast_eq_zero.mp hi
  have hfinL : Module.finrank ℚ L = 1 := finrank_span_singleton hvQ_ne
  have htot := Submodule.finrank_quotient_add_finrank L
  rw [hfinL, Module.finrank_fin_fun] at htot
  change Module.finrank ℚ ((Fin r → ℚ) ⧸ L) = r - 1
  omega

end RankLoweringCollision

end Papers.arxiv_2609_17177
