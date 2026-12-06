module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Bautista-Ramos, "Unbounded
   log-concavity breaks in independence polynomials of spherically symmetric trees",
   arXiv:2610.04172 (v2), https://arxiv.org/abs/2610.04172. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.AsymptoticDioid
public import PaperLib.Combinatorics.Domination.IndependenceRecurrence
public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure

import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Core Definitions and Foundational Algebra for `T(2^m 1^n)`

This module establishes the shared definitions and foundational algebraic lemmas for the
formalization of César Bautista-Ramos, "Unbounded log-concavity breaks in independence polynomials
of spherically symmetric trees" (`arXiv:2610.04172v2`):

1. **Spherically symmetric trees `T(2^m 1^n)`**: the rooted spherical symmetry predicate
   `IsSphericallySymmetricRooted`, the branching sequence `treeBranchingSeq m n`, the finite
   vertex type `Tree2m1nVertex m n` with `DecidableEq` and `Fintype` instances, the tree
   `sphericallySymmetricTree2m1n m n`, and its natural independence polynomial `treeIndepPoly m n`
   ($t_{m,n}$).
2. **Dioid `ThetaDioid⟦X⟧`, absorption order, scale powers, and Bourne congruence**:
   `DioidSeries`, the absorption rules of Proposition 1 (`absorb_iff_add_eq`,
   `absorb_add_right_and_mul_right`, `absorb_add_and_mul`, `absorb_of_eq_add`,
   `add_absorb_of_absorb`, `absorb_add_left_of_absorb`), scale powers `kSeries` and `kZPow`, the
   Bourne projection `piModXPow w`, and congruence `ModXPowEq w`.
3. **Jacobsthal numbers, deformed Jacobsthal polynomials, and geometric series `S`**:
   `jacobsthalNum`, parity functions `odParity` and `evParity`, monomials
   `jacobsthalMonomialRaw`, `jacobsthalMonomialPoly`, and `jacobsthalMonomial` ($K_m$), deformed
   Jacobsthal polynomials `deformedJacobsthalRaw`, `deformedJacobsthalPoly`, and
   `deformedJacobsthal` ($p_m$), their disjoint-block coefficient structure, degree formula
   $\deg p_m = J_m - 1$, and the geometric series `geomSeries` ($S$).

All statements hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Polynomial PowerSeries IdemPowerSeries

namespace Papers.arxiv_2610_04172

/-! ### 1. Spherically Symmetric Tree Carrier (`s:defs`) -/

/-- A rooted locally finite simple graph `(G, r)` is *spherically symmetric* if every two
vertices at the same graph distance from `r` have the same degree. -/
def IsSphericallySymmetricRooted {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (r : V) : Prop :=
  ∀ u v : V, G.dist r u = G.dist r v → G.degree u = G.degree v

/-- Definitional unfolding of `IsSphericallySymmetricRooted`. -/
theorem isSphericallySymmetricRooted_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (r : V) :
    IsSphericallySymmetricRooted G r ↔
      ∀ u v : V, G.dist r u = G.dist r v → G.degree u = G.degree v :=
  Iff.rfl

/-- Characterization of `IsSphericallySymmetricRooted`. -/
@[simp, grind =]
theorem isSphericallySymmetricRooted_iff {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (r : V) :
    IsSphericallySymmetricRooted G r ↔
      ∀ u v : V, G.dist r u = G.dist r v → G.degree u = G.degree v :=
  Iff.rfl

/-- Levelwise child-count sequence for `T(2^m 1^n)`: vertices at depth `< m` have `2` children,
vertices at depth `m ≤ d < m + n` have `1` child, and leaves at depth `m + n` have `0`. -/
def treeBranchingSeq (m n d : ℕ) : ℕ :=
  if d < m then 2 else if d < m + n then 1 else 0

/-- Definitional unfolding of `treeBranchingSeq`. -/
theorem treeBranchingSeq_def (m n : ℕ) :
    treeBranchingSeq m n = fun d ↦ if d < m then 2 else if d < m + n then 1 else 0 := by
  ext d
  simp only [treeBranchingSeq]

/-- Applied evaluation of `treeBranchingSeq`. -/
@[simp, grind =]
theorem treeBranchingSeq_apply (m n d : ℕ) :
    treeBranchingSeq m n d = if d < m then 2 else if d < m + n then 1 else 0 := by
  simp only [treeBranchingSeq]

/-- On levels strictly above `m`, `treeBranchingSeq m n d = 2`. -/
theorem treeBranchingSeq_of_lt_left {m n d : ℕ} (hd : d < m) :
    treeBranchingSeq m n d = 2 := by
  simp [hd]

/-- On the pending-path levels `m ≤ d < m + n`, `treeBranchingSeq m n d = 1`. -/
theorem treeBranchingSeq_of_ge_of_lt {m n d : ℕ} (hm : m ≤ d) (hd : d < m + n) :
    treeBranchingSeq m n d = 1 := by
  have hnot : ¬ d < m := Nat.not_lt.mpr hm
  simp [hnot, hd]

/-- At or beyond depth `m + n`, `treeBranchingSeq m n d = 0`. -/
theorem treeBranchingSeq_of_ge {m n d : ℕ} (hd : m + n ≤ d) :
    treeBranchingSeq m n d = 0 := by
  have h1 : ¬ d < m := by omega
  have h2 : ¬ d < m + n := Nat.not_lt.mpr hd
  simp [h1, h2]

/-- Every levelwise child count of `treeBranchingSeq m n` is at most `2`. -/
theorem treeBranchingSeq_le_two (m n d : ℕ) : treeBranchingSeq m n d ≤ 2 := by
  simp only [treeBranchingSeq_apply]
  split_ifs <;> omega

/-- Shifting `m = 0` gives the linear path branching sequence `d ↦ if d < n then 1 else 0`. -/
theorem treeBranchingSeq_zero_left (n d : ℕ) :
    treeBranchingSeq 0 n d = if d < n then 1 else 0 := by
  simp

/-- Advancing both `m` and depth `d` by `1` preserves `treeBranchingSeq`. -/
theorem treeBranchingSeq_succ_left_succ (m n d : ℕ) :
    treeBranchingSeq (m + 1) n (d + 1) = treeBranchingSeq m n d := by
  simp only [treeBranchingSeq_apply]
  split_ifs <;> omega

/-- Vertex set of the spherically symmetric tree `T(2^m 1^n)`. -/
abbrev Tree2m1nVertex (m n : ℕ) : Type :=
  SimpleGraph.SphericallySymmetricVertex (treeBranchingSeq m n)

/-- Every vertex coordinate list in `Tree2m1nVertex m n` has length at most `m + n`. -/
theorem Tree2m1nVertex.length_le {m n : ℕ} (v : Tree2m1nVertex m n) :
    v.1.length ≤ m + n := by
  by_contra hlt
  have hge : m + n < v.1.length := Nat.lt_of_not_ge hlt
  have hmem := v.2 (m + n) hge
  rw [treeBranchingSeq_of_ge le_rfl] at hmem
  exact Nat.not_lt_zero _ hmem

/-- Every entry of a vertex coordinate list in `Tree2m1nVertex m n` is strictly less than `2`. -/
theorem Tree2m1nVertex.getElem_lt_two {m n : ℕ} (v : Tree2m1nVertex m n) {i : ℕ}
    (hi : i < v.1.length) : v.1[i] < 2 :=
  lt_of_lt_of_le (v.2 i hi) (treeBranchingSeq_le_two m n i)

/-- Decidable equality on `Tree2m1nVertex m n` inherited from `List ℕ`. -/
instance instDecidableEqTree2m1nVertex (m n : ℕ) : DecidableEq (Tree2m1nVertex m n) :=
  inferInstanceAs (DecidableEq (Subtype _))

/-- Fintype instance on `Tree2m1nVertex m n` via injective encoding into bounded binary tuples. -/
noncomputable instance instFintypeTree2m1nVertex (m n : ℕ) : Fintype (Tree2m1nVertex m n) :=
  let encode : Tree2m1nVertex m n → (k : Fin (m + n + 1)) × (Fin k.val → Fin 2) :=
    fun v ↦ ⟨⟨v.1.length, Nat.lt_succ_of_le (Tree2m1nVertex.length_le v)⟩,
      fun i ↦ ⟨v.1[i.val]'(lt_of_lt_of_le i.isLt le_rfl),
        Tree2m1nVertex.getElem_lt_two v i.isLt⟩⟩
  Fintype.ofInjective encode (by
    intro u v huv
    have hlen : u.1.length = v.1.length :=
      congrArg (fun p : (k : Fin (m + n + 1)) × (Fin k.val → Fin 2) ↦ p.1.val) huv
    have hfun : ∀ (i : ℕ) (hu : i < u.1.length) (hv : i < v.1.length), u.1[i] = v.1[i] := by
      intro i hu hv
      have hEq := congrArg
        (fun p : (k : Fin (m + n + 1)) × (Fin k.val → Fin 2) ↦
          if h : i < p.1.val then (p.2 ⟨i, h⟩).val else 0) huv
      dsimp only [encode] at hEq
      simpa [hu, hv] using hEq
    exact Subtype.ext (List.ext_getElem hlen hfun))

/-- The spherically symmetric tree `T(2^m 1^n)` as a `SimpleGraph` on `Tree2m1nVertex m n`. -/
def sphericallySymmetricTree2m1n (m n : ℕ) : SimpleGraph (Tree2m1nVertex m n) :=
  SimpleGraph.sphericallySymmetricTree (treeBranchingSeq m n)

/-- Definitional unfolding of `sphericallySymmetricTree2m1n`. -/
theorem sphericallySymmetricTree2m1n_def (m n : ℕ) :
    sphericallySymmetricTree2m1n m n =
      SimpleGraph.sphericallySymmetricTree (treeBranchingSeq m n) := by
  simp only [sphericallySymmetricTree2m1n]

/-- Adjacency characterization for `sphericallySymmetricTree2m1n m n`. -/
@[simp, grind =]
theorem sphericallySymmetricTree2m1n_adj {m n : ℕ} {u v : Tree2m1nVertex m n} :
    (sphericallySymmetricTree2m1n m n).Adj u v ↔
      (∃ (k : ℕ) (hk : k < treeBranchingSeq m n u.1.length), v = u.snoc k hk) ∨
        (∃ (k : ℕ) (hk : k < treeBranchingSeq m n v.1.length), u = v.snoc k hk) := by
  rw [sphericallySymmetricTree2m1n_def, SimpleGraph.sphericallySymmetricTree_adj]

/-- `sphericallySymmetricTree2m1n m n` is a tree. -/
theorem isTree_sphericallySymmetricTree2m1n (m n : ℕ) :
    (sphericallySymmetricTree2m1n m n).IsTree := by
  rw [sphericallySymmetricTree2m1n_def]
  exact SimpleGraph.isTree_sphericallySymmetricTree (treeBranchingSeq m n)

/-- `sphericallySymmetricTree2m1n m n` is locally finite. -/
noncomputable instance instLocallyFiniteSphericallySymmetricTree2m1n (m n : ℕ) :
    (sphericallySymmetricTree2m1n m n).LocallyFinite :=
  fun u ↦ by
    rw [sphericallySymmetricTree2m1n_def]
    exact inferInstance

/-- Distance from the root in `sphericallySymmetricTree2m1n m n` equals coordinate list length. -/
@[simp]
theorem dist_root_sphericallySymmetricTree2m1n (m n : ℕ) (v : Tree2m1nVertex m n) :
    (sphericallySymmetricTree2m1n m n).dist
        (SimpleGraph.SphericallySymmetricVertex.root (treeBranchingSeq m n)) v =
      v.1.length := by
  rw [sphericallySymmetricTree2m1n_def]
  exact SimpleGraph.dist_root_sphericallySymmetricTree (treeBranchingSeq m n) v

/-- The natural independence polynomial `t_{m,n} ∈ ℕ[X]` of `T(2^m 1^n)`. -/
noncomputable def treeIndepPoly (m n : ℕ) : ℕ[X] :=
  (sphericallySymmetricTree2m1n m n).natIndependencePolynomial

/-- Definitional unfolding of `treeIndepPoly`. -/
theorem treeIndepPoly_def (m n : ℕ) :
    treeIndepPoly m n = (sphericallySymmetricTree2m1n m n).natIndependencePolynomial := by
  simp only [treeIndepPoly]

/-- Mapping `treeIndepPoly m n` to `ℤ[X]` yields the integer independence polynomial of
`T(2^m 1^n)`. -/
@[simp]
theorem map_intCast_treeIndepPoly (m n : ℕ) :
    (treeIndepPoly m n).map Int.ofNatHom =
      (sphericallySymmetricTree2m1n m n).independencePolynomial := by
  rw [treeIndepPoly_def]
  exact SimpleGraph.map_intCast_natIndependencePolynomial _

/-- Coefficient `k` of `treeIndepPoly m n` counts independent sets of size `k` in `T(2^m 1^n)`. -/
@[simp, grind =]
theorem coeff_treeIndepPoly (m n k : ℕ) :
    (treeIndepPoly m n).coeff k = (sphericallySymmetricTree2m1n m n).indepSetCount k := by
  rw [treeIndepPoly_def]
  exact SimpleGraph.coeff_natIndependencePolynomial _ k

/-- The constant term of `treeIndepPoly m n` is `1`. -/
theorem coeff_zero_treeIndepPoly (m n : ℕ) : (treeIndepPoly m n).coeff 0 = 1 := by
  rw [treeIndepPoly_def]
  exact SimpleGraph.coeff_zero_natIndependencePolynomial _

/-- `treeIndepPoly m n` is nonzero for all `m, n`. -/
theorem treeIndepPoly_ne_zero (m n : ℕ) : treeIndepPoly m n ≠ 0 := by
  rw [treeIndepPoly_def]
  exact SimpleGraph.natIndependencePolynomial_ne_zero _

/-- The natural degree of `treeIndepPoly m n` equals the independence number of `T(2^m 1^n)`. -/
@[simp]
theorem natDegree_treeIndepPoly (m n : ℕ) :
    (treeIndepPoly m n).natDegree = (sphericallySymmetricTree2m1n m n).indepNum := by
  rw [treeIndepPoly_def]
  exact SimpleGraph.natDegree_natIndependencePolynomial _

/-- The natural degree of `(treeIndepPoly m n).reverse` equals the independence number of
`T(2^m 1^n)`. -/
@[simp]
theorem natDegree_reverse_treeIndepPoly (m n : ℕ) :
    (treeIndepPoly m n).reverse.natDegree = (sphericallySymmetricTree2m1n m n).indepNum := by
  rw [treeIndepPoly_def]
  exact SimpleGraph.natDegree_reverse_natIndependencePolynomial _

/-! ### 2. Dioid `ThetaDioid⟦X⟧`, Absorption, Scale Powers & Bourne Quotient -/

/-- Formal power series over the asymptotic `Θ`-dioid `Asymptotics.ThetaDioid`. -/
abbrev DioidSeries : Type := PowerSeries Asymptotics.ThetaDioid

/-- Absorption `p ⊴ q` in `DioidSeries` is the canonical dioid order `p ≤ q`, i.e., `p + q = q`. -/
theorem absorb_iff_add_eq {p q : DioidSeries} : p ≤ q ↔ p + q = q :=
  add_eq_right_iff_le.symm

/-- Proposition 1(1): absorption is preserved by right addition and right multiplication. -/
theorem absorb_add_right_and_mul_right {p q : DioidSeries} (r : DioidSeries) (h : p ≤ q) :
    p + r ≤ q + r ∧ p * r ≤ q * r :=
  ⟨add_le_add_left h r, mul_left_mono h⟩

/-- Proposition 1(2): absorption is compatible with addition and multiplication of pairs. -/
theorem absorb_add_and_mul {p q r s : DioidSeries} (hpq : p ≤ q) (hrs : r ≤ s) :
    p + r ≤ q + s ∧ p * r ≤ q * s :=
  ⟨add_le_add hpq hrs, mul_le_mul' hpq hrs⟩

/-- Proposition 1(3): if `q = p + r`, then `p ≤ q`. -/
theorem absorb_of_eq_add {p q r : DioidSeries} (h : q = p + r) : p ≤ q := by
  subst h
  exact le_self_add

/-- Proposition 1(4): if `p ≤ q` and `r ≤ q`, then `p + r ≤ q`. -/
theorem add_absorb_of_absorb {p q r : DioidSeries} (hp : p ≤ q) (hr : r ≤ q) : p + r ≤ q :=
  add_le hp hr

/-- Proposition 1(5): if `p ≤ q`, then `p ≤ r + q`. -/
theorem absorb_add_left_of_absorb {p q : DioidSeries} (r : DioidSeries) (hpq : p ≤ q) :
    p ≤ r + q :=
  hpq.trans le_add_self

/-- The asymptotic scale element `k` embedded as a constant power series in `DioidSeries`. -/
noncomputable def kSeries : DioidSeries :=
  PowerSeries.C Asymptotics.ThetaDioid.scale

/-- Definitional unfolding of `kSeries`. -/
theorem kSeries_def : kSeries = PowerSeries.C Asymptotics.ThetaDioid.scale := by
  rfl

/-- Integer powers `k ^ z` embedded as constant power series in `DioidSeries`. -/
noncomputable def kZPow (z : ℤ) : DioidSeries :=
  PowerSeries.C (Asymptotics.ThetaDioid.zpowScale z)

/-- Definitional unfolding of `kZPow`. -/
theorem kZPow_def (z : ℤ) : kZPow z = PowerSeries.C (Asymptotics.ThetaDioid.zpowScale z) := by
  rfl

/-- `kZPow 0 = 1`. -/
@[simp]
theorem kZPow_zero : kZPow 0 = 1 := by
  simp [kZPow_def]

/-- `kZPow 1 = kSeries`. -/
@[simp]
theorem kZPow_one : kZPow 1 = kSeries := by
  simp [kZPow_def, kSeries_def]

/-- `kZPow (n : ℤ) = kSeries ^ n`. -/
@[simp]
theorem kZPow_natCast (n : ℕ) : kZPow (n : ℤ) = kSeries ^ n := by
  simp [kZPow_def, kSeries_def, map_pow]

/-- Addition of exponents turns into multiplication of `kZPow`. -/
theorem kZPow_add (a b : ℤ) : kZPow (a + b) = kZPow a * kZPow b := by
  simp [kZPow_def, Asymptotics.ThetaDioid.zpowScale_add]

/-- Subtraction of exponents factors via `kZPow (-b)`. -/
theorem kZPow_sub (a b : ℤ) : kZPow (a - b) = kZPow a * kZPow (-b) := by
  simp [kZPow_def, Asymptotics.ThetaDioid.zpowScale_sub]

/-- Natural powers of `kZPow a` multiply the exponent by `n`. -/
theorem kZPow_pow (a : ℤ) (n : ℕ) : kZPow a ^ n = kZPow (n * a) := by
  simp [kZPow_def, ← map_pow, Asymptotics.ThetaDioid.zpowScale_pow]

/-- Order characterization of `kZPow`. -/
@[simp, grind =]
theorem kZPow_le_kZPow_iff {a b : ℤ} : kZPow a ≤ kZPow b ↔ a ≤ b := by
  simp [kZPow_def]

/-- Equality characterization of `kZPow`. -/
@[simp, grind =]
theorem kZPow_eq_kZPow_iff {a b : ℤ} : kZPow a = kZPow b ↔ a = b := by
  simp [kZPow_def, le_antisymm_iff]

/-- Adding two integer `kSeries` powers absorbs the smaller exponent into the larger. -/
theorem kZPow_add_kZPow_of_le {a b : ℤ} (hab : a ≤ b) : kZPow a + kZPow b = kZPow b := by
  simp [kZPow_def, ← map_add, Asymptotics.ThetaDioid.zpowScale_add_zpowScale_of_le hab]

/-- Every nonnegative power `kSeries ^ n` absorbs `1`. -/
theorem one_le_kSeries_pow (n : ℕ) : (1 : DioidSeries) ≤ kSeries ^ n := by
  simpa [kSeries_def, map_pow] using
    PowerSeries.C_mono (Asymptotics.ThetaDioid.one_le_scale_pow n)

/-- Every nonpositive integer power `kZPow z` is absorbed by `1`. -/
theorem kZPow_le_one_of_nonpos {z : ℤ} (hz : z ≤ 0) : kZPow z ≤ 1 := by
  rw [← kZPow_zero, kZPow_le_kZPow_iff]
  exact hz

/-- The `j`-th coefficient of `kZPow z * p` scales `p.coeff j` by `zpowScale z`. -/
@[simp]
theorem coeff_kZPow_mul (z : ℤ) (p : DioidSeries) (j : ℕ) :
    (kZPow z * p).coeff j = Asymptotics.ThetaDioid.zpowScale z * p.coeff j := by
  rw [kZPow_def, PowerSeries.coeff_C_mul]

/-- The `j`-th coefficient of `kSeries ^ n * p` scales `p.coeff j` by `scale ^ n`. -/
@[simp]
theorem coeff_kSeries_pow_mul (n : ℕ) (p : DioidSeries) (j : ℕ) :
    (kSeries ^ n * p).coeff j = Asymptotics.ThetaDioid.scale ^ n * p.coeff j := by
  rw [kSeries_def, ← map_pow, PowerSeries.coeff_C_mul]

/-- The canonical Bourne quotient projection `π_w : E[[x]] →+* E[[x]] / ⟨x^w⟩`. -/
noncomputable def piModXPow (w : ℕ) :
    DioidSeries →+* (Ideal.span {(PowerSeries.X : DioidSeries) ^ w}).BourneQuotient :=
  Ideal.BourneQuotient.mk _

/-- Definitional unfolding of `piModXPow`. -/
theorem piModXPow_def (w : ℕ) :
    piModXPow w =
      Ideal.BourneQuotient.mk (Ideal.span {(PowerSeries.X : DioidSeries) ^ w}) := by
  rfl

/-- Congruence modulo `x^w` in `DioidSeries` induced by the Bourne projection `piModXPow w`. -/
def ModXPowEq (w : ℕ) (p q : DioidSeries) : Prop :=
  piModXPow w p = piModXPow w q

/-- Definitional unfolding of `ModXPowEq`. -/
theorem modXPowEq_def (w : ℕ) (p q : DioidSeries) :
    ModXPowEq w p q ↔ piModXPow w p = piModXPow w q :=
  Iff.rfl

/-- Characterization of `ModXPowEq w p q`. -/
@[simp, grind =]
theorem modXPowEq_iff (w : ℕ) (p q : DioidSeries) :
    ModXPowEq w p q ↔ piModXPow w p = piModXPow w q :=
  Iff.rfl

/-- Two series in `DioidSeries` are congruent modulo `x^w` iff all coefficients `< w` match. -/
theorem modXPowEq_iff_coeff {w : ℕ} {p q : DioidSeries} :
    ModXPowEq w p q ↔ ∀ j < w, p.coeff j = q.coeff j := by
  rw [modXPowEq_iff, piModXPow_def]
  exact PowerSeries.bourneQuotient_mk_span_X_pow_eq_iff w

/-- Reflexivity of `ModXPowEq w`. -/
theorem ModXPowEq.refl (w : ℕ) (p : DioidSeries) : ModXPowEq w p p := by
  rw [modXPowEq_iff]

/-- Symmetry of `ModXPowEq w`. -/
theorem ModXPowEq.symm {w : ℕ} {p q : DioidSeries} (h : ModXPowEq w p q) : ModXPowEq w q p := by
  rw [modXPowEq_iff] at h ⊢
  exact h.symm

/-- Transitivity of `ModXPowEq w`. -/
theorem ModXPowEq.trans {w : ℕ} {p q r : DioidSeries} (hpq : ModXPowEq w p q)
    (hqr : ModXPowEq w q r) : ModXPowEq w p r := by
  rw [modXPowEq_iff] at hpq hqr ⊢
  exact hpq.trans hqr

/-- Additivity of `ModXPowEq w`. -/
theorem ModXPowEq.add {w : ℕ} {p₁ p₂ q₁ q₂ : DioidSeries} (hp : ModXPowEq w p₁ p₂)
    (hq : ModXPowEq w q₁ q₂) : ModXPowEq w (p₁ + q₁) (p₂ + q₂) := by
  simp only [modXPowEq_iff] at hp hq ⊢
  rw [map_add, map_add, hp, hq]

/-- Multiplicativity of `ModXPowEq w`. -/
theorem ModXPowEq.mul {w : ℕ} {p₁ p₂ q₁ q₂ : DioidSeries} (hp : ModXPowEq w p₁ p₂)
    (hq : ModXPowEq w q₁ q₂) : ModXPowEq w (p₁ * q₁) (p₂ * q₂) := by
  simp only [modXPowEq_iff] at hp hq ⊢
  rw [map_mul, map_mul, hp, hq]

/-- Congruence of powers under `ModXPowEq w`. -/
theorem ModXPowEq.pow {w : ℕ} {p q : DioidSeries} (n : ℕ) (h : ModXPowEq w p q) :
    ModXPowEq w (p ^ n) (q ^ n) := by
  simp only [modXPowEq_iff] at h ⊢
  rw [map_pow, map_pow, h]

/-! ### 3. Jacobsthal Sequence, Parity Functions, Monomials `K_m`, `p_m`, and `S` -/

/-- The Jacobsthal sequence `J_0 = 0`, `J_1 = 1`, `J_{m+2} = J_{m+1} + 2 J_m`. -/
def jacobsthalNum : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => jacobsthalNum (m + 1) + 2 * jacobsthalNum m

/-- Base value `J_0 = 0`. -/
@[simp]
theorem jacobsthalNum_zero : jacobsthalNum 0 = 0 := by
  rfl

/-- Base value `J_1 = 1`. -/
@[simp]
theorem jacobsthalNum_one : jacobsthalNum 1 = 1 := by
  rfl

/-- `J_2 = 1`. -/
theorem jacobsthalNum_two : jacobsthalNum 2 = 1 := by
  rfl

/-- `J_3 = 3`. -/
theorem jacobsthalNum_three : jacobsthalNum 3 = 3 := by
  rfl

/-- `J_4 = 5`. -/
theorem jacobsthalNum_four : jacobsthalNum 4 = 5 := by
  rfl

/-- Inductive step `J_{m+2} = J_{m+1} + 2 J_m`. -/
theorem jacobsthalNum_succ_succ (m : ℕ) :
    jacobsthalNum (m + 2) = jacobsthalNum (m + 1) + 2 * jacobsthalNum m := by
  rfl

/-- Predecessor recurrence `J_m = J_{m-1} + 2 J_{m-2}` for `m ≥ 2`. -/
theorem jacobsthalNum_rec {m : ℕ} (hm : 2 ≤ m) :
    jacobsthalNum m = jacobsthalNum (m - 1) + 2 * jacobsthalNum (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [jacobsthalNum_succ_succ]
  rfl

/-- Integer Binet-type formula `3 * J_m = 2^m - (-1)^m`. -/
theorem three_mul_jacobsthalNum_int (m : ℕ) :
    3 * (jacobsthalNum m : ℤ) = (2 : ℤ) ^ m - (-1 : ℤ) ^ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · norm_num
    · norm_num
    · have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      rw [jacobsthalNum_succ_succ]
      push_cast
      rw [pow_succ (2 : ℤ) (k + 1), pow_succ (2 : ℤ) k,
        pow_succ (-1 : ℤ) (k + 1), pow_succ (-1 : ℤ) k]
      linear_combination hk1 + 2 * hk0

/-- Rational Binet formula `J_m = (2^m - (-1)^m) / 3`. -/
theorem jacobsthalNum_rat (m : ℕ) :
    (jacobsthalNum m : ℚ) = ((2 : ℚ) ^ m - (-1 : ℚ) ^ m) / 3 := by
  have h : (3 : ℚ) * (jacobsthalNum m : ℚ) = (2 : ℚ) ^ m - (-1 : ℚ) ^ m := by
    exact_mod_cast three_mul_jacobsthalNum_int m
  linarith

/-- Sum of consecutive Jacobsthal numbers: `J_{n+1} + J_n = 2^n`. -/
theorem jacobsthalNum_succ_add_self (n : ℕ) :
    jacobsthalNum (n + 1) + jacobsthalNum n = 2 ^ n := by
  have h1 := three_mul_jacobsthalNum_int (n + 1)
  have h0 := three_mul_jacobsthalNum_int n
  zify
  have hsum : 3 * ((jacobsthalNum (n + 1) : ℤ) + (jacobsthalNum n : ℤ)) =
      3 * ((2 : ℤ) ^ n) := by
    calc 3 * ((jacobsthalNum (n + 1) : ℤ) + (jacobsthalNum n : ℤ))
        = 3 * (jacobsthalNum (n + 1) : ℤ) + 3 * (jacobsthalNum n : ℤ) := by ring
      _ = ((2 : ℤ) ^ (n + 1) - (-1 : ℤ) ^ (n + 1)) + ((2 : ℤ) ^ n - (-1 : ℤ) ^ n) := by
          rw [h1, h0]
      _ = 3 * (2 : ℤ) ^ n := by
          rw [pow_succ, pow_succ]
          ring
  linarith

/-- Difference of Jacobsthal numbers two apart: `J_{n+2} - J_n = 2^n`. -/
theorem jacobsthalNum_succ_succ_sub_self (n : ℕ) :
    jacobsthalNum (n + 2) - jacobsthalNum n = 2 ^ n := by
  have h := jacobsthalNum_succ_add_self n
  rw [jacobsthalNum_succ_succ]
  omega

/-- Positivity of `J_m` for `m ≥ 1`. -/
theorem jacobsthalNum_pos {m : ℕ} (hm : 1 ≤ m) : 0 < jacobsthalNum m := by
  rcases m with _ | _ | k
  · omega
  · simp
  · have h := jacobsthalNum_succ_add_self k
    rw [jacobsthalNum_succ_succ]
    have hpow : 0 < 2 ^ k := by positivity
    omega

/-- Monotonicity of the Jacobsthal sequence. -/
theorem jacobsthalNum_mono : Monotone jacobsthalNum := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.mp hab
    subst this; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
      refine (ih hle).trans ?_
      rcases b with _ | k
      · simp
      · rw [jacobsthalNum_succ_succ]
        omega

/-- Strict lower bound `m < J_{m+2}`. -/
theorem lt_jacobsthalNum_add_two (m : ℕ) : m < jacobsthalNum (m + 2) := by
  induction m with
  | zero => simp [jacobsthalNum_two]
  | succ m ih =>
    rw [jacobsthalNum_succ_succ (m + 1)]
    have ih' : m < jacobsthalNum (m + 1 + 1) := ih
    have hm1 : 0 < jacobsthalNum (m + 1) := jacobsthalNum_pos (Nat.succ_pos m)
    omega

/-- Odd-parity indicator `od(m) = m % 2`. -/
def odParity (m : ℕ) : ℕ := m % 2

/-- Even-parity indicator `ev(m) = 1 - od(m)`. -/
def evParity (m : ℕ) : ℕ := 1 - odParity m

/-- Definitional unfolding of `odParity`. -/
theorem odParity_def (m : ℕ) : odParity m = m % 2 := by
  rfl

/-- Definitional unfolding of `evParity`. -/
theorem evParity_def (m : ℕ) : evParity m = 1 - odParity m := by
  rfl

/-- Conditional characterization `odParity m = if Odd m then 1 else 0`. -/
theorem odParity_eq_ite_odd (m : ℕ) : odParity m = if Odd m then 1 else 0 := by
  rw [odParity_def]
  rcases Nat.even_or_odd m with heven | hodd
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd heven (Nat.not_even_iff_odd.mpr h)),
      Nat.even_iff.mp heven]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), Nat.odd_iff.mp hodd]

/-- `odParity m = 1` when `m` is odd. -/
@[simp]
theorem odParity_of_odd {m : ℕ} (hm : Odd m) : odParity m = 1 := by
  rw [odParity_eq_ite_odd, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]

/-- `odParity m = 0` when `m` is even. -/
@[simp]
theorem odParity_of_even {m : ℕ} (hm : Even m) : odParity m = 0 := by
  rw [odParity_eq_ite_odd, ite_eq_right_iff.mpr (fun h ↦ absurd hm (Nat.not_even_iff_odd.mpr h))]

/-- `evParity m = 0` when `m` is odd. -/
@[simp]
theorem evParity_of_odd {m : ℕ} (hm : Odd m) : evParity m = 0 := by
  rw [evParity_def, odParity_of_odd hm]

/-- `evParity m = 1` when `m` is even. -/
@[simp]
theorem evParity_of_even {m : ℕ} (hm : Even m) : evParity m = 1 := by
  rw [evParity_def, odParity_of_even hm]

/-- `odParity m + evParity m = 1` for all `m`. -/
theorem odParity_add_evParity (m : ℕ) : odParity m + evParity m = 1 := by
  rw [evParity_def, odParity_def]
  omega

/-- Raw bivariate monomial `k^(2^m) * x^(J_m)` in `(ℕ[X])[X]`. -/
noncomputable def jacobsthalMonomialRaw (m : ℕ) : (ℕ[X])[X] :=
  Polynomial.C (Polynomial.X ^ (2 ^ m)) * Polynomial.X ^ jacobsthalNum m

/-- Polynomial version of `K_m` in `ThetaDioid[X]`. -/
noncomputable def jacobsthalMonomialPoly (m : ℕ) : Asymptotics.ThetaDioid[X] :=
  Polynomial.C (Asymptotics.ThetaDioid.scale ^ (2 ^ m)) * Polynomial.X ^ jacobsthalNum m

/-- Formal power series `K_m = k^(2^m) * x^(J_m)` in `DioidSeries`. -/
noncomputable def jacobsthalMonomial (m : ℕ) : DioidSeries :=
  kSeries ^ (2 ^ m) * PowerSeries.X ^ jacobsthalNum m

/-- Coercion of `jacobsthalMonomialPoly m` to `DioidSeries` is `jacobsthalMonomial m`. -/
@[simp]
theorem coe_jacobsthalMonomialPoly (m : ℕ) :
    (jacobsthalMonomialPoly m : DioidSeries) = jacobsthalMonomial m := by
  simp [jacobsthalMonomialPoly, jacobsthalMonomial, kSeries_def]

/-- Definitional unfolding of `jacobsthalMonomial`. -/
theorem jacobsthalMonomial_def (m : ℕ) :
    jacobsthalMonomial m = kSeries ^ (2 ^ m) * PowerSeries.X ^ jacobsthalNum m := by
  rfl

/-- Coefficient `j` of `jacobsthalMonomial m`. -/
theorem coeff_jacobsthalMonomial (m j : ℕ) :
    (jacobsthalMonomial m).coeff j =
      if j = jacobsthalNum m then Asymptotics.ThetaDioid.scale ^ (2 ^ m) else 0 := by
  rw [jacobsthalMonomial_def, kSeries_def, ← map_pow, PowerSeries.coeff_C_mul_X_pow]

/-- Multiplicative recurrence `K_m = K_{m-1} * K_{m-2}^2` for `m ≥ 2`. -/
theorem jacobsthalMonomial_rec {m : ℕ} (hm : 2 ≤ m) :
    jacobsthalMonomial m = jacobsthalMonomial (m - 1) * jacobsthalMonomial (m - 2) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [jacobsthalMonomial_def, Nat.add_sub_cancel]
  have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 * 2 ^ k := by
    rw [pow_succ, pow_succ]
    ring
  have hj : jacobsthalNum (k + 2) = jacobsthalNum (k + 1) + 2 * jacobsthalNum k :=
    jacobsthalNum_succ_succ k
  rw [hpow, hj, pow_add, pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 ^ k) 2,
    mul_comm (jacobsthalNum k) 2]
  have hsub : k + 2 - 1 = k + 1 := rfl
  rw [hsub]
  ring

/-- Parity shift identity `x^{ev(m)} K_m = x^{od(m)} K_{m-1}^2` for `m ≥ 1`. -/
theorem X_pow_evParity_mul_jacobsthalMonomial {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.X ^ evParity m * jacobsthalMonomial m =
      PowerSeries.X ^ odParity m * jacobsthalMonomial (m - 1) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [jacobsthalMonomial_def, Nat.add_sub_cancel]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  rw [mul_pow, ← pow_mul, mul_comm (2 ^ k) 2, ← hpow]
  have hsum : evParity (k + 1) + jacobsthalNum (k + 1) =
      odParity (k + 1) + 2 * jacobsthalNum k := by
    have hb : 3 * (jacobsthalNum (k + 1) : ℤ) = (2 : ℤ) ^ (k + 1) - (-1 : ℤ) ^ (k + 1) :=
      three_mul_jacobsthalNum_int (k + 1)
    have ha : 3 * (jacobsthalNum k : ℤ) = (2 : ℤ) ^ k - (-1 : ℤ) ^ k :=
      three_mul_jacobsthalNum_int k
    rcases Nat.even_or_odd k with hk_ev | hk_od
    · have hod : Odd (k + 1) := hk_ev.add_one
      rw [evParity_of_odd hod, odParity_of_odd hod]
      rw [hod.neg_one_pow] at hb
      rw [hk_ev.neg_one_pow] at ha
      zify
      have hp : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
      linarith
    · have hev : Even (k + 1) := hk_od.add_one
      rw [evParity_of_even hev, odParity_of_even hev]
      rw [hev.neg_one_pow] at hb
      rw [hk_od.neg_one_pow] at ha
      zify
      have hp : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
      linarith
  calc PowerSeries.X ^ evParity (k + 1) *
        (kSeries ^ 2 ^ (k + 1) * PowerSeries.X ^ jacobsthalNum (k + 1))
      = kSeries ^ 2 ^ (k + 1) * PowerSeries.X ^ (evParity (k + 1) + jacobsthalNum (k + 1)) := by
          rw [pow_add]; ring
    _ = kSeries ^ 2 ^ (k + 1) * PowerSeries.X ^ (odParity (k + 1) + 2 * jacobsthalNum k) := by
          rw [hsum]
    _ = PowerSeries.X ^ odParity (k + 1) *
          (kSeries ^ 2 ^ (k + 1) * (PowerSeries.X ^ jacobsthalNum k) ^ 2) := by
          rw [pow_add, ← pow_mul, mul_comm (jacobsthalNum k) 2]; ring

/-- When `m ≥ 1` is odd, `K_m = x * K_{m-1}^2`. -/
theorem jacobsthalMonomial_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    jacobsthalMonomial m = PowerSeries.X * jacobsthalMonomial (m - 1) ^ 2 := by
  have h := X_pow_evParity_mul_jacobsthalMonomial hm
  simpa [evParity_of_odd hodd, odParity_of_odd hodd] using h

/-- When `m ≥ 2` is even, `x * K_m = K_{m-1}^2`. -/
theorem X_mul_jacobsthalMonomial_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    PowerSeries.X * jacobsthalMonomial m = jacobsthalMonomial (m - 1) ^ 2 := by
  have h := X_pow_evParity_mul_jacobsthalMonomial (by omega : 1 ≤ m)
  simpa [evParity_of_even heven, odParity_of_even heven] using h

/-- Raw bivariate deformed Jacobsthal polynomial `p_m(k, x) ∈ (ℕ[X])[X]`. -/
noncomputable def deformedJacobsthalRaw : ℕ → (ℕ[X])[X]
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      jacobsthalMonomialRaw m ^ (2 * odParity (m + 2)) * deformedJacobsthalRaw (m + 1) +
        jacobsthalMonomialRaw (m + 1) ^ evParity (m + 2) * (1 + jacobsthalMonomialRaw m) *
          deformedJacobsthalRaw m

/-- Deformed Jacobsthal polynomial `p_m ∈ ThetaDioid[X]`. -/
noncomputable def deformedJacobsthalPoly : ℕ → Asymptotics.ThetaDioid[X]
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      jacobsthalMonomialPoly m ^ (2 * odParity (m + 2)) * deformedJacobsthalPoly (m + 1) +
        jacobsthalMonomialPoly (m + 1) ^ evParity (m + 2) * (1 + jacobsthalMonomialPoly m) *
          deformedJacobsthalPoly m

/-- Deformed Jacobsthal polynomial `p_m` embedded in `DioidSeries`. -/
noncomputable def deformedJacobsthal (m : ℕ) : DioidSeries :=
  (deformedJacobsthalPoly m : DioidSeries)

/-- `p_0 = 0` in `DioidSeries`. -/
@[simp]
theorem deformedJacobsthal_zero : deformedJacobsthal 0 = 0 := by
  simp [deformedJacobsthal, deformedJacobsthalPoly]

/-- `p_1 = 1` in `DioidSeries`. -/
@[simp]
theorem deformedJacobsthal_one : deformedJacobsthal 1 = 1 := by
  simp [deformedJacobsthal, deformedJacobsthalPoly]

/-- Recurrence for `deformedJacobsthal m` when `m ≥ 2`. -/
theorem deformedJacobsthal_rec {m : ℕ} (hm : 2 ≤ m) :
    deformedJacobsthal m =
      jacobsthalMonomial (m - 2) ^ (2 * odParity m) * deformedJacobsthal (m - 1) +
        jacobsthalMonomial (m - 1) ^ evParity m * (1 + jacobsthalMonomial (m - 2)) *
          deformedJacobsthal (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [deformedJacobsthal, deformedJacobsthalPoly, Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_one, coe_jacobsthalMonomialPoly, Nat.add_sub_cancel]
  rfl

/-- Odd-index specialization of the recurrence for `deformedJacobsthal m` (`m ≥ 2`). -/
theorem deformedJacobsthal_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    deformedJacobsthal m =
      jacobsthalMonomial (m - 2) ^ 2 * deformedJacobsthal (m - 1) +
        (1 + jacobsthalMonomial (m - 2)) * deformedJacobsthal (m - 2) := by
  rw [deformedJacobsthal_rec hm, odParity_of_odd hodd, evParity_of_odd hodd]
  simp

/-- Even-index specialization of the recurrence for `deformedJacobsthal m` (`m ≥ 2`). -/
theorem deformedJacobsthal_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    deformedJacobsthal m =
      deformedJacobsthal (m - 1) +
        jacobsthalMonomial (m - 1) * (1 + jacobsthalMonomial (m - 2)) *
          deformedJacobsthal (m - 2) := by
  rw [deformedJacobsthal_rec hm, odParity_of_even heven, evParity_of_even heven]
  simp

/-- `p_2 = 1` in `DioidSeries`. -/
theorem deformedJacobsthal_two : deformedJacobsthal 2 = 1 := by
  rw [deformedJacobsthal_of_even le_rfl (by decide)]
  simp

/-- `p_3 = 1 + k^2 x + k^4 x^2` in `DioidSeries`. -/
theorem deformedJacobsthal_three :
    deformedJacobsthal 3 = 1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2 := by
  rw [deformedJacobsthal_of_odd (by omega) (by decide)]
  simp only [Nat.reduceSub, deformedJacobsthal_two, deformedJacobsthal_one,
    jacobsthalMonomial_def, jacobsthalNum_one, pow_one]
  ring_nf

/-- `p_4 = 1 + k^2 x + k^4 x^2 + k^8 x^3 + k^{12} x^4` in `DioidSeries`. -/
theorem deformedJacobsthal_four :
    deformedJacobsthal 4 =
      1 + kSeries ^ 2 * PowerSeries.X + kSeries ^ 4 * PowerSeries.X ^ 2 +
        kSeries ^ 8 * PowerSeries.X ^ 3 + kSeries ^ 12 * PowerSeries.X ^ 4 := by
  rw [deformedJacobsthal_of_even (by omega) (by decide), deformedJacobsthal_three,
    deformedJacobsthal_two]
  simp only [Nat.reduceSub, jacobsthalMonomial_def, jacobsthalNum_two, jacobsthalNum_three,
    pow_one]
  ring_nf

private noncomputable def natPolyToThetaHom : ℕ[X] →+* Asymptotics.ThetaDioid :=
  (Polynomial.evalRingHom Asymptotics.ThetaDioid.scale).comp
    (Polynomial.mapRingHom (Nat.castRingHom Asymptotics.ThetaDioid))

private lemma natPolyToThetaHom_X :
    natPolyToThetaHom Polynomial.X = Asymptotics.ThetaDioid.scale := by
  simp [natPolyToThetaHom]

private noncomputable def rawToThetaPolyHom : (ℕ[X])[X] →+* Asymptotics.ThetaDioid[X] :=
  Polynomial.mapRingHom natPolyToThetaHom

private lemma rawToThetaPolyHom_jacobsthalMonomialRaw (m : ℕ) :
    rawToThetaPolyHom (jacobsthalMonomialRaw m) = jacobsthalMonomialPoly m := by
  simp only [rawToThetaPolyHom, jacobsthalMonomialRaw, jacobsthalMonomialPoly, map_mul, map_pow,
    Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X, natPolyToThetaHom_X]

private lemma rawToThetaPolyHom_deformedJacobsthalRaw (m : ℕ) :
    rawToThetaPolyHom (deformedJacobsthalRaw m) = deformedJacobsthalPoly m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [deformedJacobsthalRaw, deformedJacobsthalPoly]
    · simp [deformedJacobsthalRaw, deformedJacobsthalPoly]
    · rw [deformedJacobsthalRaw, deformedJacobsthalPoly]
      simp only [map_add, map_mul, map_pow, map_one, rawToThetaPolyHom_jacobsthalMonomialRaw]
      rw [ih (k + 1) (by omega), ih k (by omega)]

private lemma coeff_rawToThetaPolyHom (q : (ℕ[X])[X]) (j : ℕ) :
    (rawToThetaPolyHom q).coeff j = natPolyToThetaHom (q.coeff j) := by
  rw [rawToThetaPolyHom, Polynomial.coe_mapRingHom, Polynomial.coeff_map]

private lemma jacobsthalMonomialRaw_mul_coeff {a : ℕ} {q : (ℕ[X])[X]} (j : ℕ) :
    (jacobsthalMonomialRaw a * q).coeff j =
      if jacobsthalNum a ≤ j then
        Polynomial.X ^ (2 ^ a) * q.coeff (j - jacobsthalNum a)
      else 0 := by
  rw [jacobsthalMonomialRaw, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · rfl
  · simp

private lemma jacobsthalMonomialRaw_sq_mul_coeff {a : ℕ} {q : (ℕ[X])[X]} (j : ℕ) :
    (jacobsthalMonomialRaw a ^ 2 * q).coeff j =
      if 2 * jacobsthalNum a ≤ j then
        Polynomial.X ^ (2 * 2 ^ a) * q.coeff (j - 2 * jacobsthalNum a)
      else 0 := by
  have hsq : jacobsthalMonomialRaw a ^ 2 =
      Polynomial.C (Polynomial.X ^ (2 * 2 ^ a)) * Polynomial.X ^ (2 * jacobsthalNum a) := by
    rw [jacobsthalMonomialRaw]
    calc
      (Polynomial.C (Polynomial.X ^ 2 ^ a) * Polynomial.X ^ jacobsthalNum a) ^ 2
        = (Polynomial.C (Polynomial.X ^ 2 ^ a) * Polynomial.C (Polynomial.X ^ 2 ^ a)) *
            (Polynomial.X ^ jacobsthalNum a * Polynomial.X ^ jacobsthalNum a) := by ring
      _ = Polynomial.C (Polynomial.X ^ (2 * 2 ^ a)) * Polynomial.X ^ (2 * jacobsthalNum a) := by
          rw [← map_mul, ← pow_add, ← pow_add, ← two_mul, ← two_mul]
  rw [hsq, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · rfl
  · simp

private lemma jacobsthalMonomialRaw_mul_jacobsthalMonomialRaw_mul_coeff {a b : ℕ} {q : (ℕ[X])[X]}
    (j : ℕ) :
    (jacobsthalMonomialRaw a * jacobsthalMonomialRaw b * q).coeff j =
      if jacobsthalNum a + jacobsthalNum b ≤ j then
        Polynomial.X ^ (2 ^ a + 2 ^ b) * q.coeff (j - (jacobsthalNum a + jacobsthalNum b))
      else 0 := by
  have hprod : jacobsthalMonomialRaw a * jacobsthalMonomialRaw b =
      Polynomial.C (Polynomial.X ^ (2 ^ a + 2 ^ b)) *
        Polynomial.X ^ (jacobsthalNum a + jacobsthalNum b) := by
    rw [jacobsthalMonomialRaw, jacobsthalMonomialRaw, pow_add, pow_add, map_mul]
    ring
  rw [hprod, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · rfl
  · simp

private lemma deformedJacobsthalRaw_succ_succ (m : ℕ) :
    deformedJacobsthalRaw (m + 2) =
      jacobsthalMonomialRaw m ^ (2 * odParity (m + 2)) * deformedJacobsthalRaw (m + 1) +
        jacobsthalMonomialRaw (m + 1) ^ evParity (m + 2) * (1 + jacobsthalMonomialRaw m) *
          deformedJacobsthalRaw m :=
  rfl

private lemma deformedJacobsthalRaw_block_prop (m : ℕ) (hm : 1 ≤ m) :
    (∀ j ≥ jacobsthalNum m, (deformedJacobsthalRaw m).coeff j = 0) ∧
    (∀ j < jacobsthalNum m, ∃ d : ℕ, (deformedJacobsthalRaw m).coeff j = Polynomial.X ^ d) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · omega
    · refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rw [jacobsthalNum_one] at hj
        have hj0 : j ≠ 0 := by omega
        simp [deformedJacobsthalRaw, Polynomial.coeff_one, hj0]
      · rw [jacobsthalNum_one] at hj
        have : j = 0 := by omega
        subst this
        exact ⟨0, by simp [deformedJacobsthalRaw]⟩
    · have ih1 := ih (k + 1) (by omega) (by omega)
      rcases k with _ | r
      · have hrec : deformedJacobsthalRaw 2 = deformedJacobsthalRaw 1 := by
          have hev2 : Even 2 := by decide
          change deformedJacobsthalRaw (0 + 2) = deformedJacobsthalRaw 1
          rw [deformedJacobsthalRaw_succ_succ, odParity_of_even hev2, evParity_of_even hev2]
          have h0 : deformedJacobsthalRaw 0 = 0 := rfl
          simp [h0]
        rw [hrec]
        simpa [jacobsthalNum_two, jacobsthalNum_one] using ih1
      · have ih1' :
            (∀ j ≥ jacobsthalNum (r + 2), (deformedJacobsthalRaw (r + 2)).coeff j = 0) ∧
              (∀ j < jacobsthalNum (r + 2),
                ∃ d : ℕ, (deformedJacobsthalRaw (r + 2)).coeff j = Polynomial.X ^ d) := ih1
        have ih0 :
            (∀ j ≥ jacobsthalNum (r + 1), (deformedJacobsthalRaw (r + 1)).coeff j = 0) ∧
              (∀ j < jacobsthalNum (r + 1),
                ∃ d : ℕ, (deformedJacobsthalRaw (r + 1)).coeff j = Polynomial.X ^ d) :=
          ih (r + 1) (by omega) (by omega)
        change (∀ j ≥ jacobsthalNum (r + 3), (deformedJacobsthalRaw (r + 3)).coeff j = 0) ∧
          (∀ j < jacobsthalNum (r + 3),
            ∃ d : ℕ, (deformedJacobsthalRaw (r + 3)).coeff j = Polynomial.X ^ d)
        have hstep : jacobsthalNum (r + 3) =
            2 * jacobsthalNum (r + 1) + jacobsthalNum (r + 2) := by
          change jacobsthalNum ((r + 1) + 2) = _
          rw [jacobsthalNum_succ_succ (r + 1)]
          ring
        have hmono12 : jacobsthalNum (r + 1) ≤ jacobsthalNum (r + 2) :=
          jacobsthalNum_mono (by omega)
        have hmono23 : jacobsthalNum (r + 2) ≤ jacobsthalNum (r + 3) :=
          jacobsthalNum_mono (by omega)
        have hmono13 : jacobsthalNum (r + 1) ≤ jacobsthalNum (r + 3) :=
          hmono12.trans hmono23
        rcases Nat.even_or_odd (r + 3) with hev | hod
        · have hrec : deformedJacobsthalRaw (r + 3) =
              deformedJacobsthalRaw (r + 2) +
                jacobsthalMonomialRaw (r + 2) * deformedJacobsthalRaw (r + 1) +
                jacobsthalMonomialRaw (r + 2) * jacobsthalMonomialRaw (r + 1) *
                  deformedJacobsthalRaw (r + 1) := by
            change deformedJacobsthalRaw ((r + 1) + 2) = _
            rw [deformedJacobsthalRaw_succ_succ, odParity_of_even hev, evParity_of_even hev]
            simp only [mul_zero, pow_zero, one_mul, pow_one]
            ring
          constructor
          · intro j hj
            rw [hrec, Polynomial.coeff_add, Polynomial.coeff_add,
              jacobsthalMonomialRaw_mul_coeff,
              jacobsthalMonomialRaw_mul_jacobsthalMonomialRaw_mul_coeff]
            have h1 : (deformedJacobsthalRaw (r + 2)).coeff j = 0 :=
              ih1'.1 j (hmono23.trans hj)
            have h2 : (if jacobsthalNum (r + 2) ≤ j then
                Polynomial.X ^ (2 ^ (r + 2)) *
                  (deformedJacobsthalRaw (r + 1)).coeff (j - jacobsthalNum (r + 2))
              else 0) = 0 := by
              split_ifs with hle
              · rw [ih0.1 _ (by omega), mul_zero]
              · rfl
            have h3 : (if jacobsthalNum (r + 2) + jacobsthalNum (r + 1) ≤ j then
                Polynomial.X ^ (2 ^ (r + 2) + 2 ^ (r + 1)) *
                  (deformedJacobsthalRaw (r + 1)).coeff
                    (j - (jacobsthalNum (r + 2) + jacobsthalNum (r + 1)))
              else 0) = 0 := by
              split_ifs with hle
              · rw [ih0.1 _ (by omega), mul_zero]
              · rfl
            rw [h1, h2, h3, add_zero, add_zero]
          · intro j hj
            rw [hrec, Polynomial.coeff_add, Polynomial.coeff_add,
              jacobsthalMonomialRaw_mul_coeff,
              jacobsthalMonomialRaw_mul_jacobsthalMonomialRaw_mul_coeff]
            by_cases hj1 : j < jacobsthalNum (r + 2)
            · have h2 : ¬ jacobsthalNum (r + 2) ≤ j := Nat.not_le.mpr hj1
              have h3 : ¬ jacobsthalNum (r + 2) + jacobsthalNum (r + 1) ≤ j := by omega
              simp only [h2, h3, ↓reduceIte, add_zero]
              exact ih1'.2 j hj1
            · have hj1' : jacobsthalNum (r + 2) ≤ j := Nat.le_of_not_lt hj1
              have h1 : (deformedJacobsthalRaw (r + 2)).coeff j = 0 := ih1'.1 j hj1'
              by_cases hj2 : j < jacobsthalNum (r + 2) + jacobsthalNum (r + 1)
              · have h3 : ¬ jacobsthalNum (r + 2) + jacobsthalNum (r + 1) ≤ j :=
                  Nat.not_le.mpr hj2
                simp only [h1, hj1', h3, ↓reduceIte, zero_add, add_zero]
                obtain ⟨d, hd⟩ := ih0.2 (j - jacobsthalNum (r + 2)) (by omega)
                refine ⟨2 ^ (r + 2) + d, ?_⟩
                rw [hd, ← pow_add]
              · have hj2' : jacobsthalNum (r + 2) + jacobsthalNum (r + 1) ≤ j :=
                  Nat.le_of_not_lt hj2
                have h2zero : (deformedJacobsthalRaw (r + 1)).coeff
                    (j - jacobsthalNum (r + 2)) = 0 := ih0.1 _ (by omega)
                simp only [h1, hj1', hj2', h2zero, mul_zero, ↓reduceIte, zero_add]
                obtain ⟨d, hd⟩ :=
                  ih0.2 (j - (jacobsthalNum (r + 2) + jacobsthalNum (r + 1))) (by omega)
                refine ⟨2 ^ (r + 2) + 2 ^ (r + 1) + d, ?_⟩
                rw [hd, ← pow_add]
        · have hrec : deformedJacobsthalRaw (r + 3) =
              deformedJacobsthalRaw (r + 1) +
                jacobsthalMonomialRaw (r + 1) * deformedJacobsthalRaw (r + 1) +
                jacobsthalMonomialRaw (r + 1) ^ 2 * deformedJacobsthalRaw (r + 2) := by
            change deformedJacobsthalRaw ((r + 1) + 2) = _
            rw [deformedJacobsthalRaw_succ_succ, odParity_of_odd hod, evParity_of_odd hod]
            simp only [mul_one, pow_zero, one_mul]
            ring
          constructor
          · intro j hj
            rw [hrec, Polynomial.coeff_add, Polynomial.coeff_add,
              jacobsthalMonomialRaw_mul_coeff, jacobsthalMonomialRaw_sq_mul_coeff]
            have h1 : (deformedJacobsthalRaw (r + 1)).coeff j = 0 :=
              ih0.1 j (hmono13.trans hj)
            have h2 : (if jacobsthalNum (r + 1) ≤ j then
                Polynomial.X ^ (2 ^ (r + 1)) *
                  (deformedJacobsthalRaw (r + 1)).coeff (j - jacobsthalNum (r + 1))
              else 0) = 0 := by
              split_ifs with hle
              · rw [ih0.1 _ (by omega), mul_zero]
              · rfl
            have h3 : (if 2 * jacobsthalNum (r + 1) ≤ j then
                Polynomial.X ^ (2 * 2 ^ (r + 1)) *
                  (deformedJacobsthalRaw (r + 2)).coeff (j - 2 * jacobsthalNum (r + 1))
              else 0) = 0 := by
              split_ifs with hle
              · rw [ih1'.1 _ (by omega), mul_zero]
              · rfl
            rw [h1, h2, h3, add_zero, add_zero]
          · intro j hj
            rw [hrec, Polynomial.coeff_add, Polynomial.coeff_add,
              jacobsthalMonomialRaw_mul_coeff, jacobsthalMonomialRaw_sq_mul_coeff]
            by_cases hj1 : j < jacobsthalNum (r + 1)
            · have h2 : ¬ jacobsthalNum (r + 1) ≤ j := Nat.not_le.mpr hj1
              have h3 : ¬ 2 * jacobsthalNum (r + 1) ≤ j := by omega
              simp only [h2, h3, ↓reduceIte, add_zero]
              exact ih0.2 j hj1
            · have hj1' : jacobsthalNum (r + 1) ≤ j := Nat.le_of_not_lt hj1
              have h1 : (deformedJacobsthalRaw (r + 1)).coeff j = 0 := ih0.1 j hj1'
              by_cases hj2 : j < 2 * jacobsthalNum (r + 1)
              · have h3 : ¬ 2 * jacobsthalNum (r + 1) ≤ j := Nat.not_le.mpr hj2
                simp only [h1, hj1', h3, ↓reduceIte, zero_add, add_zero]
                obtain ⟨d, hd⟩ := ih0.2 (j - jacobsthalNum (r + 1)) (by omega)
                refine ⟨2 ^ (r + 1) + d, ?_⟩
                rw [hd, ← pow_add]
              · have hj2' : 2 * jacobsthalNum (r + 1) ≤ j := Nat.le_of_not_lt hj2
                have h2zero : (deformedJacobsthalRaw (r + 1)).coeff
                    (j - jacobsthalNum (r + 1)) = 0 := ih0.1 _ (by omega)
                simp only [h1, hj1', hj2', h2zero, mul_zero, ↓reduceIte, zero_add]
                obtain ⟨d, hd⟩ := ih1'.2 (j - 2 * jacobsthalNum (r + 1)) (by omega)
                refine ⟨2 * 2 ^ (r + 1) + d, ?_⟩
                rw [hd, ← pow_add]

/-- For `1 ≤ m` and `j < J_m`, the `j`-th coefficient of `deformedJacobsthalRaw m` is a pure
monomial `X ^ d` in `k`. -/
theorem coeff_deformedJacobsthalRaw_of_lt {m j : ℕ} (hm : 1 ≤ m) (hj : j < jacobsthalNum m) :
    (deformedJacobsthalRaw m).coeff j =
      Polynomial.X ^ ((deformedJacobsthalRaw m).coeff j).natDegree := by
  obtain ⟨d, hd⟩ := (deformedJacobsthalRaw_block_prop m hm).2 j hj
  rw [hd, Polynomial.natDegree_X_pow]

/-- For `J_m ≤ j`, the `j`-th coefficient of `deformedJacobsthalRaw m` vanishes. -/
theorem coeff_deformedJacobsthalRaw_of_ge {m j : ℕ} (hj : jacobsthalNum m ≤ j) :
    (deformedJacobsthalRaw m).coeff j = 0 := by
  rcases m with _ | m
  · simp [deformedJacobsthalRaw]
  · exact (deformedJacobsthalRaw_block_prop (m + 1) (by omega)).1 j hj

/-- For `J_m ≤ j`, the `j`-th coefficient of `deformedJacobsthalPoly m` vanishes. -/
theorem coeff_deformedJacobsthalPoly_of_ge {m j : ℕ} (hj : jacobsthalNum m ≤ j) :
    (deformedJacobsthalPoly m).coeff j = 0 := by
  rw [← rawToThetaPolyHom_deformedJacobsthalRaw, coeff_rawToThetaPolyHom,
    coeff_deformedJacobsthalRaw_of_ge hj, map_zero]

/-- For `J_m ≤ j`, the `j`-th coefficient of `deformedJacobsthal m` vanishes. -/
theorem coeff_deformedJacobsthal_of_ge {m j : ℕ} (hj : jacobsthalNum m ≤ j) :
    (deformedJacobsthal m).coeff j = 0 := by
  rw [deformedJacobsthal, Polynomial.coeff_coe, coeff_deformedJacobsthalPoly_of_ge hj]

/-- For `1 ≤ m` and `j < J_m`, the `j`-th coefficient of `deformedJacobsthalPoly m` is the
corresponding scale power `scale ^ natDegree`. -/
theorem coeff_deformedJacobsthalPoly_of_lt {m j : ℕ} (hm : 1 ≤ m) (hj : j < jacobsthalNum m) :
    (deformedJacobsthalPoly m).coeff j =
      Asymptotics.ThetaDioid.scale ^ ((deformedJacobsthalRaw m).coeff j).natDegree := by
  obtain ⟨d, hd⟩ := (deformedJacobsthalRaw_block_prop m hm).2 j hj
  rw [← rawToThetaPolyHom_deformedJacobsthalRaw, coeff_rawToThetaPolyHom, hd, map_pow,
    natPolyToThetaHom_X, Polynomial.natDegree_X_pow]

/-- For `1 ≤ m` and `j < J_m`, the `j`-th coefficient of `deformedJacobsthal m` is the
corresponding scale power `scale ^ natDegree`. -/
theorem coeff_deformedJacobsthal_of_lt {m j : ℕ} (hm : 1 ≤ m) (hj : j < jacobsthalNum m) :
    (deformedJacobsthal m).coeff j =
      Asymptotics.ThetaDioid.scale ^ ((deformedJacobsthalRaw m).coeff j).natDegree := by
  rw [deformedJacobsthal, Polynomial.coeff_coe, coeff_deformedJacobsthalPoly_of_lt hm hj]

/-- Evaluating `deformedJacobsthalRaw m` at `x = k = 1` recovers the Jacobsthal number `J_m`. -/
theorem eval_one_deformedJacobsthalRaw (m : ℕ) :
    ((deformedJacobsthalRaw m).eval 1).eval 1 = jacobsthalNum m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [deformedJacobsthalRaw]
    · simp [deformedJacobsthalRaw]
    · have hmono : ∀ r : ℕ, ((jacobsthalMonomialRaw r).eval 1).eval 1 = 1 := by
        intro r
        simp [jacobsthalMonomialRaw]
      rw [deformedJacobsthalRaw]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
        hmono, one_pow, one_mul]
      rw [ih (k + 1) (by omega), ih k (by omega), jacobsthalNum_succ_succ]

private lemma coeff_zero_deformedJacobsthalRaw {m : ℕ} (hm : 1 ≤ m) :
    (deformedJacobsthalRaw m).coeff 0 = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · omega
    · simp [deformedJacobsthalRaw]
    · rcases k with _ | r
      · have hev2 : Even 2 := by decide
        change (deformedJacobsthalRaw (0 + 2)).coeff 0 = 1
        rw [deformedJacobsthalRaw_succ_succ, odParity_of_even hev2, evParity_of_even hev2]
        have h0 : deformedJacobsthalRaw 0 = 0 := rfl
        have h1 : (deformedJacobsthalRaw 1).coeff 0 = 1 := by simp [deformedJacobsthalRaw]
        simp [h0, h1]
      · have hm1 : 1 ≤ jacobsthalNum (r + 1) := jacobsthalNum_pos (by omega)
        have hm2 : 1 ≤ jacobsthalNum (r + 2) := jacobsthalNum_pos (by omega)
        have hzero : ∀ a : ℕ, 1 ≤ jacobsthalNum a → (jacobsthalMonomialRaw a).coeff 0 = 0 := by
          intro a ha
          rw [jacobsthalMonomialRaw, Polynomial.coeff_C_mul_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ by omega)]
        change (deformedJacobsthalRaw ((r + 1) + 2)).coeff 0 = 1
        rcases Nat.even_or_odd (r + 3) with hev | hod
        · rw [deformedJacobsthalRaw_succ_succ, odParity_of_even hev, evParity_of_even hev,
            mul_zero, pow_zero, one_mul, pow_one, Polynomial.coeff_add,
            Polynomial.mul_coeff_zero]
          simp [hzero (r + 2) hm2, ih (r + 2) (by omega) (by omega)]
        · rw [deformedJacobsthalRaw_succ_succ, odParity_of_odd hod, evParity_of_odd hod,
            mul_one, pow_zero, one_mul, Polynomial.coeff_add, Polynomial.mul_coeff_zero,
            Polynomial.mul_coeff_zero, pow_two, Polynomial.mul_coeff_zero]
          simp [hzero (r + 1) hm1, ih (r + 1) (by omega) (by omega)]

/-- For every `m ≥ 1`, the constant coefficient of `deformedJacobsthal m` is `1`. -/
@[simp]
theorem coeff_zero_deformedJacobsthal {m : ℕ} (hm : 1 ≤ m) :
    (deformedJacobsthal m).coeff 0 = 1 := by
  rw [deformedJacobsthal, Polynomial.coeff_coe, ← rawToThetaPolyHom_deformedJacobsthalRaw,
    coeff_rawToThetaPolyHom, coeff_zero_deformedJacobsthalRaw hm, map_one]

/-- For every `m ≥ 1`, `1 ≤ deformedJacobsthal m` in `DioidSeries`. -/
theorem one_le_deformedJacobsthal {m : ℕ} (hm : 1 ≤ m) :
    (1 : DioidSeries) ≤ deformedJacobsthal m := by
  rw [PowerSeries.le_iff_coeff]
  intro j
  rcases j with _ | j
  · simp [coeff_zero_deformedJacobsthal hm]
  · simp

/-- Lemma `\label{l:degp_m}`: `(deformedJacobsthalPoly m).natDegree = J_m - 1` for `m ≥ 1`. -/
theorem natDegree_deformedJacobsthalPoly {m : ℕ} (hm : 1 ≤ m) :
    (deformedJacobsthalPoly m).natDegree = jacobsthalNum m - 1 := by
  have hjpos : 1 ≤ jacobsthalNum m := jacobsthalNum_pos hm
  have hlt : jacobsthalNum m - 1 < jacobsthalNum m := by omega
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact coeff_deformedJacobsthalPoly_of_ge (by omega)
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_deformedJacobsthalPoly_of_lt hm hlt]
    intro hzero
    have h1 : (1 : Asymptotics.ThetaDioid) ≤
        Asymptotics.ThetaDioid.scale ^
          ((deformedJacobsthalRaw m).coeff (jacobsthalNum m - 1)).natDegree :=
      Asymptotics.ThetaDioid.one_le_scale_pow _
    rw [hzero] at h1
    exact absurd (le_antisymm h1 bot_le) one_ne_zero

/-- Lemma `\label{l:degp_m}` for `deformedJacobsthalRaw`: its `natDegree` is `J_m - 1` for
`m ≥ 1`. -/
theorem natDegree_deformedJacobsthalRaw {m : ℕ} (hm : 1 ≤ m) :
    (deformedJacobsthalRaw m).natDegree = jacobsthalNum m - 1 := by
  have hjpos : 1 ≤ jacobsthalNum m := jacobsthalNum_pos hm
  have hlt : jacobsthalNum m - 1 < jacobsthalNum m := by omega
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact coeff_deformedJacobsthalRaw_of_ge (by omega)
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_deformedJacobsthalRaw_of_lt hm hlt]
    exact pow_ne_zero _ Polynomial.X_ne_zero

/-- The geometric series `S = ∑_{j=0}^∞ k^(2j) x^j` in `DioidSeries`. -/
noncomputable def geomSeries : DioidSeries :=
  PowerSeries.mk fun j ↦ Asymptotics.ThetaDioid.scale ^ (2 * j)

/-- Definitional unfolding of `geomSeries`. -/
theorem geomSeries_def :
    geomSeries = PowerSeries.mk fun j ↦ Asymptotics.ThetaDioid.scale ^ (2 * j) := by
  rfl

/-- Coefficient `j` of `geomSeries` is `scale ^ (2 * j)`. -/
@[simp, grind =]
theorem coeff_geomSeries (j : ℕ) :
    geomSeries.coeff j = Asymptotics.ThetaDioid.scale ^ (2 * j) := by
  rw [geomSeries_def, PowerSeries.coeff_mk]

/-- `1 ≤ geomSeries` in `DioidSeries`. -/
theorem one_le_geomSeries : (1 : DioidSeries) ≤ geomSeries := by
  rw [PowerSeries.le_iff_coeff]
  intro j
  rcases j with _ | j
  · simp
  · simp

/-- Fixed-point identity `1 + k^2 x S = S` in `DioidSeries`. -/
theorem one_add_kSeries_sq_mul_X_mul_geomSeries :
    1 + kSeries ^ 2 * PowerSeries.X * geomSeries = geomSeries := by
  ext j
  rw [map_add, mul_assoc, coeff_kSeries_pow_mul]
  rcases j with _ | j
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
      ← pow_one (PowerSeries.X : DioidSeries), PowerSeries.coeff_X_pow_mul,
      coeff_geomSeries, coeff_geomSeries, ← pow_add]
    congr 1
    omega

end Papers.arxiv_2610_04172
