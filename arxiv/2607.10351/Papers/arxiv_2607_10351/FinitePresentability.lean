module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351v1,
   https://arxiv.org/abs/2607.10351v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.KTheory.SteinbergGroup.CentralExtension
public import PaperLib.Algebra.KTheory.SteinbergGroup.CentrallyClosed
public import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension
public import PaperLib.GroupTheory.Presentation.FinitelyPresented.Schreier
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2607_10351.FullUnitGroup

import Mathlib.Algebra.Field.ZMod
import TauCeti.GroupTheory.Commutator

/-!
# Finite Presentability and Unstable $K_2$ for $L_K(1, d)^\times$

This module formalizes Section 8 (`sec:finite-presentability`) of Huynh Viet Khanh and Vo Hoang
Thanh, *Matrix generators for the unit groups of $L_K(1,d)$* (`arXiv:2607.10351v1`):

1. **Scalar central subgroup $K^\times \le L_K(1, d)^\times$ and normal finite-index elementary
   subgroup $E_n(L_K(1, d)) \trianglelefteq \mathrm{GL}_n(L_K(1, d))$**:
   `scalarUnitsHom`, `scalarUnitsSubgroup`, `normal_elementarySubgroup_leavittAlgebra`,
   `finiteIndex_elementarySubgroup_leavittAlgebra`.
2. **Theorem 8.2 (`thm:finite-presentation-reduction`)**: over a finite field $K = \mathbb{F}_q$
   for $d \ge 2$ and $n = 1 + r(d - 1) \ge 5$:
   - unconditionally: equivalences between finite presentability of $L_K(1, d)^\times$,
     $L_K(1, d)^\times / K^\times$, $E_n(L_K(1, d))$ across all admissible ranks
     (`tfae_of_admissible_ranks`), and finite normal generation of $K_2(n, L_d)$ in
     $\mathrm{St}_n(L_d)$; the sufficiency implications `Group.FG (UnstableK2 n L_d) →
     Group.IsFinitelyPresented E_n(L_d)` and `→ Group.IsFinitelyPresented L_dˣ` (even for
     $n \ge 4$); the universal central extension
     $\mathrm{St}_n(L_d) / [\mathrm{St}_n(L_d), K_2(n, L_d)] \to E_n(L_d)$ with
     $K_2(n, L_d) / [\mathrm{St}_n(L_d), K_2(n, L_d)] \cong M(E_n(L_d)) \cong H_2(E_n(L_d),
     \mathbb{Z})$; and the necessity implication `IsFinitelyPresented E_n(L_d) → AddGroup.FG
     (SchurMultiplier E_n(L_d))`;
   - under the explicit centrality hypothesis
     `(hce : (AlgebraicKTheory.toElementary n (leavittAlgebra K d)).IsCentralExtension)` (or
     two-rank hypotheses `hce₁`, `hce₂`): the four-way equivalence (`List.TFAE`) with finite
     generation of $K_2(n, L_d)$, the unquotiented Schur-multiplier isomorphism
     $K_2(n, L_d) \cong H_2(E_n(L_d), \mathbb{Z})$, and unstable-$K_2$ rank independence.
3. **Proposition 8.3 (`prop:stable-Ktwo-Leavitt`)**: unconditionally over $K = \mathbb{F}_q$
   ($d \ge 2$), $K_2(L_d) \cong \mu_{d - 1}(K)$ is cyclic of order $\gcd(d - 1, q - 1)$, and
   vanishes when $K = \mathbb{F}_2$ or $d = 2$.
4. **Corollary 8.4 (`cor:stabilization-obstruction`)**:
   - unconditionally: `Group.FG (UnstableK2 n L_d) ↔ Group.FG (ker κ_n)`, sufficiency
     `Group.FG (ker κ_n) → Group.IsFinitelyPresented L_dˣ`, injectivity of $\kappa_n$ implies
     centrality of `toElementary n R`, and **Corollary 8.4 part 2** (injectivity of $\kappa_n$
     for $n = 1 + r(d - 1) \ge 4$ implies finite presentability of both $L_d^\times$ and
     $L_d^\times / K^\times$, with no `hce` hypothesis);
   - under `hce`: the biconditional `IsFinitelyPresented L_dˣ ↔ Group.FG (ker κ_n)`.
5. **Corollary 8.5 (`cor:Ftwo-finite-presentation`)**: over $K = \mathbb{F}_2$ (`ZMod 2`), for
   $n = 1 + r(d - 1) \ge 5$:
   - unconditionally: $K_2(n, L_d) / [\mathrm{St}_n(L_d), K_2(n, L_d)] \cong
     H_2(L_d^\times, \mathbb{Z})$, the forward implication `IsFinitelyPresented L_dˣ →
     AddGroup.FG (H_2(L_dˣ, ℤ))`, and part 3 (if $\kappa_n$ is injective then $K_2(n, L_d) = 1$
     and $\mathrm{St}_n(L_d) \cong E_n(L_d) \cong L_d^\times$);
   - under `hce` (or existence of an admissible rank satisfying centrality): the unquotiented
     isomorphism $K_2(n, L_d) \cong H_2(L_d^\times, \mathbb{Z})$ and the full biconditional
     `IsFinitelyPresented L_dˣ ↔ AddGroup.FG (H_2(L_dˣ, ℤ))`.

## Implementation notes

The unquotiented isomorphism $K_2(n, L_d) \cong H_2(E_n(L_d), \mathbb{Z})$ and the reverse
implications `IsFinitelyPresented E_n(L_d) → Group.FG (UnstableK2 n L_d)` and
`AddGroup.FG (H_2(L_dˣ, ℤ)) → IsFinitelyPresented L_dˣ` take the explicit centrality hypothesis
`(hce : (AlgebraicKTheory.toElementary n (leavittAlgebra K d)).IsCentralExtension)` (or
corresponding two-rank / existence hypotheses) because van der Kallen (1977) and Weibel (2013,
Prop. III.5.5.1) prove central closedness of $\mathrm{St}_n(R)$ rather than centrality of
$K_2(n, R)$ for infinite-stable-rank noncommutative rings such as $L_K(1, d)$. Unconditionally,
central closedness yields the universal central extension
$\mathrm{St}_n(R) / [\mathrm{St}_n(R), K_2(n, R)] \to E_n(R)$, all sufficiency directions of
Theorem 8.2 / Corollary 8.4, the forward $H_2$ finite-generation implication of Corollary 8.5, and
all of Corollary 8.4 part 2 and Corollary 8.5 part 3.

## References

* Huynh Viet Khanh and Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*,
  `arXiv:2607.10351v1`, Section 8 (`sec:finite-presentability`:
  `thm:finite-presentation-reduction`, `prop:stable-Ktwo-Leavitt`,
  `cor:stabilization-obstruction`, `cor:Ftwo-finite-presentation`).
-/

public section

open scoped BigOperators commutatorElement
open Matrix TauCeti TauCeti.LeavittPathAlgebra

universe u

namespace Papers.arxiv_2607_10351

/-! ### 1. Scalar central subgroup and normal finite-index elementary subgroup -/

/-- Structural scalar unit homomorphism $K^\times \to L_K(1, d)^\times$. -/
noncomputable def scalarUnitsHom (K : Type u) [CommRing K] (d : ℕ) :
    Kˣ →* (leavittAlgebra K d)ˣ :=
  Units.map (algebraMap K (leavittAlgebra K d)).toMonoidHom

/-- For any field `K` and `d ≥ 2`, the scalar unit embedding `scalarUnitsHom K d` is
injective, so `scalarUnitsSubgroup K d` is genuinely isomorphic to $K^\times$. -/
theorem scalarUnitsHom_injective (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (scalarUnitsHom K d) := by
  let _ : NeZero d := ⟨by omega⟩
  exact Units.map_injective (RingHom.injective (algebraMap K (leavittAlgebra K d)))

/-- The central subgroup $K^\times \cdot 1 \le L_K(1, d)^\times$ of nonzero scalar units. -/
noncomputable def scalarUnitsSubgroup (K : Type u) [CommRing K] (d : ℕ) :
    Subgroup (leavittAlgebra K d)ˣ :=
  (scalarUnitsHom K d).range

/-- Every scalar unit lies in the center of $L_K(1, d)^\times$. -/
theorem scalarUnitsSubgroup_le_center (K : Type u) [CommRing K] (d : ℕ) :
    scalarUnitsSubgroup K d ≤ Subgroup.center (leavittAlgebra K d)ˣ := by
  rintro _ ⟨c, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro u
  ext
  exact (Algebra.commutes (c : K) (u : leavittAlgebra K d)).symm

/-- `scalarUnitsSubgroup K d` is a normal subgroup of `(leavittAlgebra K d)ˣ`. -/
scoped instance instNormalScalarUnitsSubgroup (K : Type u) [CommRing K] (d : ℕ) :
    (scalarUnitsSubgroup K d).Normal :=
  Subgroup.normal_of_le_center (scalarUnitsSubgroup_le_center K d)

/-- Over a finite commutative ring `K`, `scalarUnitsSubgroup K d` is finite. -/
scoped instance instFiniteScalarUnitsSubgroup (K : Type u) [CommRing K] [Finite K] (d : ℕ) :
    Finite ↥(scalarUnitsSubgroup K d) :=
  (Set.finite_range (scalarUnitsHom K d)).to_subtype

private theorem diagGL_conj_mem_elementarySubgroup (K : Type u) [CommRing K] (d : ℕ) {n : ℕ}
    (t : Fin n → Kˣ) {e : GL (Fin n) (leavittAlgebra K d)}
    (he : e ∈ TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)) :
    let g := Units.map (RingHom.mapMatrix (algebraMap K (leavittAlgebra K d))).toMonoidHom
      (TauCeti.diagGL t)
    g * e * g⁻¹ ∈ TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d) := by
  let mapGL : GL (Fin n) K →* GL (Fin n) (leavittAlgebra K d) :=
    Units.map (RingHom.mapMatrix (algebraMap K (leavittAlgebra K d))).toMonoidHom
  let tL : Fin n → (leavittAlgebra K d)ˣ := fun i ↦ scalarUnitsHom K d (t i)
  have hmap_diag : mapGL (TauCeti.diagGL t) = TauCeti.diagGL tL := by
    ext i j
    simp [mapGL, tL, scalarUnitsHom, Units.coe_map, RingHom.mapMatrix_apply,
      Matrix.diagonal_apply, apply_ite (algebraMap K (leavittAlgebra K d))]
  change mapGL (TauCeti.diagGL t) * e * (mapGL (TauCeti.diagGL t))⁻¹ ∈ _
  rw [hmap_diag]
  have hle : TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d) ≤
      (TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)).comap
        (MulAut.conj (TauCeti.diagGL tL)).toMonoidHom := by
    rw [TauCeti.elementarySubgroup_le_iff]
    intro i j hij a
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hconj : TauCeti.diagGL tL * TauCeti.transvectionUnit hij a * (TauCeti.diagGL tL)⁻¹ =
        TauCeti.transvectionUnit hij ((tL i : leavittAlgebra K d) * a *
          (((tL j)⁻¹ : (leavittAlgebra K d)ˣ) : leavittAlgebra K d)) := by
      have hinv : ((((TauCeti.diagGL tL)⁻¹ : GL (Fin n) (leavittAlgebra K d))) :
          Matrix (Fin n) (Fin n) (leavittAlgebra K d)) =
          Matrix.diagonal fun p ↦ (((tL p)⁻¹ : (leavittAlgebra K d)ˣ) : leavittAlgebra K d) := by
        rw [← map_inv TauCeti.diagGL tL, TauCeti.diagGL_coe]
        simp
      ext p q
      rw [Units.val_mul, Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single,
        TauCeti.coe_transvectionUnit_eq_one_add_single, TauCeti.diagGL_coe, hinv,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hpq : p = q
      · subst hpq
        have hnot : ¬ (i = p ∧ j = p) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply, ite_eq_right hnot,
          add_zero, mul_one, Units.mul_inv]
      · simp only [Matrix.add_apply, Matrix.one_apply_ne hpq, zero_add, Matrix.single_apply]
        by_cases h : i = p ∧ j = q
        · obtain ⟨rfl, rfl⟩ := h; simp
        · simp [h]
    rw [hconj]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup hij _
  exact hle he

/-- Over any field `K`, for `2 ≤ d` and `2 ≤ n`, `elementarySubgroup (Fin n) (leavittAlgebra K d)`
is a normal subgroup of `GL (Fin n) (leavittAlgebra K d)`. -/
theorem normal_elementarySubgroup_leavittAlgebra (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d)
    {n : ℕ} (hn : 2 ≤ n) :
    (TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)).Normal := by
  refine ⟨fun x hx U ↦ ?_⟩
  obtain ⟨E, hE, D, ⟨D₀, hD₀, rfl⟩, rfl⟩ :=
    exists_mul_mem_elementarySubgroup_map_diagonalSubgroup_leavittAlgebra K hd hn U
  obtain ⟨t, rfl⟩ := mem_diagonalSubgroup_iff_exists_diagGL.mp hD₀
  let g := Units.map (RingHom.mapMatrix (algebraMap K (leavittAlgebra K d))).toMonoidHom
    (TauCeti.diagGL t)
  have h1 : g * x * g⁻¹ ∈ TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d) :=
    diagGL_conj_mem_elementarySubgroup K d t hx
  have heq : (E * g) * x * (E * g)⁻¹ = E * (g * x * g⁻¹) * E⁻¹ := by group
  rw [heq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hE h1) (Subgroup.inv_mem _ hE)

/-- Over any finite field `K`, for `2 ≤ d` and `2 ≤ n`,
`elementarySubgroup (Fin n) (leavittAlgebra K d)` has finite index in
`GL (Fin n) (leavittAlgebra K d)`. -/
theorem finiteIndex_elementarySubgroup_leavittAlgebra (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) {n : ℕ} (hn : 2 ≤ n) :
    (TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)).FiniteIndex := by
  let EN := TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)
  have : EN.Normal := normal_elementarySubgroup_leavittAlgebra K hd hn
  let mapGL : GL (Fin n) K →* GL (Fin n) (leavittAlgebra K d) :=
    Units.map (RingHom.mapMatrix (algebraMap K (leavittAlgebra K d))).toMonoidHom
  let qMap : (Fin n → Kˣ) → GL (Fin n) (leavittAlgebra K d) ⧸ EN :=
    fun t ↦ QuotientGroup.mk' EN (mapGL (TauCeti.diagGL t))
  have hsurj : Function.Surjective qMap := by
    intro q
    obtain ⟨U, rfl⟩ := QuotientGroup.mk'_surjective EN q
    obtain ⟨E, hE, D, ⟨D₀, hD₀, rfl⟩, rfl⟩ :=
      exists_mul_mem_elementarySubgroup_map_diagonalSubgroup_leavittAlgebra K hd hn U
    obtain ⟨t, rfl⟩ := mem_diagonalSubgroup_iff_exists_diagGL.mp hD₀
    refine ⟨t, ?_⟩
    dsimp only [qMap]
    have hE1 : QuotientGroup.mk' EN E = 1 :=
      MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' EN).symm ▸ hE)
    rw [map_mul, hE1, one_mul]
  have hfin : Finite (GL (Fin n) (leavittAlgebra K d) ⧸ EN) := Finite.of_surjective qMap hsurj
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr hfin

/-! ### 2. Theorem 8.2 (`thm:finite-presentation-reduction`) -/

/-- Equivalence (i) $\leftrightarrow$ (ii) of `thm:finite-presentation-reduction`: over a finite
commutative ring `K`, $L_K(1, d)^\times$ is finitely presented if and only if
$L_K(1, d)^\times / K^\times$ is finitely presented. -/
theorem isFinitelyPresented_units_iff_quotient_scalarUnits (K : Type u) [CommRing K] [Finite K]
    (d : ℕ) :
    Group.IsFinitelyPresented (leavittAlgebra K d)ˣ ↔
      Group.IsFinitelyPresented ((leavittAlgebra K d)ˣ ⧸ scalarUnitsSubgroup K d) := by
  let N := scalarUnitsSubgroup K d
  constructor
  · intro hG
    have hfg : Group.FG N := inferInstance
    have hng : N.IsFinitelyNormallyGenerated := Subgroup.IsFinitelyNormallyGenerated.of_FG N
    rw [← QuotientGroup.ker_mk' N] at hng
    exact Group.IsFinitelyPresented.of_surjective (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N) hng
  · intro hQ
    exact Group.IsFinitelyPresented.of_quotient N

/-- Equivalence (i) $\leftrightarrow$ (iii) of `thm:finite-presentation-reduction`: over a finite
field `K` with `2 ≤ d` and `n = 1 + r * (d - 1) ≥ 2`, $L_K(1, d)^\times$ is finitely presented if
and only if $E_n(L_K(1, d))$ is finitely presented. -/
theorem isFinitelyPresented_units_iff_elementarySubgroup (K : Type u) [Field K] [Finite K]
    {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (hn : 2 ≤ 1 + r * (d - 1)) :
    Group.IsFinitelyPresented (leavittAlgebra K d)ˣ ↔
      Group.IsFinitelyPresented
        ↥(TauCeti.elementarySubgroup (Fin (1 + r * (d - 1))) (leavittAlgebra K d)) := by
  let _ : NeZero d := ⟨by omega⟩
  let n : ℕ := 1 + r * (d - 1)
  let C : OrderedLeafSet d n := iteratedLeafSet d r
  have : (TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)).FiniteIndex :=
    finiteIndex_elementarySubgroup_leavittAlgebra K hd hn
  have hGL_iff : Group.IsFinitelyPresented (leavittAlgebra K d)ˣ ↔
      Group.IsFinitelyPresented (GL (Fin n) (leavittAlgebra K d)) :=
    ⟨fun _ ↦ Group.IsFinitelyPresented.equiv (thetaUnitsEquiv K C).symm,
      fun _ ↦ Group.IsFinitelyPresented.equiv (thetaUnitsEquiv K C)⟩
  exact hGL_iff.trans
    (Subgroup.isFinitelyPresented_iff_of_finiteIndex
      (TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d))).symm

/-- Unconditional finite-normal-generation characterization of `thm:finite-presentation-reduction`:
over a finite commutative ring `K` with `4 ≤ n`, $E_n(L_K(1, d))$ is finitely presented if and
only if $K_2(n, L_K(1, d)) = \ker(\phi_n)$ is finitely normally generated in
$\mathrm{St}_n(L_K(1, d))$. -/
theorem isFinitelyPresented_elementarySubgroup_iff_isFinitelyNormallyGenerated_ker_toElementary
    (K : Type u) [CommRing K] [Finite K] (d : ℕ) {n : ℕ} (hn : 4 ≤ n) :
    Group.IsFinitelyPresented ↥(TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)) ↔
      (AlgebraicKTheory.toElementary n (leavittAlgebra K d)).ker.IsFinitelyNormallyGenerated := by
  have : Group.IsFinitelyPresented
      (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n (leavittAlgebra K d)) :=
    AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup_leavittAlgebra_of_finite K d hn
  exact isFinitelyPresented_iff_isFinitelyNormallyGenerated_ker
    (AlgebraicKTheory.toElementary n (leavittAlgebra K d))
    (AlgebraicKTheory.toElementary_surjective n (leavittAlgebra K d))

/-- Unconditional finite-normal-generation characterization for $L_K(1, d)^\times$: over a finite
field $K$, for $d \ge 2$ and $n = 1 + r(d - 1) \ge 4$, $L_K(1, d)^\times$ is finitely presented if
and only if $K_2(n, L_K(1, d))$ is finitely normally generated in $\mathrm{St}_n(L_K(1, d))$. -/
theorem isFinitelyPresented_units_iff_isFinitelyNormallyGenerated_ker_toElementary (K : Type u)
    [Field K] [Finite K] {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (hn : 4 ≤ 1 + r * (d - 1)) :
    Group.IsFinitelyPresented (leavittAlgebra K d)ˣ ↔
      (AlgebraicKTheory.toElementary (1 + r * (d - 1))
        (leavittAlgebra K d)).ker.IsFinitelyNormallyGenerated :=
  (isFinitelyPresented_units_iff_elementarySubgroup K hd r (by omega)).trans
    (isFinitelyPresented_elementarySubgroup_iff_isFinitelyNormallyGenerated_ker_toElementary
      K d hn)

/-- Unconditional sufficiency (iv) $\to$ (iii) of `thm:finite-presentation-reduction`: over a
finite commutative ring `K` with `4 ≤ n` (in particular `5 ≤ n`), if $K_2(n, L_K(1, d))$ is
finitely generated, then $E_n(L_K(1, d))$ is finitely presented (no centrality hypothesis
needed). -/
theorem isFinitelyPresented_elementarySubgroup_of_fg_unstableK2 (K : Type u) [CommRing K]
    [Finite K] (d : ℕ) {n : ℕ} (hn : 4 ≤ n)
    (hfg : Group.FG (AlgebraicKTheory.UnstableK2 n (leavittAlgebra K d))) :
    Group.IsFinitelyPresented ↥(TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)) :=
  (isFinitelyPresented_elementarySubgroup_iff_isFinitelyNormallyGenerated_ker_toElementary
    K d hn).mpr (Subgroup.IsFinitelyNormallyGenerated.of_FG _)

/-- Unconditional sufficiency (iv) $\to$ (i) of `thm:finite-presentation-reduction`: over a finite
field $K$, for $d \ge 2$ and $n = 1 + r(d - 1) \ge 4$ (in particular $n \ge 5$), if
$K_2(n, L_K(1, d))$ is finitely generated, then $L_K(1, d)^\times$ is finitely presented (no
centrality hypothesis needed). -/
theorem isFinitelyPresented_units_of_fg_unstableK2 (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) (r : ℕ) (hn : 4 ≤ 1 + r * (d - 1))
    (hfg : Group.FG (AlgebraicKTheory.UnstableK2 (1 + r * (d - 1)) (leavittAlgebra K d))) :
    Group.IsFinitelyPresented (leavittAlgebra K d)ˣ :=
  (isFinitelyPresented_units_iff_elementarySubgroup K hd r (by omega)).mpr
    (isFinitelyPresented_elementarySubgroup_of_fg_unstableK2 K d hn hfg)

/-- Equivalence (iii) $\leftrightarrow$ (iv) of `thm:finite-presentation-reduction`: over a finite
commutative ring `K` with `n ≥ 5`, assuming
`(toElementary n (leavittAlgebra K d)).IsCentralExtension`, $E_n(L_K(1, d))$ is finitely presented
if and only if $K_2(n, L_K(1, d))$ is finitely generated. -/
theorem isFinitelyPresented_elementarySubgroup_iff_fg_unstableK2 (K : Type u) [CommRing K]
    [Finite K] (d : ℕ) {n : ℕ} (hn : 5 ≤ n)
    (hce : (AlgebraicKTheory.toElementary n (leavittAlgebra K d)).IsCentralExtension) :
    Group.IsFinitelyPresented ↥(TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)) ↔
      Group.FG (AlgebraicKTheory.UnstableK2 n (leavittAlgebra K d)) := by
  have : Group.IsFinitelyPresented
      (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n (leavittAlgebra K d)) :=
    AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup_leavittAlgebra_of_finite K d
      (by omega)
  exact isFinitelyPresented_iff_fg_ker_of_central
    (AlgebraicKTheory.toElementary n (leavittAlgebra K d)).ker.subtype
    (AlgebraicKTheory.toElementary n (leavittAlgebra K d))
    Subtype.val_injective hce.surjective (Subgroup.range_subtype _)
    (by rw [Subgroup.range_subtype]; exact hce.ker_le_center)

/-- Equivalence (i) $\leftrightarrow$ (iv) of `thm:finite-presentation-reduction`: over a finite
field $K$, for $d \ge 2$ and $n = 1 + r(d - 1) \ge 5$, assuming `hce`, $L_K(1, d)^\times$ is
finitely presented if and only if $K_2(n, L_K(1, d))$ is finitely generated. -/
theorem isFinitelyPresented_units_iff_fg_unstableK2 (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) (r : ℕ) (hn : 5 ≤ 1 + r * (d - 1))
    (hce : (AlgebraicKTheory.toElementary (1 + r * (d - 1))
      (leavittAlgebra K d)).IsCentralExtension) :
    Group.IsFinitelyPresented (leavittAlgebra K d)ˣ ↔
      Group.FG (AlgebraicKTheory.UnstableK2 (1 + r * (d - 1)) (leavittAlgebra K d)) :=
  (isFinitelyPresented_units_iff_elementarySubgroup K hd r (by omega)).trans
    (isFinitelyPresented_elementarySubgroup_iff_fg_unstableK2 K d hn hce)

/-- `thm:finite-presentation-reduction` (four-way equivalence): over a finite field $K$, for
$d \ge 2$ and $n = 1 + r(d - 1) \ge 5$, assuming `hce`, the four conditions (i) $L_d^\times$ is
finitely presented, (ii) $L_d^\times / K^\times$ is finitely presented, (iii) $E_n(L_d)$ is
finitely presented, and (iv) $K_2(n, L_d)$ is finitely generated are equivalent (`List.TFAE`). -/
theorem tfae_isFinitelyPresented_units_leavittAlgebra (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) (r : ℕ) (hn : 5 ≤ 1 + r * (d - 1))
    (hce : (AlgebraicKTheory.toElementary (1 + r * (d - 1))
      (leavittAlgebra K d)).IsCentralExtension) :
    List.TFAE
      [Group.IsFinitelyPresented (leavittAlgebra K d)ˣ,
        Group.IsFinitelyPresented ((leavittAlgebra K d)ˣ ⧸ scalarUnitsSubgroup K d),
        Group.IsFinitelyPresented
          ↥(TauCeti.elementarySubgroup (Fin (1 + r * (d - 1))) (leavittAlgebra K d)),
        Group.FG (AlgebraicKTheory.UnstableK2 (1 + r * (d - 1)) (leavittAlgebra K d))] := by
  tfae_have 1 ↔ 2 := isFinitelyPresented_units_iff_quotient_scalarUnits K d
  tfae_have 1 ↔ 3 := isFinitelyPresented_units_iff_elementarySubgroup K hd r (by omega)
  tfae_have 3 ↔ 4 := isFinitelyPresented_elementarySubgroup_iff_fg_unstableK2 K d hn hce
  tfae_finish

/-- The commutator subgroup $[\mathrm{St}_n(R), K_2(n, R)] \trianglelefteq \mathrm{St}_n(R)$
contained in $K_2(n, R) = \ker(\phi_n)$. -/
noncomputable abbrev steinbergCommUnstableK2 (n : ℕ) (R : Type u) [Ring R] :
    Subgroup (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) :=
  ⁅(⊤ : Subgroup (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R)),
    (AlgebraicKTheory.toElementary n R).ker⁆

private theorem steinbergCommUnstableK2_le_ker (n : ℕ) (R : Type u) [Ring R] :
    steinbergCommUnstableK2 n R ≤ (AlgebraicKTheory.toElementary n R).ker := by
  rw [steinbergCommUnstableK2, Subgroup.commutator_le]
  intro g _ k hk
  rw [commutatorElement_def, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
    MonoidHom.mem_ker.mp hk]
  group

/-- The canonical central quotient map
$\bar{\phi}_n \colon \mathrm{St}_n(R) / [\mathrm{St}_n(R), K_2(n, R)] \to E_n(R)$ induced by
`AlgebraicKTheory.toElementary n R`. -/
noncomputable def toElementaryModCommutator (n : ℕ) (R : Type u) [Ring R] :
    (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R ⧸ steinbergCommUnstableK2 n R) →*
      ↥(TauCeti.elementarySubgroup (Fin n) R) :=
  QuotientGroup.lift (steinbergCommUnstableK2 n R) (AlgebraicKTheory.toElementary n R)
    (steinbergCommUnstableK2_le_ker n R)

/-- Unconditional central-extension property of `toElementaryModCommutator n R`: for every
associative unital ring `R` and `n : ℕ`,
$\mathrm{St}_n(R) / [\mathrm{St}_n(R), K_2(n, R)] \to E_n(R)$ is a central extension. -/
theorem isCentralExtension_toElementaryModCommutator (n : ℕ) (R : Type u) [Ring R] :
    (toElementaryModCommutator n R).IsCentralExtension where
  surjective y := by
    obtain ⟨x, rfl⟩ := AlgebraicKTheory.toElementary_surjective n R y
    exact ⟨QuotientGroup.mk x, rfl⟩
  ker_le_center q hq := by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    have hk : k ∈ (AlgebraicKTheory.toElementary n R).ker := hq
    rw [Subgroup.mem_center_iff]
    intro q'
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q'
    change QuotientGroup.mk (g * k) = QuotientGroup.mk (k * g)
    rw [QuotientGroup.eq]
    have hcomm : ⁅g⁻¹, k⁻¹⁆ ∈ steinbergCommUnstableK2 n R :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
        ((AlgebraicKTheory.toElementary n R).ker.inv_mem hk)
    have hcomm' : (g * k)⁻¹ * (k * g) = ⁅g⁻¹, k⁻¹⁆⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [hcomm']
    exact (steinbergCommUnstableK2 n R).inv_mem hcomm

/-- Unconditional universal central extension theorem for $E_n(R)$ in rank $n \ge 5$: by van der
Kallen's central closedness of $\mathrm{St}_n(R)$, the quotient map
$\bar{\phi}_n \colon \mathrm{St}_n(R) / [\mathrm{St}_n(R), K_2(n, R)] \to E_n(R)$ is a universal
central extension of $E_n(R)$ for every associative unital ring `R` (no centrality hypothesis on
$K_2(n, R)$ needed). -/
theorem isUniversalCentralExtension_toElementaryModCommutator (R : Type u) [Ring R] {n : ℕ}
    (hn : 5 ≤ n) :
    (toElementaryModCommutator n R).IsUniversalCentralExtension.{u} where
  isCentralExtension := isCentralExtension_toElementaryModCommutator n R
  existsUnique_comp_eq := by
    intro E' _ q hq
    let S := PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R
    let P : Subgroup (S × E') :=
      { carrier := {p | AlgebraicKTheory.toElementary n R p.1 = q p.2}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change AlgebraicKTheory.toElementary n R (a.1 * b.1) = q (a.2 * b.2)
          rw [map_mul, map_mul, ha, hb]
        inv_mem' := fun {a} ha ↦ by
          change AlgebraicKTheory.toElementary n R a.1⁻¹ = q a.2⁻¹
          rw [map_inv, map_inv, ha] }
    let p₁ : ↥P →* S := (MonoidHom.fst _ _).comp P.subtype
    let p₂ : ↥P →* E' := (MonoidHom.snd _ _).comp P.subtype
    have hp₁ : p₁.IsCentralExtension := by
      refine ⟨fun x ↦ ?_, fun z hz ↦ Subgroup.mem_center_iff.mpr fun y ↦ ?_⟩
      · obtain ⟨e, he⟩ := hq.surjective (AlgebraicKTheory.toElementary n R x)
        exact ⟨⟨(x, e), he.symm⟩, rfl⟩
      · have hz1 : z.1.1 = 1 := hz
        have hqz2 : q z.1.2 = 1 := by
          have hrel : AlgebraicKTheory.toElementary n R z.1.1 = q z.1.2 := z.2
          rw [hz1, map_one] at hrel
          exact hrel.symm
        have hz2 : z.1.2 ∈ Subgroup.center E' := hq.ker_le_center hqz2
        exact Subtype.ext (Prod.ext (by simp [hz1]) (Subgroup.mem_center_iff.mp hz2 y.1.2))
    have huid :=
      PaperLib.AlgebraicKTheory.isUniversalCentralExtension_id_unstableSteinbergGroup.{u, u}
        (R := R) hn
    obtain ⟨g, hg, -⟩ := huid.existsUnique_comp_eq hp₁
    let f₀ : S →* E' := p₂.comp g
    have hqf₀ : q.comp f₀ = AlgebraicKTheory.toElementary n R := by
      refine MonoidHom.ext fun x ↦ ?_
      have h1 : (g x).1.1 = x := DFunLike.congr_fun hg x
      have hrel : AlgebraicKTheory.toElementary n R (g x).1.1 = q (g x).1.2 := (g x).2
      change q (g x).1.2 = AlgebraicKTheory.toElementary n R x
      rw [← hrel, h1]
    have hC_le : steinbergCommUnstableK2 n R ≤ f₀.ker := by
      rw [steinbergCommUnstableK2, Subgroup.commutator_le]
      intro a _ b hb
      rw [MonoidHom.mem_ker, map_commutatorElement]
      have hqb : q (f₀ b) = 1 := by
        have h := DFunLike.congr_fun hqf₀ b
        simp only [MonoidHom.comp_apply] at h
        rw [h, MonoidHom.mem_ker.mp hb]
      have hbc : f₀ b ∈ Subgroup.center E' := hq.ker_le_center hqb
      rw [commutatorElement_def, Subgroup.mem_center_iff.mp hbc (f₀ a)]
      group
    let f : (S ⧸ steinbergCommUnstableK2 n R) →* E' :=
      QuotientGroup.lift (steinbergCommUnstableK2 n R) f₀ hC_le
    have hqf : q.comp f = toElementaryModCommutator n R := by
      refine MonoidHom.ext fun x ↦ ?_
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      exact DFunLike.congr_fun hqf₀ y
    have hperfS : Group.IsPerfect S :=
      PaperLib.Algebra.KTheory.UnstableSteinbergGroup.isPerfect R (by omega)
    have hperfQ : Group.IsPerfect (S ⧸ steinbergCommUnstableK2 n R) := by
      let π := QuotientGroup.mk' (steinbergCommUnstableK2 n R)
      have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
      have htop : (⊤ : Subgroup S).map π = ⊤ := Subgroup.map_top_of_surjective π hπ
      refine ⟨?_⟩
      calc
        commutator (S ⧸ steinbergCommUnstableK2 n R)
          = ⁅(⊤ : Subgroup S).map π, (⊤ : Subgroup S).map π⁆ := by rw [htop]; rfl
        _ = (commutator S).map π := (Subgroup.map_commutator ⊤ ⊤ π).symm
        _ = ⊤ := by rw [hperfS.commutator_eq_top, htop]
    exact ⟨f, hqf, fun f' hf' ↦
      MonoidHom.eq_of_comp_eq_of_ker_le_center hq.ker_le_center (hf'.trans hqf.symm)⟩

/-- Unconditional Schur-multiplier identification for $E_n(R)$ ($n \ge 5$):
$K_2(n, R) / [\mathrm{St}_n(R), K_2(n, R)] \simeq^* \mathrm{Multiplicative}(M(E_n(R)))$. -/
noncomputable def unstableK2ModCommutatorEquivSchurMultiplier (R : Type u) [Ring R] {n : ℕ}
    (hn : 5 ≤ n) :
    (toElementaryModCommutator n R).ker ≃*
      Multiplicative (Group.SchurMultiplier ↥(TauCeti.elementarySubgroup (Fin n) R)) :=
  have : Group.IsPerfect ↥(TauCeti.elementarySubgroup (Fin n) R) :=
    AlgebraicKTheory.isPerfect_elementarySubgroup R (by omega)
  (isUniversalCentralExtension_toElementaryModCommutator R hn).schurTransgressionEquiv.symm

/-- `Type 0` group-homology form of `unstableK2ModCommutatorEquivSchurMultiplier`:
unconditionally for `5 ≤ n`,
$\mathrm{Additive}(\ker(\bar{\phi}_n)) \simeq^+ H_2(E_n(R), \mathbb{Z})$. -/
noncomputable def unstableK2ModCommutatorAddEquivH2 (R : Type) [Ring R] {n : ℕ} (hn : 5 ≤ n) :
    Additive (toElementaryModCommutator n R).ker ≃+
      groupHomology.H2 (Rep.trivial ℤ ↥(TauCeti.elementarySubgroup (Fin n) R) ℤ) :=
  ((MulEquiv.toAdditive (unstableK2ModCommutatorEquivSchurMultiplier R hn)).trans
    (AddEquiv.additiveMultiplicative _)).trans
    (Group.schurMultiplierAddEquivH2 _)

private theorem fg_iff_addGroup_fg_of_mulEquiv_multiplicative {G A : Type u} [Group G]
    [AddGroup A] (e : G ≃* Multiplicative A) : Group.FG G ↔ AddGroup.FG A := by
  let e' : Additive G ≃+ A := (MulEquiv.toAdditive e).trans (AddEquiv.additiveMultiplicative A)
  let f : G → A := fun g ↦ e' (Additive.ofMul g)
  let fInv : A → G := fun a ↦ Additive.toMul (e'.symm a)
  constructor
  · intro hG
    obtain ⟨S, hS_cl, hS_fin⟩ := Group.fg_iff.mp hG
    let T : Set A := f '' S
    let H : Subgroup G :=
      { carrier := {g | f g ∈ AddSubgroup.closure T}
        one_mem' := by
          change e' (Additive.ofMul 1) ∈ AddSubgroup.closure T
          rw [ofMul_one, map_zero]
          exact AddSubgroup.zero_mem _
        mul_mem' := fun {x y} hx hy ↦ by
          change e' (Additive.ofMul (x * y)) ∈ AddSubgroup.closure T
          rw [ofMul_mul, map_add]
          exact AddSubgroup.add_mem _ hx hy
        inv_mem' := fun {x} hx ↦ by
          change e' (Additive.ofMul x⁻¹) ∈ AddSubgroup.closure T
          rw [ofMul_inv, map_neg]
          exact AddSubgroup.neg_mem _ hx }
    have hle : Subgroup.closure S ≤ H :=
      (Subgroup.closure_le H).mpr fun s hs ↦ AddSubgroup.subset_closure ⟨s, hs, rfl⟩
    refine AddGroup.fg_iff.mpr ⟨T, eq_top_iff.mpr fun a _ ↦ ?_, hS_fin.image f⟩
    have hmem : fInv a ∈ H := hle (hS_cl ▸ Subgroup.mem_top (fInv a))
    simpa [H, f, fInv] using hmem
  · intro hA
    obtain ⟨T, hT_cl, hT_fin⟩ := AddGroup.fg_iff.mp hA
    let S : Set G := fInv '' T
    let K : AddSubgroup A :=
      { carrier := {a | fInv a ∈ Subgroup.closure S}
        zero_mem' := by
          change Additive.toMul (e'.symm 0) ∈ Subgroup.closure S
          rw [map_zero, toMul_zero]
          exact Subgroup.one_mem _
        add_mem' := fun {x y} hx hy ↦ by
          change Additive.toMul (e'.symm (x + y)) ∈ Subgroup.closure S
          rw [map_add, toMul_add]
          exact Subgroup.mul_mem _ hx hy
        neg_mem' := fun {x} hx ↦ by
          change Additive.toMul (e'.symm (-x)) ∈ Subgroup.closure S
          rw [map_neg, toMul_neg]
          exact Subgroup.inv_mem _ hx }
    have hle : AddSubgroup.closure T ≤ K :=
      (AddSubgroup.closure_le K).mpr fun t ht ↦ Subgroup.subset_closure ⟨t, ht, rfl⟩
    refine Group.fg_iff.mpr ⟨S, eq_top_iff.mpr fun g _ ↦ ?_, hT_fin.image fInv⟩
    have hmem : f g ∈ K := hle (hT_cl ▸ AddSubgroup.mem_top (f g))
    simpa [K, f, fInv] using hmem

/-- Unconditional necessity: for any finitely presented ring `R` and rank `4 ≤ n`, if $E_n(R)$ is
finitely presented, then $\ker(\bar{\phi}_n) = K_2(n, R) / [\mathrm{St}_n(R), K_2(n, R)]$ is
finitely generated. -/
theorem fg_ker_toElementaryModCommutator_of_isFinitelyPresented (R : Type u) [Ring R]
    [Ring.IsFinitelyPresented R] {n : ℕ} (hn : 4 ≤ n)
    (hfp : Group.IsFinitelyPresented ↥(TauCeti.elementarySubgroup (Fin n) R)) :
    Group.FG (toElementaryModCommutator n R).ker := by
  have : Group.IsFinitelyPresented (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) :=
    AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup R hn
  obtain ⟨S, hS_fin, hS⟩ :=
    (isFinitelyPresented_iff_isFinitelyNormallyGenerated_ker
      (AlgebraicKTheory.toElementary n R)
      (AlgebraicKTheory.toElementary_surjective n R)).mp hfp
  let π := QuotientGroup.mk' (steinbergCommUnstableK2 n R)
  have hker_eq :
      (toElementaryModCommutator n R).ker = (AlgebraicKTheory.toElementary n R).ker.map π := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    constructor
    · intro hq
      exact ⟨x, hq, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rw [MonoidHom.mem_ker, ← hyx]
      exact hy
  have hnc : Subgroup.normalClosure (π '' S) = (toElementaryModCommutator n R).ker := by
    rw [← Subgroup.map_normalClosure S π (QuotientGroup.mk'_surjective _), hS, hker_eq]
  have hsub_center :
      π '' S ⊆ Subgroup.center
        (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R ⧸ steinbergCommUnstableK2 n R) := by
    intro q hq
    have hq_ker : q ∈ (toElementaryModCommutator n R).ker :=
      hnc ▸ Subgroup.subset_normalClosure hq
    exact (isCentralExtension_toElementaryModCommutator n R).ker_le_center hq_ker
  have hcl_le_center :
      Subgroup.closure (π '' S) ≤ Subgroup.center
        (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R ⧸ steinbergCommUnstableK2 n R) :=
    (Subgroup.closure_le _).mpr hsub_center
  have hcl_normal : (Subgroup.closure (π '' S)).Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    have hxc : x ∈ Subgroup.center _ := hcl_le_center hx
    rw [Subgroup.mem_center_iff.mp hxc g, mul_inv_cancel_right]
    exact hx
  have hker_cl : (toElementaryModCommutator n R).ker = Subgroup.closure (π '' S) := by
    rw [← hnc]
    exact le_antisymm
      (Subgroup.normalClosure_le_normal Subgroup.subset_closure)
      Subgroup.closure_le_normalClosure
  rw [hker_cl]
  have : Finite (π '' S) := (hS_fin.image π).to_subtype
  exact inferInstance

/-- Unconditional necessity: for any finitely presented ring `R` and rank `5 ≤ n`, if $E_n(R)$ is
finitely presented, then its Schur multiplier $M(E_n(R))$ is finitely generated. -/
theorem fg_schurMultiplier_elementarySubgroup_of_isFinitelyPresented (R : Type u) [Ring R]
    [Ring.IsFinitelyPresented R] {n : ℕ} (hn : 5 ≤ n)
    (hfp : Group.IsFinitelyPresented ↥(TauCeti.elementarySubgroup (Fin n) R)) :
    AddGroup.FG (Group.SchurMultiplier ↥(TauCeti.elementarySubgroup (Fin n) R)) :=
  (fg_iff_addGroup_fg_of_mulEquiv_multiplicative
    (unstableK2ModCommutatorEquivSchurMultiplier R hn)).mp
    (fg_ker_toElementaryModCommutator_of_isFinitelyPresented R (by omega) hfp)

/-- `Type 0` group-homology form of `fg_schurMultiplier_elementarySubgroup_of_isFinitelyPresented`:
unconditionally for a finitely presented ring `R` and `5 ≤ n`, finite presentability of $E_n(R)$
implies finite generation of $H_2(E_n(R), \mathbb{Z})$. -/
theorem fg_H2_elementarySubgroup_of_isFinitelyPresented (R : Type) [Ring R]
    [Ring.IsFinitelyPresented R] {n : ℕ} (hn : 5 ≤ n)
    (hfp : Group.IsFinitelyPresented ↥(TauCeti.elementarySubgroup (Fin n) R)) :
    AddGroup.FG
      (groupHomology.H2 (Rep.trivial ℤ ↥(TauCeti.elementarySubgroup (Fin n) R) ℤ)) := by
  have hfg := fg_schurMultiplier_elementarySubgroup_of_isFinitelyPresented R hn hfp
  let e := Group.schurMultiplierAddEquivH2 ↥(TauCeti.elementarySubgroup (Fin n) R)
  exact @AddGroup.fg_of_surjective _ _ _ _ hfg e.toAddMonoidHom e.surjective

/-- `thm:finite-presentation-reduction` (Schur multiplier isomorphism): for any commutative ring
`K`, `d : ℕ`, and `n ≥ 5`, assuming `(toElementary n (leavittAlgebra K d)).IsCentralExtension`,
$K_2(n, L_K(1, d))$ is canonically isomorphic to the homological Schur multiplier
$M(E_n(L_K(1, d)))$. -/
noncomputable def unstableK2LeavittEquivSchurMultiplier (K : Type u) [CommRing K] (d : ℕ)
    {n : ℕ} (hn : 5 ≤ n)
    (hce : (AlgebraicKTheory.toElementary n (leavittAlgebra K d)).IsCentralExtension) :
    AlgebraicKTheory.UnstableK2 n (leavittAlgebra K d) ≃*
      Multiplicative
        (Group.SchurMultiplier ↥(TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d))) :=
  AlgebraicKTheory.unstableK2EquivSchurMultiplier (leavittAlgebra K d) hn hce

/-- `Type 0` group-homology form of `unstableK2LeavittEquivSchurMultiplier`:
$\mathrm{Additive}(K_2(n, L_K(1, d))) \simeq^+ H_2(E_n(L_K(1, d)), \mathbb{Z})$. -/
noncomputable def unstableK2LeavittAddEquivH2 (K : Type) [CommRing K] (d : ℕ) {n : ℕ}
    (hn : 5 ≤ n)
    (hce : (AlgebraicKTheory.toElementary n (leavittAlgebra K d)).IsCentralExtension) :
    Additive (AlgebraicKTheory.UnstableK2 n (leavittAlgebra K d)) ≃+
      groupHomology.H2
        (Rep.trivial ℤ ↥(TauCeti.elementarySubgroup (Fin n) (leavittAlgebra K d)) ℤ) :=
  ((MulEquiv.toAdditive (unstableK2LeavittEquivSchurMultiplier K d hn hce)).trans
    (AddEquiv.additiveMultiplicative _)).trans
    (Group.schurMultiplierAddEquivH2 _)

/-- `thm:finite-presentation-reduction` (rank independence): assuming centrality for admissible
ranks $n_1 = 1 + r_1 (d - 1) \ge 5$ and $n_2 = 1 + r_2 (d - 1) \ge 5$, finite generation of
$K_2(n_1, L_K(1, d))$ is equivalent to finite generation of $K_2(n_2, L_K(1, d))$. -/
theorem fg_unstableK2_iff_of_admissible_ranks (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) (r₁ r₂ : ℕ) (hn₁ : 5 ≤ 1 + r₁ * (d - 1)) (hn₂ : 5 ≤ 1 + r₂ * (d - 1))
    (hce₁ : (AlgebraicKTheory.toElementary (1 + r₁ * (d - 1))
      (leavittAlgebra K d)).IsCentralExtension)
    (hce₂ : (AlgebraicKTheory.toElementary (1 + r₂ * (d - 1))
      (leavittAlgebra K d)).IsCentralExtension) :
    Group.FG (AlgebraicKTheory.UnstableK2 (1 + r₁ * (d - 1)) (leavittAlgebra K d)) ↔
      Group.FG (AlgebraicKTheory.UnstableK2 (1 + r₂ * (d - 1)) (leavittAlgebra K d)) :=
  (isFinitelyPresented_units_iff_fg_unstableK2 K hd r₁ hn₁ hce₁).symm.trans
    (isFinitelyPresented_units_iff_fg_unstableK2 K hd r₂ hn₂ hce₂)

/-- `thm:finite-presentation-reduction` (rank independence of finite presentability of $E_n$):
over a finite field $K$ with $d \ge 2$, finite presentability of $E_{n_1}(L_K(1, d))$ holds if
and only if it holds for every admissible rank $n_2 = 1 + r_2 (d - 1) \ge 5$ (each equivalent to
`tfae_isFinitelyPresented_units_leavittAlgebra` via `(leavittAlgebra K d)ˣ`). -/
theorem tfae_of_admissible_ranks (K : Type u) [Field K] [Finite K] {d : ℕ} (hd : 2 ≤ d)
    (r₁ r₂ : ℕ) (hn₁ : 5 ≤ 1 + r₁ * (d - 1)) (hn₂ : 5 ≤ 1 + r₂ * (d - 1)) :
    Group.IsFinitelyPresented
        ↥(TauCeti.elementarySubgroup (Fin (1 + r₁ * (d - 1))) (leavittAlgebra K d)) ↔
      Group.IsFinitelyPresented
        ↥(TauCeti.elementarySubgroup (Fin (1 + r₂ * (d - 1))) (leavittAlgebra K d)) :=
  (isFinitelyPresented_units_iff_elementarySubgroup K hd r₁ (by omega)).symm.trans
    (isFinitelyPresented_units_iff_elementarySubgroup K hd r₂ (by omega))

/-! ### 3. Proposition 8.3 (`prop:stable-Ktwo-Leavitt`) -/

/-- `prop:stable-Ktwo-Leavitt` (group isomorphism): for every finite field $K$ and every $d \ge 2$,
$K_2(L_K(1, d)) \simeq^* \{\lambda \in K^\times : \lambda^{d - 1} = 1\}$. -/
noncomputable def stableK2LeavittEquivRootsOfUnity (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) :
    PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra K d) ≃*
      ↥(powMonoidHom (α := Kˣ) (d - 1)).ker := by
  have := AlgebraicKTheory.subsingleton_algebraicK2_of_finite_field K
  exact PaperLib.Algebra.KTheory.roseAlgebraicK2EquivRootsOfUnityOfSubsingleton K hd

/-- `prop:stable-Ktwo-Leavitt` (finiteness): over any finite field $K$ ($d \ge 2$),
`PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra K d)` is finite. -/
theorem finite_algebraicK2_leavittAlgebra (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) :
    Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra K d)) :=
  (stableK2LeavittEquivRootsOfUnity K hd).toEquiv.finite_iff.mpr inferInstance

/-- `prop:stable-Ktwo-Leavitt` (cyclicity): over any finite field $K$ ($d \ge 2$),
`PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra K d)` is cyclic. -/
theorem isCyclic_algebraicK2_leavittAlgebra (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) :
    IsCyclic (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra K d)) := by
  have hcyc : IsCyclic ↥(powMonoidHom (α := Kˣ) (d - 1)).ker := Subgroup.isCyclic _
  exact isCyclic_of_surjective (stableK2LeavittEquivRootsOfUnity K hd).symm
    (stableK2LeavittEquivRootsOfUnity K hd).symm.surjective

private theorem card_ker_powMonoidHom_of_isCyclic {G : Type u} [CommGroup G] [Fintype G]
    [IsCyclic G] (m : ℕ) :
    Nat.card ↥(powMonoidHom (α := G) m).ker = Nat.gcd m (Fintype.card G) := by
  classical
  let N : ℕ := Fintype.card G
  have hN_pos : 0 < N := Fintype.card_pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = N :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans (Nat.card_eq_fintype_card (α := G))
  let g₀ : ℕ := Nat.gcd m N
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_right m hN_pos
  have hg₀_dvd_N : g₀ ∣ N := Nat.gcd_dvd_right m N
  have hg₀_dvd_m : g₀ ∣ m := Nat.gcd_dvd_left m N
  let s : ℕ := N / g₀
  have hs_mul : s * g₀ = N := Nat.div_mul_cancel hg₀_dvd_N
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
    rw [hs0, zero_mul] at hs_mul
    omega
  have hcop : Nat.Coprime (m / g₀) s := by
    have hcop' : Nat.Coprime (m / Nat.gcd m N) (N / Nat.gcd m N) :=
      Nat.coprime_div_gcd_div_gcd hg₀_pos
    exact hcop'
  let φ : Fin g₀ → ↥(powMonoidHom (α := G) m).ker := fun k ↦
    ⟨g ^ (k.1 * s), by
      change (g ^ (k.1 * s)) ^ m = 1
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord]
      have hm_eq : m = (m / g₀) * g₀ := (Nat.div_mul_cancel hg₀_dvd_m).symm
      refine ⟨k.1 * (m / g₀), ?_⟩
      calc
        k.1 * s * m = k.1 * s * ((m / g₀) * g₀) := by rw [← hm_eq]
        _ = (s * g₀) * (k.1 * (m / g₀)) := by ring
        _ = N * (k.1 * (m / g₀)) := by rw [hs_mul]⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun i j hij ↦ Fin.ext ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hpow : g ^ (i.1 * s) = g ^ (j.1 * s) := congrArg Subtype.val hij
      have hmod := (pow_eq_pow_iff_modEq.mp hpow)
      rw [hord] at hmod
      have hlt_i : i.1 * s < N := by
        rw [← hs_mul, Nat.mul_comm s g₀]
        exact Nat.mul_lt_mul_of_pos_right i.isLt hs_pos
      have hlt_j : j.1 * s < N := by
        rw [← hs_mul, Nat.mul_comm s g₀]
        exact Nat.mul_lt_mul_of_pos_right j.isLt hs_pos
      have heq_mul : i.1 * s = j.1 * s := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_j] using hmod
      exact Nat.eq_of_mul_eq_mul_right hs_pos heq_mul
    · have hx_mem : x ∈ Subgroup.zpowers g := hg x
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
      let r : ℕ := (z % (N : ℤ)).toNat
      have hN_int_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
      have hr_nonneg : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z (by omega)
      have hr_lt_int : z % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos z hN_int_pos
      have hr_lt : r < N := by omega
      have hzr : g ^ z = g ^ r := by
        have hz_eq : z = (N : ℤ) * (z / (N : ℤ)) + (r : ℤ) := by
          have hdiv := Int.mul_ediv_add_emod z (N : ℤ)
          have hr_cast : (r : ℤ) = z % (N : ℤ) := Int.toNat_of_nonneg hr_nonneg
          linarith
        rw [hz_eq, _root_.zpow_add, _root_.zpow_mul, _root_.zpow_natCast, _root_.zpow_natCast,
          ← hord, pow_orderOf_eq_one, _root_.one_zpow, one_mul]
      have hrm : (g ^ r) ^ m = 1 := by
        rw [← hzr]
        simpa [MonoidHom.mem_ker] using hx
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord] at hrm
      have hs_dvd : s ∣ r := by
        have hm_eq : m = (m / g₀) * g₀ := (Nat.div_mul_cancel hg₀_dvd_m).symm
        obtain ⟨t, ht⟩ := hrm
        have hmul_eq : s * (t * g₀) = (m / g₀) * (r * g₀) := by
          calc
            s * (t * g₀) = (s * g₀) * t := by ring
            _ = N * t := by rw [hs_mul]
            _ = r * m := ht.symm
            _ = r * ((m / g₀) * g₀) := by rw [← hm_eq]
            _ = (m / g₀) * (r * g₀) := by ring
        have h1 : s * t = (m / g₀) * r :=
          Nat.eq_of_mul_eq_mul_right hg₀_pos (by simpa [mul_assoc] using hmul_eq)
        have hdvd_prod : s ∣ (m / g₀) * r := ⟨t, h1.symm⟩
        exact hcop.symm.dvd_of_dvd_mul_left hdvd_prod
      obtain ⟨k, hk_eq⟩ := hs_dvd
      have hk_lt : k < g₀ := by
        by_contra hk_ge
        have hk' : g₀ ≤ k := Nat.le_of_not_lt hk_ge
        have hge : N ≤ r := by
          rw [hk_eq, ← hs_mul, Nat.mul_comm s g₀]
          exact (Nat.mul_comm k s) ▸ Nat.mul_le_mul_right s hk'
        omega
      refine ⟨⟨k, hk_lt⟩, Subtype.ext ?_⟩
      change g ^ (k * s) = g ^ z
      rw [hzr, hk_eq, Nat.mul_comm]
  rw [← Nat.card_eq_of_bijective φ hφ_bij, Nat.card_fin]

/-- `prop:stable-Ktwo-Leavitt` (order formula): over any finite field $K = \mathbb{F}_q$ and for
every $d \ge 2$, $|K_2(L_K(1, d))| = \gcd(d - 1, q - 1)$. -/
theorem card_algebraicK2_leavittAlgebra (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) :
    Nat.card (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra K d)) =
      Nat.gcd (d - 1) (Nat.card K - 1) := by
  classical
  cases nonempty_fintype K
  have hcard_eq : Nat.card (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra K d)) =
      Nat.card ↥(powMonoidHom (α := Kˣ) (d - 1)).ker :=
    Nat.card_congr (stableK2LeavittEquivRootsOfUnity K hd).toEquiv
  rw [hcard_eq, card_ker_powMonoidHom_of_isCyclic (d - 1), Fintype.card_units,
    Nat.card_eq_fintype_card]

/-- `prop:stable-Ktwo-Leavitt` (vanishing when $d = 2$): for every finite field $K$,
$K_2(L_K(1, 2)) = 1$. -/
theorem subsingleton_algebraicK2_leavittAlgebra_two (K : Type u) [Field K] [Finite K] :
    Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra K 2)) := by
  have hker : (powMonoidHom (α := Kˣ) (2 - 1)).ker = ⊥ := by
    ext u
    simp [MonoidHom.mem_ker]
  have e := stableK2LeavittEquivRootsOfUnity K (le_refl 2)
  refine e.toEquiv.subsingleton_congr.mpr ?_
  rw [hker]
  infer_instance

/-- `prop:stable-Ktwo-Leavitt` (vanishing when $K^\times = \{1\}$): for any finite field $K$ with
`Subsingleton Kˣ` and every $d \ge 2$, $K_2(L_K(1, d)) = 1$. -/
theorem subsingleton_algebraicK2_leavittAlgebra_of_subsingleton_units (K : Type u) [Field K]
    [Finite K] [Subsingleton Kˣ] {d : ℕ} (hd : 2 ≤ d) :
    Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra K d)) :=
  (stableK2LeavittEquivRootsOfUnity K hd).toEquiv.subsingleton

/-- `prop:stable-Ktwo-Leavitt` (vanishing when $K = \mathbb{F}_2$): for every $d \ge 2$,
$K_2(L_{\mathbb{F}_2}(1, d)) = 1$. -/
theorem subsingleton_algebraicK2_leavittAlgebra_zmod_two {d : ℕ} (hd : 2 ≤ d) :
    Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra (ZMod 2) d)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Subsingleton (ZMod 2)ˣ := by
    refine ⟨fun a b ↦ Units.ext ?_⟩
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact ((hcases a).resolve_left a.ne_zero).trans ((hcases b).resolve_left b.ne_zero).symm
  exact subsingleton_algebraicK2_leavittAlgebra_of_subsingleton_units (ZMod 2) hd

/-! ### 4. Corollary 8.4 (`cor:stabilization-obstruction`) -/

/-- Unconditional automatic centrality from injective stabilization: for any associative unital ring
`R` and any `n : ℕ`, if $\kappa_n \colon K_2(n, R) \to K_2(R)$ is injective, then
$\phi_n \colon \mathrm{St}_n(R) \to E_n(R)$ is a central extension (because $K_2(R)$ is central in
$\mathrm{St}(R)$). -/
theorem isCentralExtension_toElementary_of_injective_stabilizeUnstableK2 (R : Type u) [Ring R]
    (n : ℕ)
    (hinj : Function.Injective (AlgebraicKTheory.stabilizeUnstableK2 n R)) :
    (AlgebraicKTheory.toElementary n R).IsCentralExtension where
  surjective := AlgebraicKTheory.toElementary_surjective n R
  ker_le_center k hk := by
    rw [Subgroup.mem_center_iff]
    intro g
    let k₁ : AlgebraicKTheory.UnstableK2 n R := ⟨k, hk⟩
    let k₂ : AlgebraicKTheory.UnstableK2 n R :=
      ⟨g * k * g⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hk]
        group⟩
    have hstab_eq :
        AlgebraicKTheory.stabilizeUnstableK2 n R k₂ =
          AlgebraicKTheory.stabilizeUnstableK2 n R k₁ := by
      apply Subtype.ext
      rw [AlgebraicKTheory.coe_stabilizeUnstableK2, AlgebraicKTheory.coe_stabilizeUnstableK2]
      have hk_center :
          PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R n k ∈
            Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup R) := by
        rw [← PaperLib.Algebra.KTheory.SteinbergGroup.ker_toStableGL_eq_center R]
        simpa [k₁, AlgebraicKTheory.coe_stabilizeUnstableK2] using
          (AlgebraicKTheory.stabilizeUnstableK2 n R k₁).2
      change PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R n (g * k * g⁻¹) =
        PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R n k
      rw [map_mul, map_mul, map_inv,
        Subgroup.mem_center_iff.mp hk_center
          (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R n g),
        mul_inv_cancel_right]
    have hconj : g * k * g⁻¹ = k := congrArg Subtype.val (hinj hstab_eq)
    calc
      g * k = (g * k * g⁻¹) * g := by group
      _ = k * g := by rw [hconj]

private theorem fg_iff_fg_ker_of_finite_codomain {G Q : Type*} [Group G] [Group Q] [Finite Q]
    (f : G →* Q) : Group.FG G ↔ Group.FG f.ker := by
  constructor
  · intro hG
    let eQ : G ⧸ f.ker ≃* f.range := QuotientGroup.quotientKerEquivRange f
    have hfin_quot : Finite (G ⧸ f.ker) := eQ.toEquiv.finite_iff.mpr inferInstance
    have : f.ker.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hfin_quot
    exact Subgroup.fg_of_index_ne_zero f.ker
  · intro hker
    obtain ⟨S, hS_cl, hS_fin⟩ := Group.fg_iff.mp hker
    let eQ : G ⧸ f.ker ≃* f.range := QuotientGroup.quotientKerEquivRange f
    have hfin_quot : Finite (G ⧸ f.ker) := eQ.toEquiv.finite_iff.mpr inferInstance
    choose rep hrep using QuotientGroup.mk'_surjective f.ker
    let T : Set G := (f.ker.subtype '' S) ∪ Set.range rep
    have hT_fin : T.Finite := (hS_fin.image _).union (Set.finite_range _)
    refine Group.fg_iff.mpr ⟨T, eq_top_iff.mpr fun g _ ↦ ?_, hT_fin⟩
    let q := QuotientGroup.mk' f.ker g
    have hdiff : g * (rep q)⁻¹ ∈ f.ker := by
      rw [← QuotientGroup.ker_mk' f.ker, MonoidHom.mem_ker, map_mul, map_inv, hrep q,
        mul_inv_cancel]
    have hk_cl : (⟨g * (rep q)⁻¹, hdiff⟩ : ↥f.ker) ∈ Subgroup.closure S :=
      hS_cl ▸ Subgroup.mem_top _
    have hk_T : g * (rep q)⁻¹ ∈ Subgroup.closure T := by
      have hmap : (Subgroup.closure S).map f.ker.subtype ≤ Subgroup.closure T := by
        rw [MonoidHom.map_closure]
        exact Subgroup.closure_mono Set.subset_union_left
      exact hmap ⟨_, hk_cl, rfl⟩
    have hrep_T : rep q ∈ Subgroup.closure T := Subgroup.subset_closure (Or.inr ⟨q, rfl⟩)
    simpa only [inv_mul_cancel_right] using Subgroup.mul_mem _ hk_T hrep_T

/-- Unconditional stabilization-kernel finite-generation equivalence: over any finite field $K$, for
$d \ge 2$ and every $n : \mathbb{N}$, $K_2(n, L_K(1, d))$ is finitely generated if and only if
$\ker(\kappa_n \colon K_2(n, L_K(1, d)) \to K_2(L_K(1, d)))$ is finitely generated (since
$K_2(L_K(1, d))$ is finite by Proposition 8.3). -/
theorem fg_unstableK2_iff_fg_ker_stabilizeUnstableK2 (K : Type u) [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) (n : ℕ) :
    Group.FG (AlgebraicKTheory.UnstableK2 n (leavittAlgebra K d)) ↔
      Group.FG (AlgebraicKTheory.stabilizeUnstableK2 n (leavittAlgebra K d)).ker := by
  have : Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra K d)) :=
    finite_algebraicK2_leavittAlgebra K hd
  exact fg_iff_fg_ker_of_finite_codomain
    (AlgebraicKTheory.stabilizeUnstableK2 n (leavittAlgebra K d))

/-- `cor:stabilization-obstruction` (unconditional sufficiency): over a finite field $K$, for
$d \ge 2$ and $n = 1 + r(d - 1) \ge 4$, if $\ker(\kappa_n)$ is finitely generated, then
$L_K(1, d)^\times$ is finitely presented (no centrality hypothesis `hce` needed). -/
theorem isFinitelyPresented_units_of_fg_ker_stabilizeUnstableK2 (K : Type u) [Field K] [Finite K]
    {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (hn : 4 ≤ 1 + r * (d - 1))
    (hfg : Group.FG
      (AlgebraicKTheory.stabilizeUnstableK2 (1 + r * (d - 1)) (leavittAlgebra K d)).ker) :
    Group.IsFinitelyPresented (leavittAlgebra K d)ˣ :=
  isFinitelyPresented_units_of_fg_unstableK2 K hd r hn
    ((fg_unstableK2_iff_fg_ker_stabilizeUnstableK2 K hd (1 + r * (d - 1))).mpr hfg)

/-- `cor:stabilization-obstruction` (criterion): over a finite field $K$, for $d \ge 2$ and
$n = 1 + r(d - 1) \ge 5$, assuming `hce`, $L_K(1, d)^\times$ is finitely presented if and only if
$\ker(\kappa_n \colon K_2(n, L_K(1, d)) \to K_2(L_K(1, d)))$ is finitely generated. -/
theorem isFinitelyPresented_units_iff_fg_ker_stabilizeUnstableK2 (K : Type u) [Field K] [Finite K]
    {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (hn : 5 ≤ 1 + r * (d - 1))
    (hce : (AlgebraicKTheory.toElementary (1 + r * (d - 1))
      (leavittAlgebra K d)).IsCentralExtension) :
    Group.IsFinitelyPresented (leavittAlgebra K d)ˣ ↔
      Group.FG
        (AlgebraicKTheory.stabilizeUnstableK2 (1 + r * (d - 1)) (leavittAlgebra K d)).ker :=
  (isFinitelyPresented_units_iff_fg_unstableK2 K hd r hn hce).trans
    (fg_unstableK2_iff_fg_ker_stabilizeUnstableK2 K hd (1 + r * (d - 1)))

/-- `cor:stabilization-obstruction` (unconditional injective specialization): for a finite field
$K$, $d \ge 2$, and $n = 1 + r(d - 1) \ge 4$, if $\kappa_n \colon K_2(n, L_K(1, d)) \to
K_2(L_K(1, d))$ is injective, then both $L_K(1, d)^\times$ and $L_K(1, d)^\times / K^\times$ are
finitely presented (no centrality hypothesis `hce` needed). -/
theorem isFinitelyPresented_units_and_quotient_of_injective_stabilizeUnstableK2 (K : Type u)
    [Field K] [Finite K] {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (hn : 4 ≤ 1 + r * (d - 1))
    (hinj : Function.Injective
      (AlgebraicKTheory.stabilizeUnstableK2 (1 + r * (d - 1)) (leavittAlgebra K d))) :
    Group.IsFinitelyPresented (leavittAlgebra K d)ˣ ∧
      Group.IsFinitelyPresented ((leavittAlgebra K d)ˣ ⧸ scalarUnitsSubgroup K d) := by
  have hbot : (AlgebraicKTheory.stabilizeUnstableK2 (1 + r * (d - 1)) (leavittAlgebra K d)).ker =
      ⊥ :=
    (MonoidHom.ker_eq_bot_iff _).mpr hinj
  have hfg : Group.FG
      (AlgebraicKTheory.stabilizeUnstableK2 (1 + r * (d - 1)) (leavittAlgebra K d)).ker := by
    rw [hbot]
    infer_instance
  have hfp := isFinitelyPresented_units_of_fg_ker_stabilizeUnstableK2 K hd r hn hfg
  exact ⟨hfp, (isFinitelyPresented_units_iff_quotient_scalarUnits K d).mp hfp⟩

/-! ### 5. Corollary 8.5 (`cor:Ftwo-finite-presentation`) -/

private noncomputable def schurMultiplierCongr {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : Group.SchurMultiplier G₁ ≃+ Group.SchurMultiplier G₂ := by
  let map2 : (G₁ × G₁ →₀ ℤ) ≃ₗ[ℤ] (G₂ × G₂ →₀ ℤ) :=
    Finsupp.domLCongr (e.toEquiv.prodCongr e.toEquiv)
  let map3 : (G₁ × G₁ × G₁ →₀ ℤ) ≃ₗ[ℤ] (G₂ × G₂ × G₂ →₀ ℤ) :=
    Finsupp.domLCongr (e.toEquiv.prodCongr (e.toEquiv.prodCongr e.toEquiv))
  let map1 : (G₁ →₀ ℤ) ≃ₗ[ℤ] (G₂ →₀ ℤ) := Finsupp.domLCongr e.toEquiv
  have hm (u v : G₁) : e.toEquiv (u * v) = e.toEquiv u * e.toEquiv v := map_mul e u v
  have hcomm2 :
      (Group.barD₂ G₂).comp map2.toLinearMap = map1.toLinearMap.comp (Group.barD₂ G₁) := by
    refine Finsupp.lhom_ext fun ⟨a, b⟩ n ↦ ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [Group.barD₂_single, map_add, map_sub]
    simp only [map2, map1, Finsupp.domLCongr_single, Equiv.prodCongr_apply, Prod.map_apply,
      Group.barD₂_single, hm]
  have hcomm3 :
      (Group.barD₃ G₂).comp map3.toLinearMap = map2.toLinearMap.comp (Group.barD₃ G₁) := by
    refine Finsupp.lhom_ext fun ⟨a, b, c⟩ n ↦ ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [Group.barD₃_single, map_sub, map_add, map_sub]
    simp only [map3, map2, Finsupp.domLCongr_single, Equiv.prodCongr_apply, Prod.map_apply,
      Group.barD₃_single, hm]
  have hker (z : ↥(LinearMap.ker (Group.barD₂ G₁))) :
      map2 z.1 ∈ LinearMap.ker (Group.barD₂ G₂) := by
    rw [LinearMap.mem_ker]
    have h := DFunLike.congr_fun hcomm2 z.1
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h
    rw [h, LinearMap.mem_ker.mp z.2, map_zero]
  have hker_inv (z : ↥(LinearMap.ker (Group.barD₂ G₂))) :
      map2.symm z.1 ∈ LinearMap.ker (Group.barD₂ G₁) := by
    rw [LinearMap.mem_ker]
    apply map1.injective
    rw [map_zero]
    have h := DFunLike.congr_fun hcomm2 (map2.symm z.1)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply] at h
    exact h.symm.trans (LinearMap.mem_ker.mp z.2)
  let kerEquiv : ↥(LinearMap.ker (Group.barD₂ G₁)) ≃ₗ[ℤ] ↥(LinearMap.ker (Group.barD₂ G₂)) :=
    { toFun := fun z ↦ ⟨map2 z.1, hker z⟩
      invFun := fun z ↦ ⟨map2.symm z.1, hker_inv z⟩
      left_inv := fun z ↦ Subtype.ext (map2.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (map2.apply_symm_apply z.1)
      map_add' := fun x y ↦ Subtype.ext (map_add map2 x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul map2 r x.1) }
  let P₁ := (LinearMap.range (Group.barD₃ G₁)).comap (LinearMap.ker (Group.barD₂ G₁)).subtype
  let P₂ := (LinearMap.range (Group.barD₃ G₂)).comap (LinearMap.ker (Group.barD₂ G₂)).subtype
  have hle₁₂ : P₁ ≤ LinearMap.ker ((Submodule.mkQ P₂).comp kerEquiv.toLinearMap) := by
    rintro z ⟨y, hy⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨map3 y, ?_⟩
    have h := DFunLike.congr_fun hcomm3 y
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h
    exact h.trans (congrArg map2 hy)
  have hle₂₁ : P₂ ≤ LinearMap.ker ((Submodule.mkQ P₁).comp kerEquiv.symm.toLinearMap) := by
    rintro z ⟨y, hy⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨map3.symm y, ?_⟩
    apply map2.injective
    have h := DFunLike.congr_fun hcomm3 (map3.symm y)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply] at h
    exact h.symm.trans (hy.trans (map2.apply_symm_apply z.1).symm)
  let fwd : Group.SchurMultiplier G₁ →ₗ[ℤ] Group.SchurMultiplier G₂ :=
    Submodule.liftQ P₁ ((Submodule.mkQ P₂).comp kerEquiv.toLinearMap) hle₁₂
  let bwd : Group.SchurMultiplier G₂ →ₗ[ℤ] Group.SchurMultiplier G₁ :=
    Submodule.liftQ P₂ ((Submodule.mkQ P₁).comp kerEquiv.symm.toLinearMap) hle₂₁
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun q ↦ by
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective P₁ q
        change Submodule.Quotient.mk (p := P₁) (kerEquiv.symm (kerEquiv z)) =
          Submodule.Quotient.mk (p := P₁) z
        rw [kerEquiv.symm_apply_apply]
      right_inv := fun q ↦ by
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective P₂ q
        change Submodule.Quotient.mk (p := P₂) (kerEquiv (kerEquiv.symm z)) =
          Submodule.Quotient.mk (p := P₂) z
        rw [kerEquiv.apply_symm_apply]
      map_add' := map_add fwd }

/-- Over $\mathbb{F}_2 = \mathrm{ZMod}\;2$, for $d \ge 2$ and $n = 1 + r(d - 1) \ge 2$,
$\Theta_C$ restricts to a group isomorphism $E_n(L_{\mathbb{F}_2}(1, d)) \simeq^*
L_{\mathbb{F}_2}(1, d)^\times$. -/
noncomputable def elementaryZModTwoEquivUnits {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    (hn : 2 ≤ 1 + r * (d - 1)) :
    ↥(TauCeti.elementarySubgroup (Fin (1 + r * (d - 1))) (leavittAlgebra (ZMod 2) d)) ≃*
      (leavittAlgebra (ZMod 2) d)ˣ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : NeZero d := ⟨by omega⟩
  let n : ℕ := 1 + r * (d - 1)
  have hsub_u : Subsingleton (ZMod 2)ˣ := by
    refine ⟨fun a b ↦ Units.ext ?_⟩
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact ((hcases a).resolve_left a.ne_zero).trans ((hcases b).resolve_left b.ne_zero).symm
  have hE_top : TauCeti.elementarySubgroup (Fin n) (leavittAlgebra (ZMod 2) d) = ⊤ := by
    rw [eq_top_iff]
    intro U _
    obtain ⟨E, hE, D, ⟨D₀, hD₀, rfl⟩, rfl⟩ :=
      exists_mul_mem_elementarySubgroup_map_diagonalSubgroup_leavittAlgebra (ZMod 2) hd hn U
    obtain ⟨t, rfl⟩ := mem_diagonalSubgroup_iff_exists_diagGL.mp hD₀
    have ht1 : t = 1 := funext fun i ↦ hsub_u.elim (t i) 1
    rw [ht1, map_one, map_one, mul_one]
    exact hE
  exact ((MulEquiv.subgroupCongr hE_top).trans Subgroup.topEquiv).trans
    (thetaUnitsEquiv (ZMod 2) (iteratedLeafSet d r))

/-- Unconditional Schur-multiplier identification over $K = \mathbb{F}_2$: for $d \ge 2$ and
$n = 1 + r(d - 1) \ge 5$,
$K_2(n, L_{\mathbb{F}_2}(1, d)) / [\mathrm{St}_n, K_2(n, L_{\mathbb{F}_2}(1, d))] \simeq^*
\mathrm{Multiplicative}(M(L_{\mathbb{F}_2}(1, d)^\times))$. -/
noncomputable def unstableK2ModCommutatorZModTwoEquivSchurMultiplierUnits {d : ℕ} (hd : 2 ≤ d)
    (r : ℕ) (hn : 5 ≤ 1 + r * (d - 1)) :
    (toElementaryModCommutator (1 + r * (d - 1)) (leavittAlgebra (ZMod 2) d)).ker ≃*
      Multiplicative (Group.SchurMultiplier (leavittAlgebra (ZMod 2) d)ˣ) :=
  (unstableK2ModCommutatorEquivSchurMultiplier (leavittAlgebra (ZMod 2) d) hn).trans
    (AddEquiv.toMultiplicative (schurMultiplierCongr (elementaryZModTwoEquivUnits hd r (by omega))))

/-- Unconditional group-homology `H2` identification over $K = \mathbb{F}_2$: for $d \ge 2$ and
$n = 1 + r(d - 1) \ge 5$,
$\mathrm{Additive}(\ker(\bar{\phi}_n)) \simeq^+ H_2(L_{\mathbb{F}_2}(1, d)^\times, \mathbb{Z})$. -/
noncomputable def unstableK2ModCommutatorZModTwoAddEquivH2Units {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    (hn : 5 ≤ 1 + r * (d - 1)) :
    Additive (toElementaryModCommutator (1 + r * (d - 1)) (leavittAlgebra (ZMod 2) d)).ker ≃+
      groupHomology.H2 (Rep.trivial ℤ (leavittAlgebra (ZMod 2) d)ˣ ℤ) :=
  ((MulEquiv.toAdditive (unstableK2ModCommutatorZModTwoEquivSchurMultiplierUnits hd r hn)).trans
    (AddEquiv.additiveMultiplicative _)).trans
    (Group.schurMultiplierAddEquivH2 _)

/-- `cor:Ftwo-finite-presentation` (part 1, Schur multiplier form): over $K = \mathbb{F}_2$, for
$d \ge 2$ and $n = 1 + r(d - 1) \ge 5$, assuming `hce`,
$K_2(n, L_{\mathbb{F}_2}(1, d)) \simeq^*
\mathrm{Multiplicative}(M(L_{\mathbb{F}_2}(1, d)^\times))$. -/
noncomputable def unstableK2ZModTwoEquivSchurMultiplierUnits {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    (hn : 5 ≤ 1 + r * (d - 1))
    (hce : (AlgebraicKTheory.toElementary (1 + r * (d - 1))
      (leavittAlgebra (ZMod 2) d)).IsCentralExtension) :
    AlgebraicKTheory.UnstableK2 (1 + r * (d - 1)) (leavittAlgebra (ZMod 2) d) ≃*
      Multiplicative (Group.SchurMultiplier (leavittAlgebra (ZMod 2) d)ˣ) :=
  (unstableK2LeavittEquivSchurMultiplier (ZMod 2) d hn hce).trans
    (AddEquiv.toMultiplicative (schurMultiplierCongr (elementaryZModTwoEquivUnits hd r (by omega))))

/-- `cor:Ftwo-finite-presentation` (part 1, group homology `H2` form): over $K = \mathbb{F}_2$,
for $d \ge 2$ and $n = 1 + r(d - 1) \ge 5$, assuming `hce`,
$\mathrm{Additive}(K_2(n, L_{\mathbb{F}_2}(1, d))) \simeq^+
H_2(L_{\mathbb{F}_2}(1, d)^\times, \mathbb{Z})$. -/
noncomputable def unstableK2ZModTwoAddEquivH2Units {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    (hn : 5 ≤ 1 + r * (d - 1))
    (hce : (AlgebraicKTheory.toElementary (1 + r * (d - 1))
      (leavittAlgebra (ZMod 2) d)).IsCentralExtension) :
    Additive (AlgebraicKTheory.UnstableK2 (1 + r * (d - 1)) (leavittAlgebra (ZMod 2) d)) ≃+
      groupHomology.H2 (Rep.trivial ℤ (leavittAlgebra (ZMod 2) d)ˣ ℤ) :=
  ((MulEquiv.toAdditive (unstableK2ZModTwoEquivSchurMultiplierUnits hd r hn hce)).trans
    (AddEquiv.additiveMultiplicative _)).trans
    (Group.schurMultiplierAddEquivH2 _)

/-- `cor:Ftwo-finite-presentation` (unconditional forward direction of part 2, Schur multiplier
form): over $K = \mathbb{F}_2$ and $d \ge 2$, if $L_{\mathbb{F}_2}(1, d)^\times$ is finitely
presented, then $M(L_{\mathbb{F}_2}(1, d)^\times)$ is finitely generated (no centrality hypothesis
`hce` needed). -/
theorem fg_schurMultiplier_units_zmod_two_of_isFinitelyPresented {d : ℕ} (hd : 2 ≤ d)
    (hfp : Group.IsFinitelyPresented (leavittAlgebra (ZMod 2) d)ˣ) :
    AddGroup.FG (Group.SchurMultiplier (leavittAlgebra (ZMod 2) d)ˣ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Ring.IsFinitelyPresented (leavittAlgebra (ZMod 2) d) :=
    Ring.isFinitelyPresented_leavittAlgebra_of_finite (ZMod 2) d
  have hn : 5 ≤ 1 + 4 * (d - 1) := by omega
  have hfpE : Group.IsFinitelyPresented
      ↥(TauCeti.elementarySubgroup (Fin (1 + 4 * (d - 1))) (leavittAlgebra (ZMod 2) d)) :=
    (isFinitelyPresented_units_iff_elementarySubgroup (ZMod 2) hd 4 (by omega)).mp hfp
  have hfgE :=
    fg_schurMultiplier_elementarySubgroup_of_isFinitelyPresented (leavittAlgebra (ZMod 2) d)
      hn hfpE
  let e := schurMultiplierCongr (elementaryZModTwoEquivUnits hd 4 (by omega))
  exact @AddGroup.fg_of_surjective _ _ _ _ hfgE e.toAddMonoidHom e.surjective

/-- `cor:Ftwo-finite-presentation` (unconditional forward direction of part 2, `H2` form): over
$K = \mathbb{F}_2$ and $d \ge 2$, if $L_{\mathbb{F}_2}(1, d)^\times$ is finitely presented, then
$H_2(L_{\mathbb{F}_2}(1, d)^\times, \mathbb{Z})$ is finitely generated (no centrality hypothesis
`hce` needed). -/
theorem fg_H2_units_zmod_two_of_isFinitelyPresented {d : ℕ} (hd : 2 ≤ d)
    (hfp : Group.IsFinitelyPresented (leavittAlgebra (ZMod 2) d)ˣ) :
    AddGroup.FG (groupHomology.H2 (Rep.trivial ℤ (leavittAlgebra (ZMod 2) d)ˣ ℤ)) := by
  have hfg := fg_schurMultiplier_units_zmod_two_of_isFinitelyPresented hd hfp
  let e := Group.schurMultiplierAddEquivH2 (leavittAlgebra (ZMod 2) d)ˣ
  exact @AddGroup.fg_of_surjective _ _ _ _ hfg e.toAddMonoidHom e.surjective

/-- `cor:Ftwo-finite-presentation` (part 2): over $K = \mathbb{F}_2$, for $d \ge 2$, assuming
centrality at some admissible rank $n = 1 + r(d - 1) \ge 5$, $L_{\mathbb{F}_2}(1, d)^\times$ is
finitely presented if and only if $H_2(L_{\mathbb{F}_2}(1, d)^\times, \mathbb{Z})$
(`Group.SchurMultiplier`) is finitely generated. -/
theorem isFinitelyPresented_units_zmod_two_iff_fg_schurMultiplier {d : ℕ} (hd : 2 ≤ d)
    (hce : ∃ r : ℕ, 5 ≤ 1 + r * (d - 1) ∧
      (AlgebraicKTheory.toElementary (1 + r * (d - 1))
        (leavittAlgebra (ZMod 2) d)).IsCentralExtension) :
    Group.IsFinitelyPresented (leavittAlgebra (ZMod 2) d)ˣ ↔
      AddGroup.FG (Group.SchurMultiplier (leavittAlgebra (ZMod 2) d)ˣ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨r, hn, hce⟩ := hce
  let e := unstableK2ZModTwoEquivSchurMultiplierUnits hd r hn hce
  exact (isFinitelyPresented_units_iff_fg_unstableK2 (ZMod 2) hd r hn hce).trans
    (fg_iff_addGroup_fg_of_mulEquiv_multiplicative e)

/-- `cor:Ftwo-finite-presentation` (part 2, group homology `H2` form): over $K = \mathbb{F}_2$,
for $d \ge 2$, assuming centrality at some admissible rank $n = 1 + r(d - 1) \ge 5$,
$L_{\mathbb{F}_2}(1, d)^\times$ is finitely presented if and only if
$H_2(L_{\mathbb{F}_2}(1, d)^\times, \mathbb{Z})$ (`groupHomology.H2`) is finitely generated. -/
theorem isFinitelyPresented_units_zmod_two_iff_fg_H2 {d : ℕ} (hd : 2 ≤ d)
    (hce : ∃ r : ℕ, 5 ≤ 1 + r * (d - 1) ∧
      (AlgebraicKTheory.toElementary (1 + r * (d - 1))
        (leavittAlgebra (ZMod 2) d)).IsCentralExtension) :
    Group.IsFinitelyPresented (leavittAlgebra (ZMod 2) d)ˣ ↔
      AddGroup.FG (groupHomology.H2 (Rep.trivial ℤ (leavittAlgebra (ZMod 2) d)ˣ ℤ)) := by
  let e : Group.SchurMultiplier (leavittAlgebra (ZMod 2) d)ˣ ≃+
      groupHomology.H2 (Rep.trivial ℤ (leavittAlgebra (ZMod 2) d)ˣ ℤ) :=
    Group.schurMultiplierAddEquivH2 (leavittAlgebra (ZMod 2) d)ˣ
  refine (isFinitelyPresented_units_zmod_two_iff_fg_schurMultiplier hd hce).trans
    ⟨fun hfg ↦ ?_, fun hfg ↦ ?_⟩
  · exact @AddGroup.fg_of_surjective _ _ _ _ hfg e.toAddMonoidHom e.surjective
  · exact @AddGroup.fg_of_surjective _ _ _ _ hfg e.symm.toAddMonoidHom e.symm.surjective

/-- `cor:Ftwo-finite-presentation` (part 3): over $K = \mathbb{F}_2$, if $\kappa_n$ is injective
for $n = 1 + r(d - 1) \ge 5$ ($d \ge 2$), then $K_2(n, L_{\mathbb{F}_2}(1, d)) = 1$ and
$\mathrm{St}_n(L_{\mathbb{F}_2}(1, d)) \simeq^* E_n(L_{\mathbb{F}_2}(1, d)) \simeq^*
L_{\mathbb{F}_2}(1, d)^\times$. -/
theorem subsingleton_unstableK2_and_steinbergEquiv_zmod_two_of_injective {d : ℕ} (hd : 2 ≤ d)
    (r : ℕ) (hn : 5 ≤ 1 + r * (d - 1))
    (hinj : Function.Injective
      (AlgebraicKTheory.stabilizeUnstableK2 (1 + r * (d - 1)) (leavittAlgebra (ZMod 2) d))) :
    let n := 1 + r * (d - 1)
    Subsingleton (AlgebraicKTheory.UnstableK2 n (leavittAlgebra (ZMod 2) d)) ∧
      Nonempty
        (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n (leavittAlgebra (ZMod 2) d) ≃*
          ↥(TauCeti.elementarySubgroup (Fin n) (leavittAlgebra (ZMod 2) d))) ∧
      Nonempty
        (↥(TauCeti.elementarySubgroup (Fin n) (leavittAlgebra (ZMod 2) d)) ≃*
          (leavittAlgebra (ZMod 2) d)ˣ) := by
  let n : ℕ := 1 + r * (d - 1)
  have hsub_stable :
      Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra (ZMod 2) d)) :=
    subsingleton_algebraicK2_leavittAlgebra_zmod_two hd
  have hsub_un : Subsingleton (AlgebraicKTheory.UnstableK2 n (leavittAlgebra (ZMod 2) d)) :=
    hinj.subsingleton
  have hbij_toEl :
      Function.Bijective (AlgebraicKTheory.toElementary n (leavittAlgebra (ZMod 2) d)) := by
    refine ⟨(injective_iff_map_eq_one _).mpr fun x hx ↦ ?_,
      AlgebraicKTheory.toElementary_surjective n _⟩
    have h1 : (⟨x, MonoidHom.mem_ker.mpr hx⟩ :
        AlgebraicKTheory.UnstableK2 n (leavittAlgebra (ZMod 2) d)) = 1 :=
      hsub_un.elim _ _
    exact congrArg Subtype.val h1
  exact ⟨hsub_un, ⟨MulEquiv.ofBijective _ hbij_toEl⟩, ⟨elementaryZModTwoEquivUnits hd r (by omega)⟩⟩

/-! ### 6. Non-vacuity witness -/

/-- Unconditional non-degenerate non-vacuity witness instantiating the unconditional finite-
presentability equivalences and sufficiency/necessity criteria for $L_{\mathbb{F}_2}(1, 2)$ in rank
$n = 5$, the central-extension criterion on $\mathbb{F}_2$, a nontrivial cyclic stable $K_2$
witness $|K_2(L_{\mathbb{F}_3}(1, 3))| = 2$, vanishing of $K_2(L_{\mathbb{F}_2}(1, 2))$, and the
isomorphism $E_5(L_{\mathbb{F}_2}(1, 2)) \simeq^* L_{\mathbb{F}_2}(1, 2)^\times$. -/
theorem witness_finitePresentability :
    (Group.IsFinitelyPresented (leavittAlgebra (ZMod 2) 2)ˣ ↔
        Group.IsFinitelyPresented
          ((leavittAlgebra (ZMod 2) 2)ˣ ⧸ scalarUnitsSubgroup (ZMod 2) 2)) ∧
      (Group.IsFinitelyPresented (leavittAlgebra (ZMod 2) 2)ˣ ↔
        Group.IsFinitelyPresented
          ↥(TauCeti.elementarySubgroup (Fin 5) (leavittAlgebra (ZMod 2) 2))) ∧
      (Group.IsFinitelyPresented (leavittAlgebra (ZMod 2) 2)ˣ ↔
        (AlgebraicKTheory.toElementary 5
          (leavittAlgebra (ZMod 2) 2)).ker.IsFinitelyNormallyGenerated) ∧
      (Group.FG (AlgebraicKTheory.UnstableK2 5 (leavittAlgebra (ZMod 2) 2)) →
        Group.IsFinitelyPresented (leavittAlgebra (ZMod 2) 2)ˣ) ∧
      (Function.Injective
          (AlgebraicKTheory.stabilizeUnstableK2 5 (leavittAlgebra (ZMod 2) 2)) →
        Group.IsFinitelyPresented (leavittAlgebra (ZMod 2) 2)ˣ ∧
          Group.IsFinitelyPresented
            ((leavittAlgebra (ZMod 2) 2)ˣ ⧸ scalarUnitsSubgroup (ZMod 2) 2)) ∧
      (Group.IsFinitelyPresented (leavittAlgebra (ZMod 2) 2)ˣ →
        AddGroup.FG (groupHomology.H2 (Rep.trivial ℤ (leavittAlgebra (ZMod 2) 2)ˣ ℤ))) ∧
      (AlgebraicKTheory.toElementary 5 (ZMod 2)).IsCentralExtension ∧
      Nat.card (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra (ZMod 3) 3)) = 2 ∧
      Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 (leavittAlgebra (ZMod 2) 2)) ∧
      Nonempty
        (↥(TauCeti.elementarySubgroup (Fin 5) (leavittAlgebra (ZMod 2) 2)) ≃*
          (leavittAlgebra (ZMod 2) 2)ˣ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsub_mod2 : Subsingleton (AlgebraicKTheory.UnstableK2 5 (ZMod 2)) :=
    AlgebraicKTheory.subsingleton_unstableK2_modTwo (by decide)
  have hce_mod2 : (AlgebraicKTheory.toElementary 5 (ZMod 2)).IsCentralExtension :=
    isCentralExtension_toElementary_of_injective_stabilizeUnstableK2 (ZMod 2) 5
      (Function.injective_of_subsingleton _)
  refine ⟨isFinitelyPresented_units_iff_quotient_scalarUnits (ZMod 2) 2,
    isFinitelyPresented_units_iff_elementarySubgroup (ZMod 2) (le_refl 2) 4 (by omega),
    isFinitelyPresented_units_iff_isFinitelyNormallyGenerated_ker_toElementary
      (ZMod 2) (le_refl 2) 4 (by omega),
    isFinitelyPresented_units_of_fg_unstableK2 (ZMod 2) (le_refl 2) 4 (by omega),
    isFinitelyPresented_units_and_quotient_of_injective_stabilizeUnstableK2
      (ZMod 2) (le_refl 2) 4 (by omega),
    fg_H2_units_zmod_two_of_isFinitelyPresented (le_refl 2),
    hce_mod2,
    ?_, subsingleton_algebraicK2_leavittAlgebra_zmod_two (le_refl 2),
    ⟨elementaryZModTwoEquivUnits (le_refl 2) 4 (by omega)⟩⟩
  rw [card_algebraicK2_leavittAlgebra (ZMod 3) (by decide : 2 ≤ 3),
    Nat.card_eq_fintype_card, ZMod.card]
  decide

end Papers.arxiv_2607_10351

end
