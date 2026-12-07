module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sinclair, "An operator-theory
   construction on geometric lattices", arXiv:2603.24949 (v2), https://arxiv.org/abs/2603.24949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24949.RadialJacobi
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection

/-!
# Projective Geometries and $q$-Hahn-Type Jacobi Coefficients

This module formalizes Section 5.3 ("Projective geometries and $q$-Hahn-type coefficients") of
Thomas Sinclair, "An operator-theory construction on geometric lattices" (`arXiv:2603.24949v2`)
under standard Lean axioms:

1. **$q$-numbers $[m]_q$**: definition `qNumber`, equivalence with `QAnalogue.qInt` and
   `qBinom q m 1` for $q > 1$, positivity, and consecutive difference $[k+1]_q - [k]_q = q^k$.
2. **Projective geometry $\mathrm{PG}(r-1, q)$**: rank, layer cardinalities, atom characterization,
   atom counts, upward cover counts, and the explicit $q$-Hahn-type radial Jacobi coefficients
   $\beta_k = \frac{q^k}{2}\sqrt{[k+1]_q [r-k]_q}$ on `Submodule Fq (Fin r → Fq)`.
3. **Radial invariance, continuant recurrence, and resolvent**: transitivity of $\mathrm{GL}_r(F_q)$
   on subspaces of equal dimension, hamiltonian invariance of `radialSubspace`, vacuum moment
   reduction, continuant recurrence for $D^{(r,q)}_k(t)$, repaired $(0,0)$-resolvent and top-rank
   $(r,r)$-resolvent, and a concrete counterexample on $\mathrm{PG}(1, 2)$ to the leading-minor
   $(0,0)$-resolvent formula.
4. **Affine geometries $\mathrm{AG}(r, q)$**: scoped `Fintype`, `IsAtomistic`, and
   `IsUpperModularLattice` instances on `AffineSubspace Fq (Fin r → Fq)`, rank and layer
   cardinalities $M_k(r, q) = q^{r-k}\binom{r}{k}_q$, atom and upward-cover counts, and the
   radial Jacobi coefficients $\beta_0 = \frac{1}{2}\sqrt{q^r}$ and
   $\beta_k = \frac{(q-1)q^{k-1}}{2}\sqrt{q [k]_q [r-k+1]_q}
   = \frac{1}{2}(q-1)q^{k-1/2}\sqrt{[k]_q [r-k+1]_q}$ ($1 \le k \le r$), together with a
   counterexample on $\mathrm{AG}(1, 2)$ showing that the displayed formula in Remark 5.7 vanishes
   at $k = 0$ whereas $\beta_0 = \frac{1}{2}\sqrt{2} > 0$.

## Main declarations

- `qNumber`, `qNumber_def`, `qNumber_zero`, `qNumber_one`, `qNumber_eq_qInt`,
  `qNumber_eq_qBinom_one`, `qNumber_nonneg`, `qNumber_pos`, `qNumber_succ_sub`
- `covBy_submodule_iff`, `rk_submodule`, `latticeRank_submodule`, `layerCard_submodule`,
  `isAtom_submodule_iff`, `atomCount_submodule`, `card_covBy_submodule`, `jacobiBeta_projGeom`
- `exists_linearEquiv_map_submodule_eq`, `exists_orderIso_submodule_eq`,
  `radialSubspace_invariant_projGeom`, `vacuum_pow_moment_projGeom`,
  `vacuum_aeval_moment_projGeom`, `jacobiDetPoly_projGeom_succ`, `jacobiDetEval_projGeom_succ`,
  `jacobiResolvent_zero_projGeom`, `inner_radialVec_zero_inverse_radialCompression_projGeom`,
  `jacobiResolvent_last_projGeom`, `projGeom_zmod2_fin2_resolvent_counterexample`
- `isAtom_affineSubspace_iff`, `instIsAtomisticAffineSubspace`, `covBy_affineSubspace_iff`,
  `instIsUpperModularLatticeAffineSubspace`, `rk_affineSubspace`, `latticeRank_affineSubspace`,
  `layerCard_affineSubspace`, `atomCount_affineSubspace`, `card_covBy_affineSubspace`,
  `jacobiBeta_affineGeom_zero`, `jacobiBeta_affineGeom`, `jacobiBeta_affineGeom_rpow`,
  `affineGeom_zmod2_fin1_beta_zero_counterexample`

## Source correspondence

- `jacobi-v1.tex`, line 690: `qNumber`, `qNumber_def`, `qNumber_eq_qInt`, `qNumber_eq_qBinom_one`.
- Prop. 5.5 (`jacobi-v1.tex`, lines 680-745): `rk_submodule`, `latticeRank_submodule`,
  `layerCard_submodule`, `isAtom_submodule_iff`, `atomCount_submodule`, `card_covBy_submodule`,
  `jacobiBeta_projGeom`.
- Radial invariance, determinant recurrence, and resolvent (`jacobi-v1.tex`, lines 752-768):
  `radialSubspace_invariant_projGeom`, `vacuum_pow_moment_projGeom`,
  `jacobiDetPoly_projGeom_succ`, `jacobiDetEval_projGeom_succ`, `jacobiResolvent_zero_projGeom`,
  `jacobiResolvent_last_projGeom`, `projGeom_zmod2_fin2_resolvent_counterexample`.
- Rem. 5.7 (`jacobi-v1.tex`, lines 772-788): `instIsAtomisticAffineSubspace`,
  `instIsUpperModularLatticeAffineSubspace`, `rk_affineSubspace`, `latticeRank_affineSubspace`,
  `layerCard_affineSubspace`, `jacobiBeta_affineGeom_zero`, `jacobiBeta_affineGeom`,
  `jacobiBeta_affineGeom_rpow`, `affineGeom_zmod2_fin1_beta_zero_counterexample`.

## Formalization Notes

- **Projective geometry resolvent formula (`jacobi-v1.tex`, `arXiv:2603.24949v2`, line 767)**:
  Specializing Corollary 4.7, the source writes
  $G_{\mathrm{PG}(r-1,q)}(t) = D^{(r,q)}_{r-1}(t) / D^{(r,q)}_r(t)$, where $D^{(r,q)}_k(t)$ is the
  leading $(k+1) \times (k+1)$ principal minor determinant. In general $\beta_k$ is not palindromic,
  so the leading ratio gives the $(r,r)$-resolvent (`jacobiResolvent_last_projGeom`), while the
  $(0,0)$-vacuum resolvent uses the trailing $r \times r$ minor (`jacobiResolvent_zero_projGeom`).
  On $\mathrm{PG}(1, 2) = \mathrm{Submodule}\,(\mathrm{ZMod}\,2)\,(\mathrm{Fin}\,2 \to
  \mathrm{ZMod}\,2)$ at $t = 1/2$, we have $\beta_0 = \sqrt{3}/2$, $\beta_1 = \sqrt{3}$,
  $D_2(1/2) = 1/16 \neq 0$, true $(0,0)$-resolvent $4$, and leading ratio
  $D_1(1/2)/D_2(1/2) = 13 \neq 4$ (`projGeom_zmod2_fin2_resolvent_counterexample`).
- **Affine geometry radial coefficient at $k = 0$ (Remark 5.7, `jacobi-v1.tex`,
  `arXiv:2603.24949v2`, lines 780-786)**: Adjoining a bottom element $\emptyset$ to the affine
  subspaces of $\mathbb{F}_q^r$ gives a lattice of rank $r + 1$ with radial coefficients
  $\beta_0, \dots, \beta_r$. The displayed formula
  $\frac{1}{2}(q-1)q^{k-1/2}\sqrt{[k]_q [r-k+1]_q}$ holds for the nonempty-flat transitions
  $1 \le k \le r$ (`jacobiBeta_affineGeom`, `jacobiBeta_affineGeom_rpow`), whereas at $k = 0$ the
  factor $[0]_q = 0$ makes the displayed expression equal $0$ in $\mathbb{R}$ while
  $\beta_0 = \frac{1}{2}\sqrt{q^r} > 0$ (`jacobiBeta_affineGeom_zero`,
  `affineGeom_zmod2_fin1_beta_zero_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2603_24949

/-! ### 1. $q$-Numbers $[m]_q$ -/

section QNumbers

/-- The $q$-number $[m]_q = (q^m - 1)/(q - 1)$ as a real number. -/
noncomputable def qNumber (q m : ℕ) : ℝ :=
  ((q : ℝ) ^ m - 1) / ((q : ℝ) - 1)

/-- Definitional formula for `qNumber`. -/
lemma qNumber_def (q m : ℕ) : qNumber q m = ((q : ℝ) ^ m - 1) / ((q : ℝ) - 1) := rfl

/-- At $m = 0$, the $q$-number $[0]_q$ vanishes. -/
@[simp, grind =]
theorem qNumber_zero (q : ℕ) : qNumber q 0 = 0 := by
  simp [qNumber_def]

/-- For $q > 1$, $[1]_q = 1$. -/
@[simp, grind =]
theorem qNumber_one {q : ℕ} (hq : 1 < q) : qNumber q 1 = 1 := by
  have hsub : (q : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < q := Nat.one_lt_cast.mpr hq
    linarith
  simp [qNumber_def, div_self hsub]

/-- For $q > 1$, `qNumber q m` agrees with `QAnalogue.qInt (q : ℝ) m`. -/
theorem qNumber_eq_qInt {q : ℕ} (hq : 1 < q) (m : ℕ) :
    qNumber q m = QAnalogue.qInt (q : ℝ) m := by
  have hsub : (q : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < q := Nat.one_lt_cast.mpr hq
    linarith
  rw [qNumber_def, eq_comm, eq_div_iff hsub]
  exact QAnalogue.qInt_mul_sub_one (q : ℝ) m

/-- For $q > 1$, `qNumber q m` equals the Gaussian binomial coefficient `qBinom (q : ℝ) m 1`. -/
theorem qNumber_eq_qBinom_one {q : ℕ} (hq : 1 < q) (m : ℕ) :
    qNumber q m = (qBinom (q : ℝ) m 1) := by
  have hsub : (q : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < q := Nat.one_lt_cast.mpr hq
    linarith
  have hq1 : 1 ≤ q := hq.le
  have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q hq1
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (qBinom_one_right_mul_sub_one q m)
  rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] at hnat
  have hcast : ((qBinom q m 1 : ℕ) : ℝ) = qBinom (q : ℝ) m 1 := by
    simpa using RingHom.map_qBinom (Nat.castRingHom ℝ) q m 1
  rw [qNumber_def, eq_comm, eq_div_iff hsub, ← hcast]
  exact hnat

/-- For $q > 1$, `qNumber q m` equals `((qBinom q m 1 : ℕ) : ℝ)`. -/
lemma qNumber_eq_natCast_qBinom_one {q : ℕ} (hq : 1 < q) (m : ℕ) :
    qNumber q m = ((qBinom q m 1 : ℕ) : ℝ) := by
  rw [qNumber_eq_qBinom_one hq m]
  simpa using (RingHom.map_qBinom (Nat.castRingHom ℝ) q m 1).symm

/-- For $q > 1$, `qNumber q m` is nonnegative. -/
theorem qNumber_nonneg {q : ℕ} (hq : 1 < q) (m : ℕ) : 0 ≤ qNumber q m := by
  rw [qNumber_eq_natCast_qBinom_one hq m]
  exact Nat.cast_nonneg _

/-- For $q > 1$ and $m > 0$, `qNumber q m` is strictly positive. -/
theorem qNumber_pos {q : ℕ} (hq : 1 < q) {m : ℕ} (hm : 0 < m) : 0 < qNumber q m := by
  rw [qNumber_eq_natCast_qBinom_one hq m]
  exact Nat.cast_pos.mpr (Nat.qBinom_pos q hm)

/-- Consecutive difference $[k+1]_q - [k]_q = q^k$ for $q > 1$. -/
theorem qNumber_succ_sub {q : ℕ} (hq : 1 < q) (k : ℕ) :
    qNumber q (k + 1) - qNumber q k = (q : ℝ) ^ k := by
  rw [qNumber_eq_qInt hq, qNumber_eq_qInt hq, QAnalogue.qInt_succ, add_sub_cancel_left]

end QNumbers

/-! ### 2. Projective Geometries $\mathrm{PG}(r-1, q)$ and Jacobi Coefficients -/

section ProjectiveGeometry

/-- Covering characterization in the subspace lattice over a finite division ring:
$W_1 \lessdot W_2$ if and only if $W_1 < W_2$ and $\dim W_2 = \dim W_1 + 1$. -/
theorem covBy_submodule_iff {Fq V : Type*} [DivisionRing Fq] [AddCommGroup V] [Module Fq V]
    [FiniteDimensional Fq V] {W₁ W₂ : Submodule Fq V} :
    W₁ ⋖ W₂ ↔ W₁ < W₂ ∧ Module.finrank Fq W₂ = Module.finrank Fq W₁ + 1 := by
  refine ⟨fun hcov ↦ ⟨hcov.lt, ?_⟩, fun ⟨hlt, hdim⟩ ↦ ⟨hlt, fun Z h1 h2 ↦ ?_⟩⟩
  · have hnotle : ¬ W₂ ≤ W₁ := hcov.lt.not_ge
    obtain ⟨v, hv2, hv1⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    have hlt1 : W₁ < W₁ ⊔ Fq ∙ v := lt_of_le_of_ne le_sup_left fun h ↦
      hv1 (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have hle2 : W₁ ⊔ Fq ∙ v ≤ W₂ :=
      sup_le hcov.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv2))
    have heq : W₁ ⊔ Fq ∙ v = W₂ :=
      le_antisymm hle2 (by_contra fun hnot ↦ hcov.2 hlt1 (lt_of_le_of_ne hle2 fun h ↦ hnot h.ge))
    rw [← heq, Submodule.finrank_sup_span_singleton hv1]
  · have h1' : Module.finrank Fq W₁ < Module.finrank Fq Z := Submodule.finrank_lt_finrank_of_lt h1
    have h2' : Module.finrank Fq Z < Module.finrank Fq W₂ := Submodule.finrank_lt_finrank_of_lt h2
    omega

/-- In `Submodule Fq (Fin r → Fq)` over a finite field, the lattice rank `rk W` equals
`Module.finrank Fq W`. -/
theorem rk_submodule {Fq : Type*} [Field Fq] [Finite Fq] {r : ℕ}
    (W : Submodule Fq (Fin r → Fq)) :
    rk W = Module.finrank Fq W := by
  have hind : ∀ n : ℕ, ∀ U : Submodule Fq (Fin r → Fq), Module.finrank Fq U = n → rk U = n := by
    intro n
    induction n with
    | zero =>
      intro U hU
      have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hU
      rw [hbot, rk_bot]
    | succ n ih =>
      intro U hU
      obtain ⟨U₀, hU₀_le, hU₀_dim⟩ :=
        Submodule.exists_le_and_finrank_eq U (by omega : n ≤ Module.finrank Fq U)
      have hlt : U₀ < U := lt_of_le_of_ne hU₀_le fun h ↦ by subst h; omega
      have hcov : U₀ ⋖ U := covBy_submodule_iff.mpr ⟨hlt, by omega⟩
      rw [rk_covBy hcov, ih U₀ hU₀_dim]
  exact hind (Module.finrank Fq W) W rfl

/-- The lattice rank of `Submodule Fq (Fin r → Fq)` equals `r`. -/
@[simp]
theorem latticeRank_submodule (Fq : Type*) [Field Fq] [Finite Fq] (r : ℕ) :
    latticeRank (Submodule Fq (Fin r → Fq)) = r := by
  rw [latticeRank_def, rk_submodule, finrank_top, Module.finrank_fin_fun]

/-- The $k$-th layer cardinality of `Submodule Fq (Fin r → Fq)` equals
`qBinom (Fintype.card Fq) r k`. -/
theorem layerCard_submodule (Fq : Type*) [Field Fq] [Fintype Fq] (r k : ℕ) :
    layerCard (Submodule Fq (Fin r → Fq)) k = qBinom (Fintype.card Fq) r k := by
  classical
  rw [layerCard_def]
  have hfilt : rankLayer (Submodule Fq (Fin r → Fq)) k =
      Finset.univ.filter (fun W : Submodule Fq (Fin r → Fq) ↦ Module.finrank Fq W = k) := by
    ext W
    simp [mem_rankLayer, rk_submodule]
  rw [hfilt, Submodule.card_finrank_eq, Module.finrank_fin_fun]

/-- Atoms in `Submodule Fq (Fin r → Fq)` are precisely $1$-dimensional subspaces. -/
theorem isAtom_submodule_iff {Fq : Type*} [Field Fq] {r : ℕ}
    {W : Submodule Fq (Fin r → Fq)} :
    IsAtom W ↔ Module.finrank Fq W = 1 := by
  rw [← bot_covBy_iff, covBy_submodule_iff, finrank_bot, zero_add]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨bot_lt_iff_ne_bot.mpr ?_, h⟩⟩
  intro hbot
  rw [hbot, finrank_bot] at h
  exact zero_ne_one h

/-- The number of atoms below `W : Submodule Fq (Fin r → Fq)` equals
`qBinom (Fintype.card Fq) (Module.finrank Fq W) 1`. -/
theorem atomCount_submodule {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    (W : Submodule Fq (Fin r → Fq)) :
    atomCount W = qBinom (Fintype.card Fq) (Module.finrank Fq W) 1 := by
  classical
  rw [atomCount_def]
  have hfilt :
      @Finset.filter (Submodule Fq (Fin r → Fq)) (fun p ↦ IsAtom p ∧ p ≤ W)
        (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun p : Submodule Fq (Fin r → Fq) ↦
        p ≤ W ∧ Module.finrank Fq p = 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isAtom_submodule_iff]
    exact and_comm
  rw [hfilt, Submodule.card_le_and_finrank_eq]

/-- For a subspace `W : Submodule Fq (Fin r → Fq)` of dimension `k`, the number of upward covers
`Y` (`W ⋖ Y`) equals `qBinom (Fintype.card Fq) (r - k) 1`. -/
theorem card_covBy_submodule {Fq : Type*} [Field Fq] [Fintype Fq] {r k : ℕ}
    {W : Submodule Fq (Fin r → Fq)} (hW : Module.finrank Fq W = k) :
    (@Finset.filter (Submodule Fq (Fin r → Fq)) (fun Y ↦ W ⋖ Y)
      (Classical.decPred _) Finset.univ).card =
      qBinom (Fintype.card Fq) (r - k) 1 := by
  classical
  have hfilt :
      @Finset.filter (Submodule Fq (Fin r → Fq)) (fun Y ↦ W ⋖ Y)
        (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun Y : Submodule Fq (Fin r → Fq) ↦
        W ≤ Y ∧ Y ≤ ⊤ ∧ Module.finrank Fq Y = Module.finrank Fq W + 1) := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, covBy_submodule_iff, le_top]
    refine ⟨fun ⟨hlt, hdim⟩ ↦ ⟨hlt.le, hdim⟩, fun ⟨hle, hdim⟩ ↦ ⟨lt_of_le_of_ne hle ?_, hdim⟩⟩
    intro heq
    rw [heq] at hdim
    omega
  rw [hfilt, Submodule.card_le_and_le_and_finrank_eq (u := W) (a := ⊤) le_top 1,
    finrank_top, Module.finrank_fin_fun, hW]

/-- **Projective Geometry Jacobi Coefficients**: for
$\mathrm{PG}(r-1, q) = \mathrm{Submodule}\,F_q\,(\mathrm{Fin}\,r \to F_q)$ and $0 \le k < r$,
the $k$-th radial Jacobi coefficient is $\beta_k = \frac{q^k}{2}\sqrt{[k+1]_q [r-k]_q}$, where
$q = |F_q|$. -/
theorem jacobiBeta_projGeom (Fq : Type*) [Field Fq] [Fintype Fq] {r k : ℕ} (hk : k < r) :
    let q := Fintype.card Fq
    jacobiBeta (Submodule Fq (Fin r → Fq)) k =
      ((q : ℝ) ^ k / 2) * Real.sqrt (qNumber q (k + 1) * qNumber q (r - k)) := by
  classical
  intro q
  have hq : 1 < q := Fintype.one_lt_card
  have hk_lt : k < latticeRank (Submodule Fq (Fin r → Fq)) := by
    rw [latticeRank_submodule]; exact hk
  rw [jacobiBeta_eq_sum_covBy hk_lt]
  let L := Submodule Fq (Fin r → Fq)
  let S := @Finset.filter (L × L) (fun xy ↦ rk xy.1 = k ∧ xy.1 ⋖ xy.2)
    (Classical.decPred _) Finset.univ
  have hterm : ∀ xy ∈ S,
      (atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ) = (q : ℝ) ^ k := by
    intro ⟨X, Y⟩ hxy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have hX : Module.finrank Fq X = k := by rw [← rk_submodule X]; exact hxy.1
    have hY : Module.finrank Fq Y = k + 1 := by
      rw [← rk_submodule Y, rk_covBy hxy.2, hxy.1]
    rw [atomCount_submodule, atomCount_submodule, hX, hY,
      ← qNumber_eq_natCast_qBinom_one hq (k + 1), ← qNumber_eq_natCast_qBinom_one hq k,
      qNumber_succ_sub hq k]
  let T := (rankLayer L k).sigma (fun X ↦
    @Finset.filter L (fun Y ↦ X ⋖ Y) (Classical.decPred _) Finset.univ)
  have hS_card : S.card = qBinom q r k * qBinom q (r - k) 1 := by
    have hbij : S.card = T.card := by
      refine Finset.card_bij (fun xy _ ↦ ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro ⟨X, Y⟩ hxy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        simp only [T, Finset.mem_sigma, mem_rankLayer, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact hxy
      · intro ⟨X₁, Y₁⟩ _ ⟨X₂, Y₂⟩ _ heq
        cases heq
        rfl
      · intro ⟨X, Y⟩ hxy
        simp only [T, Finset.mem_sigma, mem_rankLayer, Finset.mem_filter, Finset.mem_univ,
          true_and] at hxy
        exact ⟨(X, Y), by simpa [S] using hxy, rfl⟩
    rw [hbij, Finset.card_sigma]
    have hconst : ∀ X ∈ rankLayer L k,
        (@Finset.filter L (fun Y ↦ X ⋖ Y) (Classical.decPred _) Finset.univ).card =
          qBinom q (r - k) 1 := fun X hX ↦ by
      have hX' : Module.finrank Fq X = k := by rw [← rk_submodule X]; exact mem_rankLayer.mp hX
      exact card_covBy_submodule hX'
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ← layerCard_def,
      layerCard_submodule]
  have hsum : (∑ xy ∈ S, ((atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ))) =
      ((qBinom q r k : ℕ) : ℝ) * qNumber q (r - k) * (q : ℝ) ^ k := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hS_card, Nat.cast_mul,
      ← qNumber_eq_natCast_qBinom_one hq (r - k), mul_assoc]
  rw [hsum, layerCard_submodule, layerCard_submodule]
  have hA_pos : (0 : ℝ) < ((qBinom q r k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos q hk.le)
  have hB_pos : (0 : ℝ) < ((qBinom q r (k + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos q hk)
  have hC_pos : 0 < qNumber q (k + 1) := qNumber_pos hq (Nat.succ_pos k)
  have hD_pos : 0 < qNumber q (r - k) := qNumber_pos hq (Nat.sub_pos_of_lt hk)
  have hstep_nat := congrArg (Nat.cast : ℕ → ℝ) (qBinom_mul_pow_sub_one q r k)
  have hq1 : 1 ≤ q := hq.le
  have hk1_pow : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ q hq1
  have hrk_pow : 1 ≤ q ^ (r - k) := Nat.one_le_pow _ q hq1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1_pow, Nat.cast_sub hrk_pow,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hstep_nat
  have hstep : ((qBinom q r (k + 1) : ℕ) : ℝ) * qNumber q (k + 1) =
      ((qBinom q r k : ℕ) : ℝ) * qNumber q (r - k) := by
    rw [qNumber_def, qNumber_def, mul_div_assoc', mul_div_assoc', hstep_nat]
  have hsqrt_eq : (((qBinom q r k : ℕ) : ℝ) * qNumber q (r - k)) /
      Real.sqrt (((qBinom q r k : ℕ) : ℝ) * ((qBinom q r (k + 1) : ℕ) : ℝ)) =
      Real.sqrt (qNumber q (k + 1) * qNumber q (r - k)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hB_ne : ((qBinom q r (k + 1) : ℕ) : ℝ) ≠ 0 := hB_pos.ne'
    have hA_ne : ((qBinom q r k : ℕ) : ℝ) ≠ 0 := hA_pos.ne'
    field_simp [hA_ne, hB_ne]
    nlinarith [hstep]
  calc
    1 / (2 * Real.sqrt (((qBinom q r k : ℕ) : ℝ) * ((qBinom q r (k + 1) : ℕ) : ℝ))) *
        (((qBinom q r k : ℕ) : ℝ) * qNumber q (r - k) * (q : ℝ) ^ k)
      = ((q : ℝ) ^ k / 2) * ((((qBinom q r k : ℕ) : ℝ) * qNumber q (r - k)) /
          Real.sqrt (((qBinom q r k : ℕ) : ℝ) * ((qBinom q r (k + 1) : ℕ) : ℝ))) := by ring
    _ = ((q : ℝ) ^ k / 2) * Real.sqrt (qNumber q (k + 1) * qNumber q (r - k)) := by
      rw [hsqrt_eq]

end ProjectiveGeometry

/-! ### 3. Radial Invariance, Determinant Recurrence, and Resolvent -/

section ProjectiveInvarianceAndResolvent

/-- $\mathrm{GL}_r(F_q)$ acts transitively on subspaces of `Fin r → Fq` of equal dimension. -/
theorem exists_linearEquiv_map_submodule_eq {Fq : Type*} [Field Fq] {r : ℕ}
    {W₁ W₂ : Submodule Fq (Fin r → Fq)} (hdim : Module.finrank Fq W₁ = Module.finrank Fq W₂) :
    ∃ e : (Fin r → Fq) ≃ₗ[Fq] (Fin r → Fq), Submodule.map (e : _ →ₗ[Fq] _) W₁ = W₂ := by
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl W₁
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl W₂
  have hC₁_dim : Module.finrank Fq W₁ + Module.finrank Fq C₁ = r := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₁ C₁
    rw [hC₁.sup_eq_top, hC₁.inf_eq_bot, finrank_bot, add_zero, finrank_top,
      Module.finrank_fin_fun] at hsup
    exact hsup.symm
  have hC₂_dim : Module.finrank Fq W₂ + Module.finrank Fq C₂ = r := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₂ C₂
    rw [hC₂.sup_eq_top, hC₂.inf_eq_bot, finrank_bot, add_zero, finrank_top,
      Module.finrank_fin_fun] at hsup
    exact hsup.symm
  have hC_dim : Module.finrank Fq C₁ = Module.finrank Fq C₂ := by omega
  let eW : W₁ ≃ₗ[Fq] W₂ := LinearEquiv.ofFinrankEq W₁ W₂ hdim
  let eC : C₁ ≃ₗ[Fq] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ hC_dim
  let e₁ : (Fin r → Fq) ≃ₗ[Fq] (W₁ × C₁) := (W₁.prodEquivOfIsCompl C₁ hC₁).symm
  let e₂ : (W₁ × C₁) ≃ₗ[Fq] (W₂ × C₂) := LinearEquiv.prodCongr eW eC
  let e₃ : (W₂ × C₂) ≃ₗ[Fq] (Fin r → Fq) := W₂.prodEquivOfIsCompl C₂ hC₂
  let e : (Fin r → Fq) ≃ₗ[Fq] (Fin r → Fq) := e₁.trans (e₂.trans e₃)
  refine ⟨e, le_antisymm ?_ ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    let x₁ : W₁ := ⟨x, hx⟩
    have he₁ : e₁ (x₁ : Fin r → Fq) = (x₁, 0) :=
      W₁.prodEquivOfIsCompl_symm_apply_left C₁ hC₁ x₁
    have he₂ : e₂ (e₁ (x₁ : Fin r → Fq)) = (eW x₁, 0) := by
      simp [e₂, he₁]
    have he₃ : e x = (eW x₁ : Fin r → Fq) := by
      change e₃ (e₂ (e₁ (x₁ : Fin r → Fq))) = _
      rw [he₂, Submodule.coe_prodEquivOfIsCompl']
      simp
    change e x ∈ W₂
    rw [he₃]
    exact (eW x₁).2
  · intro y hy
    let x₀ : W₁ := eW.symm ⟨y, hy⟩
    refine ⟨x₀, x₀.2, ?_⟩
    have he₁ : e₁ (x₀ : Fin r → Fq) = (x₀, 0) :=
      W₁.prodEquivOfIsCompl_symm_apply_left C₁ hC₁ x₀
    have he₂ : e₂ (e₁ (x₀ : Fin r → Fq)) = (⟨y, hy⟩, 0) := by
      simp [e₂, he₁, x₀]
    change e₃ (e₂ (e₁ (x₀ : Fin r → Fq))) = y
    rw [he₂, Submodule.coe_prodEquivOfIsCompl']
    simp

/-- The order-automorphism group of `Submodule Fq (Fin r → Fq)` acts transitively on each rank
layer. -/
theorem exists_orderIso_submodule_eq {Fq : Type*} [Field Fq] [Finite Fq] {r : ℕ}
    {W₁ W₂ : Submodule Fq (Fin r → Fq)} (hrk : rk W₁ = rk W₂) :
    ∃ σ : Submodule Fq (Fin r → Fq) ≃o Submodule Fq (Fin r → Fq), σ W₁ = W₂ := by
  have hdim : Module.finrank Fq W₁ = Module.finrank Fq W₂ := by
    rw [← rk_submodule W₁, ← rk_submodule W₂, hrk]
  obtain ⟨e, he⟩ := exists_linearEquiv_map_submodule_eq hdim
  exact ⟨Submodule.orderIsoMapComap e, he⟩

/-- The radial subspace of $\mathrm{PG}(r-1, q)$ is invariant under the lattice Hamiltonian. -/
theorem radialSubspace_invariant_projGeom (Fq : Type*) [Field Fq] [Fintype Fq] (r : ℕ) :
    ∀ v ∈ radialSubspace (Submodule Fq (Fin r → Fq)),
      hamiltonian (Submodule Fq (Fin r → Fq)) v ∈ radialSubspace (Submodule Fq (Fin r → Fq)) :=
  radialSubspace_invariant_of_rank_transitive fun _ _ hrk ↦ exists_orderIso_submodule_eq hrk

/-- Vacuum power moments on $\mathrm{PG}(r-1, q)$ reduce to $(0,0)$-power moments of
`latticeJacobiMatrix`. -/
theorem vacuum_pow_moment_projGeom (Fq : Type*) [Field Fq] [Fintype Fq] (r k : ℕ) :
    inner ℝ (basisVec (⊥ : Submodule Fq (Fin r → Fq)))
      ((hamiltonian (Submodule Fq (Fin r → Fq)) ^ k)
        (basisVec (⊥ : Submodule Fq (Fin r → Fq)))) =
      inner ℝ
        (EuclideanSpace.single
          (0 : Fin (latticeRank (Submodule Fq (Fin r → Fq)) + 1)) (1 : ℝ))
        (((Matrix.toEuclideanLin (latticeJacobiMatrix (Submodule Fq (Fin r → Fq)))) ^ k)
          (EuclideanSpace.single
            (0 : Fin (latticeRank (Submodule Fq (Fin r → Fq)) + 1)) (1 : ℝ))) :=
  vacuum_pow_moment_eq_jacobi_of_invariant (radialSubspace_invariant_projGeom Fq r) k

/-- Vacuum polynomial expectations on $\mathrm{PG}(r-1, q)$ reduce to $(0,0)$-expectations of
`latticeJacobiMatrix`. -/
theorem vacuum_aeval_moment_projGeom (Fq : Type*) [Field Fq] [Fintype Fq] (r : ℕ)
    (p : Polynomial ℝ) :
    inner ℝ (basisVec (⊥ : Submodule Fq (Fin r → Fq)))
      ((Polynomial.aeval (hamiltonian (Submodule Fq (Fin r → Fq))) p)
        (basisVec (⊥ : Submodule Fq (Fin r → Fq)))) =
      inner ℝ
        (EuclideanSpace.single
          (0 : Fin (latticeRank (Submodule Fq (Fin r → Fq)) + 1)) (1 : ℝ))
        ((Polynomial.aeval
          (Matrix.toEuclideanLin (latticeJacobiMatrix (Submodule Fq (Fin r → Fq)))) p)
          (EuclideanSpace.single
            (0 : Fin (latticeRank (Submodule Fq (Fin r → Fq)) + 1)) (1 : ℝ))) :=
  vacuum_aeval_moment_eq_jacobi_of_invariant (radialSubspace_invariant_projGeom Fq r) p

private lemma jacobiBeta_projGeom_sq (Fq : Type*) [Field Fq] [Fintype Fq] {r k : ℕ}
    (hk : k < r) :
    let q := Fintype.card Fq
    jacobiBeta (Submodule Fq (Fin r → Fq)) k ^ 2 =
      ((q : ℝ) ^ (2 * k) / 4) * qNumber q (k + 1) * qNumber q (r - k) := by
  intro q
  have hq : 1 < q := Fintype.one_lt_card
  have hnonneg : 0 ≤ qNumber q (k + 1) * qNumber q (r - k) :=
    mul_nonneg (qNumber_nonneg hq _) (qNumber_nonneg hq _)
  rw [jacobiBeta_projGeom Fq hk, mul_pow, Real.sq_sqrt hnonneg, div_pow, ← pow_mul, mul_comm k 2]
  norm_num
  ring

/-- Polynomial continuant determinant recurrence for $\mathrm{PG}(r-1, q)$:
$D^{(r,q)}_{k+1}(X) = D^{(r,q)}_k(X) - \frac{q^{2k}}{4}[k+1]_q [r-k]_q X^2 D^{(r,q)}_{k-1}(X)$. -/
theorem jacobiDetPoly_projGeom_succ (Fq : Type*) [Field Fq] [Fintype Fq] {r k : ℕ}
    (hk : k < r) :
    let q := Fintype.card Fq
    jacobiDetPoly (jacobiBeta (Submodule Fq (Fin r → Fq))) (k + 1) =
      jacobiDetPoly (jacobiBeta (Submodule Fq (Fin r → Fq))) k -
        Polynomial.C (((q : ℝ) ^ (2 * k) / 4) * qNumber q (k + 1) * qNumber q (r - k)) *
          Polynomial.X ^ 2 *
          jacobiDetPoly (jacobiBeta (Submodule Fq (Fin r → Fq))) ((k : ℤ) - 1) := by
  rw [jacobiDetPoly_succ, jacobiBeta_projGeom_sq Fq hk]

/-- Real continuant determinant recurrence for $\mathrm{PG}(r-1, q)$:
$D^{(r,q)}_{k+1}(t) = D^{(r,q)}_k(t) - \frac{q^{2k}}{4}[k+1]_q [r-k]_q t^2 D^{(r,q)}_{k-1}(t)$. -/
theorem jacobiDetEval_projGeom_succ (Fq : Type*) [Field Fq] [Fintype Fq] {r k : ℕ}
    (hk : k < r) (t : ℝ) :
    let q := Fintype.card Fq
    jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq))) (k + 1) t =
      jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq))) k t -
        ((q : ℝ) ^ (2 * k) / 4) * qNumber q (k + 1) * qNumber q (r - k) * t ^ 2 *
          jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq))) ((k : ℤ) - 1) t := by
  rw [jacobiDetEval_succ, jacobiBeta_projGeom_sq Fq hk]

private lemma det_trailingJacobiMinor_congr {n r : ℕ} (h : n = r) (β : ℕ → ℝ) (t : ℝ) :
    (1 - t • trailingJacobiMinor n β).det = (1 - t • trailingJacobiMinor r β).det := by
  subst h; rfl

/-- Repaired $(0,0)$-resolvent of the Jacobi matrix of $\mathrm{PG}(r-1, q)$ via the trailing
$r \times r$ principal minor. -/
theorem jacobiResolvent_zero_projGeom (Fq : Type*) [Field Fq] [Fintype Fq] (r : ℕ) (t : ℝ)
    (hdet : jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq))) r t ≠ 0) :
    (1 - t • latticeJacobiMatrix (Submodule Fq (Fin r → Fq)))⁻¹ 0 0 =
      (1 - t • trailingJacobiMinor r (jacobiBeta (Submodule Fq (Fin r → Fq)))).det /
        jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq))) r t := by
  have hrank : latticeRank (Submodule Fq (Fin r → Fq)) = r := latticeRank_submodule Fq r
  have hdet' : jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq)))
      (latticeRank (Submodule Fq (Fin r → Fq))) t ≠ 0 := by rwa [hrank]
  have h := jacobiResolvent_zero_eq_trailing_div_det (latticeRank (Submodule Fq (Fin r → Fq)))
    (jacobiBeta (Submodule Fq (Fin r → Fq))) t hdet'
  change (1 - t • jacobiMatrixOf (latticeRank (Submodule Fq (Fin r → Fq)))
      (jacobiBeta (Submodule Fq (Fin r → Fq))))⁻¹ 0 0 = _
  rw [h, det_trailingJacobiMinor_congr hrank, hrank]

/-- Repaired vacuum resolvent of the radial compression of $\mathrm{PG}(r-1, q)$ in terms of the
trailing $r \times r$ principal minor. -/
theorem inner_radialVec_zero_inverse_radialCompression_projGeom (Fq : Type*) [Field Fq] [Fintype Fq]
    (r : ℕ) (t : ℝ) (hdet : jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq))) r t ≠ 0) :
    inner ℝ (radialVec (Submodule Fq (Fin r → Fq)) 0)
      (Ring.inverse
        ((1 : EuclideanSpace ℝ (Submodule Fq (Fin r → Fq)) →ₗ[ℝ]
            EuclideanSpace ℝ (Submodule Fq (Fin r → Fq))) -
          t • radialCompression (Submodule Fq (Fin r → Fq)))
        (radialVec (Submodule Fq (Fin r → Fq)) 0)) =
      (1 - t • trailingJacobiMinor r (jacobiBeta (Submodule Fq (Fin r → Fq)))).det /
        jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq))) r t := by
  have h1 := inner_radialVec_zero_inverse_radialCompression (Submodule Fq (Fin r → Fq)) t
    (by simpa [latticeRank_submodule] using hdet)
  rw [h1]
  exact jacobiResolvent_zero_projGeom Fq r t hdet

/-- Top-rank $(r, r)$-resolvent of the Jacobi matrix of $\mathrm{PG}(r-1, q)$ given by the leading
minor ratio $D^{(r,q)}_{r-1}(t) / D^{(r,q)}_r(t)$. -/
theorem jacobiResolvent_last_projGeom (Fq : Type*) [Field Fq] [Fintype Fq] (r : ℕ) (t : ℝ)
    (hdet : jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq))) r t ≠ 0) :
    (1 - t • latticeJacobiMatrix (Submodule Fq (Fin r → Fq)))⁻¹
        (Fin.last (latticeRank (Submodule Fq (Fin r → Fq))))
        (Fin.last (latticeRank (Submodule Fq (Fin r → Fq)))) =
      jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq))) ((r : ℤ) - 1) t /
        jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq))) r t := by
  have hrank : latticeRank (Submodule Fq (Fin r → Fq)) = r := latticeRank_submodule Fq r
  have hdet' : jacobiDetEval (jacobiBeta (Submodule Fq (Fin r → Fq)))
      (latticeRank (Submodule Fq (Fin r → Fq))) t ≠ 0 := by rwa [hrank]
  have h := jacobiResolvent_last_eq_leading_div_det (latticeRank (Submodule Fq (Fin r → Fq)))
    (jacobiBeta (Submodule Fq (Fin r → Fq))) t hdet'
  change (1 - t • jacobiMatrixOf (latticeRank (Submodule Fq (Fin r → Fq)))
      (jacobiBeta (Submodule Fq (Fin r → Fq))))⁻¹ _ _ = _
  rw [h, hrank]

/-- Concrete counterexample on $\mathrm{PG}(1, 2) = \mathrm{Submodule}\,(\mathrm{ZMod}\,2)\,
(\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2)$ at $t = 1/2$: the true $(0,0)$-resolvent equals $4$,
whereas the leading-minor ratio $D_1(1/2)/D_2(1/2)$ equals $13$. -/
theorem projGeom_zmod2_fin2_resolvent_counterexample :
    let L := Submodule (ZMod 2) (Fin 2 → ZMod 2)
    ((1 - (1 / 2 : ℝ) • latticeJacobiMatrix L)⁻¹ 0 0) = 4 ∧
      jacobiDetEval (jacobiBeta L) 1 (1 / 2) / jacobiDetEval (jacobiBeta L) 2 (1 / 2) = 13 ∧
      ((1 - (1 / 2 : ℝ) • latticeJacobiMatrix L)⁻¹ 0 0) ≠
        jacobiDetEval (jacobiBeta L) 1 (1 / 2) / jacobiDetEval (jacobiBeta L) 2 (1 / 2) := by
  intro L
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hq1 : qNumber 2 1 = 1 := by norm_num [qNumber_def]
  have hq2 : qNumber 2 2 = 3 := by norm_num [qNumber_def]
  have hb0_sq : jacobiBeta L 0 ^ 2 = 3 / 4 := by
    have h := jacobiBeta_projGeom_sq (ZMod 2) (r := 2) (k := 0) (by decide)
    dsimp only at h
    rw [hq, hq1, hq2] at h
    norm_num at h
    exact h
  have hb1_sq : jacobiBeta L 1 ^ 2 = 3 := by
    have h := jacobiBeta_projGeom_sq (ZMod 2) (r := 2) (k := 1) (by decide)
    dsimp only at h
    rw [hq, hq1, hq2] at h
    norm_num at h
    exact h
  have hD1 : jacobiDetEval (jacobiBeta L) 1 (1 / 2) = 13 / 16 := by
    have h := jacobiDetEval_succ (jacobiBeta L) 0 (1 / 2)
    simp only [Nat.cast_zero, zero_add, zero_sub, jacobiDetEval_zero, jacobiDetEval_neg_one] at h
    rw [h, hb0_sq]; norm_num
  have hD2 : jacobiDetEval (jacobiBeta L) 2 (1 / 2) = 1 / 16 := by
    have h := jacobiDetEval_succ (jacobiBeta L) 1 (1 / 2)
    simp only [Nat.cast_one] at h
    rw [show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) - 1 = 0 by rfl, jacobiDetEval_zero,
      hD1, hb1_sq] at h
    linarith
  have hdet2 : jacobiDetEval (jacobiBeta L) 2 (1 / 2) ≠ 0 := by rw [hD2]; norm_num
  have htrail : (1 - (1 / 2 : ℝ) • trailingJacobiMinor 2 (jacobiBeta L)).det = 1 / 4 := by
    rw [det_one_sub_smul_trailingJacobiMinor_succ 1 (jacobiBeta L) (1 / 2)]
    have h := jacobiDetEval_succ (fun k ↦ jacobiBeta L (k + 1)) 0 (1 / 2)
    simp only [Nat.cast_zero, zero_add, zero_sub, jacobiDetEval_zero, jacobiDetEval_neg_one] at h
    simp only [Nat.cast_one, h, hb1_sq]; norm_num
  have hres0 : ((1 - (1 / 2 : ℝ) • latticeJacobiMatrix L)⁻¹ 0 0) = 4 := by
    change ((1 - (1 / 2 : ℝ) • latticeJacobiMatrix (Submodule (ZMod 2) (Fin 2 → ZMod 2)))⁻¹ 0 0)
      = 4
    rw [jacobiResolvent_zero_projGeom (ZMod 2) 2 (1 / 2) hdet2, htrail]
    change (1 / 4 : ℝ) / jacobiDetEval (jacobiBeta L) 2 (1 / 2) = 4
    rw [hD2]; norm_num
  have hlead : jacobiDetEval (jacobiBeta L) 1 (1 / 2) /
      jacobiDetEval (jacobiBeta L) 2 (1 / 2) = 13 := by
    rw [hD1, hD2]; norm_num
  exact ⟨hres0, hlead, by rw [hres0, hlead]; norm_num⟩

end ProjectiveInvarianceAndResolvent

/-! ### 4. Affine Geometries $\mathrm{AG}(r, q)$ -/

section AffineGeometry

/-- Atoms in `AffineSubspace Fq (Fin r → Fq)` are precisely singleton points `{p}`. -/
theorem isAtom_affineSubspace_iff {Fq : Type*} [DivisionRing Fq] {r : ℕ}
    {s : AffineSubspace Fq (Fin r → Fq)} :
    IsAtom s ↔ ∃ p : Fin r → Fq, s = ({p} : AffineSubspace Fq (Fin r → Fq)) := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := (AffineSubspace.nonempty_iff_ne_bot s).mpr hs.1
    refine ⟨p, le_antisymm (by_contra fun hnot ↦ ?_) ?_⟩
    · have hlt : ({p} : AffineSubspace Fq (Fin r → Fq)) < s :=
        lt_of_le_of_ne (by simpa [AffineSubspace.le_def] using hp) fun h ↦ hnot h.ge
      have hbot : ({p} : AffineSubspace Fq (Fin r → Fq)) = ⊥ := hs.2 _ hlt
      have hp_mem : p ∈ ((⊥ : AffineSubspace Fq (Fin r → Fq)) : Set (Fin r → Fq)) :=
        hbot ▸ AffineSubspace.mem_singleton p
      rw [AffineSubspace.bot_coe] at hp_mem
      exact hp_mem
    · simpa [AffineSubspace.le_def] using hp
  · rintro ⟨p, rfl⟩
    refine ⟨(AffineSubspace.nonempty_iff_ne_bot _).mp ⟨p, AffineSubspace.mem_singleton p⟩,
      fun t ht ↦ ?_⟩
    rw [← AffineSubspace.coe_eq_bot_iff, Set.eq_empty_iff_forall_notMem]
    intro q hqt
    have hq : q ∈ ({p} : AffineSubspace Fq (Fin r → Fq)) := ht.le hqt
    rw [AffineSubspace.mem_singleton_iff] at hq
    subst hq
    exact ht.ne (le_antisymm ht.le (by simpa [AffineSubspace.le_def] using hqt))

/-- `AffineSubspace Fq (Fin r → Fq)` is atomistic: every affine subspace is the join of its
points. -/
scoped instance instIsAtomisticAffineSubspace (Fq : Type*) [DivisionRing Fq] (r : ℕ) :
    IsAtomistic (AffineSubspace Fq (Fin r → Fq)) := by
  refine ⟨fun s ↦ ⟨{a : AffineSubspace Fq (Fin r → Fq) |
      ∃ p ∈ s, a = ({p} : AffineSubspace Fq (Fin r → Fq))}, ?_, ?_⟩⟩
  · refine ⟨fun a ha ↦ ?_, fun t ht p hp ↦ ?_⟩
    · rcases ha with ⟨p, hp, rfl⟩
      simpa [AffineSubspace.le_def] using hp
    · have hp_le : ({p} : AffineSubspace Fq (Fin r → Fq)) ≤ t := ht ⟨p, hp, rfl⟩
      exact hp_le (AffineSubspace.mem_singleton p)
  · rintro a ⟨p, _, rfl⟩
    exact isAtom_affineSubspace_iff.mpr ⟨p, rfl⟩

/-- Covering characterization in `AffineSubspace Fq (Fin r → Fq)`:
either `s₁ = ⊥` and `s₂ = {p}`, or both are nonempty with `s₁ < s₂` and
$\dim s_2.\mathrm{direction} = \dim s_1.\mathrm{direction} + 1$. -/
theorem covBy_affineSubspace_iff {Fq : Type*} [DivisionRing Fq] {r : ℕ}
    {s₁ s₂ : AffineSubspace Fq (Fin r → Fq)} :
    s₁ ⋖ s₂ ↔
      (s₁ = ⊥ ∧ ∃ p : Fin r → Fq, s₂ = ({p} : AffineSubspace Fq (Fin r → Fq))) ∨
      (s₁ < s₂ ∧ s₁ ≠ ⊥ ∧
        Module.finrank Fq s₂.direction = Module.finrank Fq s₁.direction + 1) := by
  constructor
  · intro hcov
    by_cases hbot : s₁ = ⊥
    · left
      refine ⟨hbot, isAtom_affineSubspace_iff.mp ?_⟩
      rwa [← bot_covBy_iff, ← hbot]
    · right
      refine ⟨hcov.lt, hbot, ?_⟩
      obtain ⟨p₁, hp₁⟩ := (AffineSubspace.nonempty_iff_ne_bot s₁).mpr hbot
      obtain ⟨p₂, hp₂, hp₂_not⟩ := AffineSubspace.exists_of_lt hcov.lt
      have hlt : s₁ < s₁ ⊔ ({p₂} : AffineSubspace Fq (Fin r → Fq)) :=
        lt_of_le_of_ne le_sup_left fun h ↦
          hp₂_not (h ▸ (le_sup_right : ({p₂} : AffineSubspace Fq (Fin r → Fq)) ≤ _)
            (AffineSubspace.mem_singleton p₂))
      have hle : s₁ ⊔ ({p₂} : AffineSubspace Fq (Fin r → Fq)) ≤ s₂ :=
        sup_le hcov.le (by simpa [AffineSubspace.le_def] using hp₂)
      have heq : s₁ ⊔ ({p₂} : AffineSubspace Fq (Fin r → Fq)) = s₂ :=
        le_antisymm hle (by_contra fun hnot ↦
          hcov.2 hlt (lt_of_le_of_ne hle fun h ↦ hnot h.ge))
      have hdir : s₂.direction = s₁.direction ⊔ Fq ∙ (p₂ -ᵥ p₁) := by
        rw [← heq, AffineSubspace.direction_sup hp₁ (AffineSubspace.mem_singleton p₂),
          AffineSubspace.direction_singleton, sup_bot_eq]
      have hv : p₂ -ᵥ p₁ ∉ s₁.direction := by
        intro hv
        exact hp₂_not (by simpa using AffineSubspace.vadd_mem_of_mem_direction hv hp₁)
      rw [hdir, Submodule.finrank_sup_span_singleton hv]
  · rintro (⟨rfl, p, rfl⟩ | ⟨hlt, hbot, hdim⟩)
    · exact (isAtom_affineSubspace_iff.mpr ⟨p, rfl⟩).bot_covBy
    · refine ⟨hlt, fun t ht1 ht2 ↦ ?_⟩
      have ht_ne : (t : Set (Fin r → Fq)).Nonempty :=
        ((AffineSubspace.nonempty_iff_ne_bot s₁).mpr hbot).mono ht1.le
      have hs₁_ne : (s₁ : Set (Fin r → Fq)).Nonempty :=
        (AffineSubspace.nonempty_iff_ne_bot s₁).mpr hbot
      have hd1 : s₁.direction < t.direction := by
        refine lt_of_le_of_ne (AffineSubspace.direction_le ht1.le) fun h ↦ ?_
        exact ht1.ne (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le h hs₁_ne ht1.le)
      have hd2 : t.direction < s₂.direction := by
        refine lt_of_le_of_ne (AffineSubspace.direction_le ht2.le) fun h ↦ ?_
        exact ht2.ne (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le h ht_ne ht2.le)
      have h1 : Module.finrank Fq s₁.direction < Module.finrank Fq t.direction :=
        Submodule.finrank_lt_finrank_of_lt hd1
      have h2 : Module.finrank Fq t.direction < Module.finrank Fq s₂.direction :=
        Submodule.finrank_lt_finrank_of_lt hd2
      omega

/-- `AffineSubspace Fq (Fin r → Fq)` is an upper-modular (semimodular) lattice. -/
scoped instance instIsUpperModularLatticeAffineSubspace (Fq : Type*) [DivisionRing Fq] (r : ℕ) :
    IsUpperModularLattice (AffineSubspace Fq (Fin r → Fq)) := by
  refine ⟨fun {a b} hcov ↦ ?_⟩
  rcases covBy_affineSubspace_iff.mp hcov with ⟨hinf, p, rfl⟩ | ⟨hlt, hinf, hdim⟩
  · have hp_not : p ∉ b := fun hpb ↦ by
      have hle :
          ({p} : AffineSubspace Fq (Fin r → Fq)) ≤
            ({p} : AffineSubspace Fq (Fin r → Fq)) ⊓ b :=
        le_inf le_rfl (by simpa [AffineSubspace.le_def] using hpb)
      rw [hinf] at hle
      have hp_mem : p ∈ ((⊥ : AffineSubspace Fq (Fin r → Fq)) : Set (Fin r → Fq)) :=
        hle (AffineSubspace.mem_singleton p)
      rw [AffineSubspace.bot_coe] at hp_mem
      exact hp_mem
    by_cases hbot : b = ⊥
    · subst hbot
      rw [sup_bot_eq]
      exact covBy_affineSubspace_iff.mpr (Or.inl ⟨rfl, p, rfl⟩)
    · obtain ⟨q, hqb⟩ := (AffineSubspace.nonempty_iff_ne_bot b).mpr hbot
      have hlt_sup : b < ({p} : AffineSubspace Fq (Fin r → Fq)) ⊔ b :=
        lt_of_le_of_ne le_sup_right fun h ↦
          hp_not (h ▸ (le_sup_left : ({p} : AffineSubspace Fq (Fin r → Fq)) ≤ _)
            (AffineSubspace.mem_singleton p))
      have hdir : (({p} : AffineSubspace Fq (Fin r → Fq)) ⊔ b).direction =
          b.direction ⊔ Fq ∙ (p -ᵥ q) := by
        rw [sup_comm, AffineSubspace.direction_sup hqb (AffineSubspace.mem_singleton p),
          AffineSubspace.direction_singleton, sup_bot_eq]
      have hv : p -ᵥ q ∉ b.direction := by
        intro hv
        exact hp_not (by simpa using AffineSubspace.vadd_mem_of_mem_direction hv hqb)
      refine covBy_affineSubspace_iff.mpr (Or.inr ⟨hlt_sup, hbot, ?_⟩)
      rw [hdir, Submodule.finrank_sup_span_singleton hv]
  · obtain ⟨p, hp⟩ := (AffineSubspace.nonempty_iff_ne_bot (a ⊓ b)).mpr hinf
    have hpa : p ∈ a := (AffineSubspace.mem_inf_iff p a b).mp hp |>.1
    have hpb : p ∈ b := (AffineSubspace.mem_inf_iff p a b).mp hp |>.2
    have hb_ne : b ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot b).mp ⟨p, hpb⟩
    have hna : ¬ a ≤ b := fun hab ↦ hlt.ne (le_antisymm inf_le_left (le_inf le_rfl hab))
    have hlt_sup : b < a ⊔ b := lt_of_le_of_ne le_sup_right fun h ↦ hna (h ▸ le_sup_left)
    have hinf_dir : (a ⊓ b).direction = a.direction ⊓ b.direction :=
      AffineSubspace.direction_inf_of_mem_inf hp
    have hsup_dir : (a ⊔ b).direction = a.direction ⊔ b.direction :=
      AffineSubspace.direction_sup_eq_sup_direction hpa hpb
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq a.direction b.direction
    rw [← hinf_dir, ← hsup_dir] at hmod
    refine covBy_affineSubspace_iff.mpr (Or.inr ⟨hlt_sup, hb_ne, by omega⟩)

/-- Rank in `AffineSubspace Fq (Fin r → Fq)` equals `0` for `⊥` and `dim(s.direction) + 1` for
nonempty affine subspaces. -/
theorem rk_affineSubspace {Fq : Type*} [DivisionRing Fq] [Finite Fq] {r : ℕ}
    (s : AffineSubspace Fq (Fin r → Fq)) :
    rk s =
      let _ := Classical.propDecidable ((s : Set (Fin r → Fq)).Nonempty)
      if (s : Set (Fin r → Fq)).Nonempty then Module.finrank Fq s.direction + 1 else 0 := by
  classical
  by_cases hne : (s : Set (Fin r → Fq)).Nonempty
  · simp only [hne, ↓reduceIte]
    have hind : ∀ n : ℕ, ∀ t : AffineSubspace Fq (Fin r → Fq),
        (t : Set (Fin r → Fq)).Nonempty → Module.finrank Fq t.direction = n → rk t = n + 1 := by
      intro n
      induction n with
      | zero =>
        intro t ht hdim
        obtain ⟨p, hp⟩ := ht
        have hdir : t.direction = ⊥ := Submodule.finrank_eq_zero.mp hdim
        have htp : t = ({p} : AffineSubspace Fq (Fin r → Fq)) := by
          rw [← AffineSubspace.mk'_eq hp, hdir]
          exact AffineSubspace.ext fun q ↦ by
            simp [AffineSubspace.mem_mk', AffineSubspace.mem_singleton_iff, sub_eq_zero]
        have hcov : (⊥ : AffineSubspace Fq (Fin r → Fq)) ⋖ t :=
          covBy_affineSubspace_iff.mpr (Or.inl ⟨rfl, p, htp⟩)
        rw [rk_covBy hcov, rk_bot]
      | succ n ih =>
        intro t ht hdim
        obtain ⟨p, hp⟩ := ht
        obtain ⟨W₀, hW₀_le, hW₀_dim⟩ := Submodule.exists_le_and_finrank_eq t.direction
          (by omega : n ≤ Module.finrank Fq t.direction)
        let t₀ := AffineSubspace.mk' p W₀
        have ht₀_ne : (t₀ : Set (Fin r → Fq)).Nonempty := AffineSubspace.mk'_nonempty p W₀
        have ht₀_bot : t₀ ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot t₀).mp ht₀_ne
        have ht₀_dir : t₀.direction = W₀ := AffineSubspace.direction_mk' p W₀
        have ht₀_le : t₀ ≤ t := by
          rw [← AffineSubspace.mk'_eq hp]
          exact (AffineSubspace.mk'_le_mk'_iff p).mpr hW₀_le
        have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_le fun h ↦ by
          have hdir := congrArg (fun u ↦ Module.finrank Fq u.direction) h
          rw [ht₀_dir, hW₀_dim, hdim] at hdir
          omega
        have hcov : t₀ ⋖ t :=
          covBy_affineSubspace_iff.mpr (Or.inr ⟨ht₀_lt, ht₀_bot, by rw [ht₀_dir]; omega⟩)
        rw [rk_covBy hcov, ih t₀ ht₀_ne (by rw [ht₀_dir, hW₀_dim])]
    exact hind (Module.finrank Fq s.direction) s hne rfl
  · simp only [hne, ↓reduceIte]
    have hbot : s = ⊥ :=
      (AffineSubspace.coe_eq_bot_iff s).mp (Set.not_nonempty_iff_eq_empty.mp hne)
    rw [hbot, rk_bot]

/-- The lattice rank of `AffineSubspace Fq (Fin r → Fq)` equals `r + 1`. -/
@[simp]
theorem latticeRank_affineSubspace (Fq : Type*) [DivisionRing Fq] [Finite Fq] (r : ℕ) :
    latticeRank (AffineSubspace Fq (Fin r → Fq)) = r + 1 := by
  have hne : ((⊤ : AffineSubspace Fq (Fin r → Fq)) : Set (Fin r → Fq)).Nonempty :=
    ⟨0, AffineSubspace.mem_top Fq (Fin r → Fq) 0⟩
  rw [latticeRank_def, rk_affineSubspace]
  simp only [hne, ↓reduceIte]
  rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

private lemma card_affineSubspace_direction_eq (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ}
    (W : Submodule Fq (Fin r → Fq)) :
    (@Finset.filter (AffineSubspace Fq (Fin r → Fq))
      (fun s ↦ (s : Set (Fin r → Fq)).Nonempty ∧ s.direction = W)
      (Classical.decPred _) Finset.univ).card =
      Fintype.card Fq ^ (r - Module.finrank Fq W) := by
  classical
  let Q := (Fin r → Fq) ⧸ W
  let φ : Q → AffineSubspace Fq (Fin r → Fq) :=
    Quotient.lift (fun v ↦ AffineSubspace.mk' v W) fun v₁ v₂ hrel ↦ by
      have hv : v₁ - v₂ ∈ W := (Submodule.quotientRel_def W).mp hrel
      exact AffineSubspace.mk'_eq_mk'_iff.mpr (by simpa [vsub_eq_sub] using hv)
  have hφ_mem : ∀ x : Q,
      φ x ∈ @Finset.filter (AffineSubspace Fq (Fin r → Fq))
        (fun s ↦ (s : Set (Fin r → Fq)).Nonempty ∧ s.direction = W)
        (Classical.decPred _) Finset.univ := by
    intro x
    induction x using Quotient.inductionOn' with | h v =>
    simp only [φ, Quotient.lift_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨AffineSubspace.mk'_nonempty v W, AffineSubspace.direction_mk' v W⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ h
    induction x₁ using Quotient.inductionOn' with | h v₁ =>
    induction x₂ using Quotient.inductionOn' with | h v₂ =>
    change AffineSubspace.mk' v₁ W = AffineSubspace.mk' v₂ W at h
    rw [AffineSubspace.mk'_eq_mk'_iff, vsub_eq_sub] at h
    exact Quotient.sound' ((Submodule.quotientRel_def W).mpr h)
  have hφ_surj : ∀ s ∈ @Finset.filter (AffineSubspace Fq (Fin r → Fq))
      (fun s ↦ (s : Set (Fin r → Fq)).Nonempty ∧ s.direction = W)
      (Classical.decPred _) Finset.univ, ∃ x : Q, φ x = s := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨v, hv⟩ := hs.1
    refine ⟨Submodule.Quotient.mk v, ?_⟩
    change AffineSubspace.mk' v W = s
    rw [← hs.2]
    exact AffineSubspace.mk'_eq hv
  have hbij : (Finset.univ : Finset Q).card =
      (@Finset.filter (AffineSubspace Fq (Fin r → Fq))
        (fun s ↦ (s : Set (Fin r → Fq)).Nonempty ∧ s.direction = W)
        (Classical.decPred _) Finset.univ).card :=
    Finset.card_bij (fun x _ ↦ φ x) (fun x _ ↦ hφ_mem x)
      (fun _ _ _ _ h ↦ hφ_inj h) (fun s hs ↦ by
        obtain ⟨x, hx⟩ := hφ_surj s hs
        exact ⟨x, Finset.mem_univ x, hx⟩)
  rw [← hbij, Finset.card_univ, Module.card_eq_pow_finrank (K := Fq) (V := Q)]
  have hdim : Module.finrank Fq Q + Module.finrank Fq W = r := by
    simpa [Q, Module.finrank_fin_fun] using Submodule.finrank_quotient_add_finrank W
  rw [show Module.finrank Fq Q = r - Module.finrank Fq W by omega]

/-- Layer cardinality in `AffineSubspace Fq (Fin r → Fq)`: for $k \in \mathbb{N}$,
the number of affine $k$-flats (rank $k + 1$) is $q^{r - k} \binom{r}{k}_q$. -/
theorem layerCard_affineSubspace (Fq : Type*) [Field Fq] [Fintype Fq] (r k : ℕ) :
    layerCard (AffineSubspace Fq (Fin r → Fq)) (k + 1) =
      Fintype.card Fq ^ (r - k) * qBinom (Fintype.card Fq) r k := by
  classical
  rw [layerCard_def]
  let L := AffineSubspace Fq (Fin r → Fq)
  let Ws := Finset.univ.filter
    (fun W : Submodule Fq (Fin r → Fq) ↦ Module.finrank Fq W = k)
  let Fib : Submodule Fq (Fin r → Fq) → Finset L := fun W ↦
    @Finset.filter L (fun s ↦ (s : Set (Fin r → Fq)).Nonempty ∧ s.direction = W)
      (Classical.decPred _) Finset.univ
  have hpart : rankLayer L (k + 1) = Ws.biUnion Fib := by
    ext s
    simp only [mem_rankLayer, Finset.mem_biUnion, Ws, Fib,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hs
      rw [rk_affineSubspace] at hs
      by_cases hne : (s : Set (Fin r → Fq)).Nonempty
      · simp only [hne, ↓reduceIte] at hs
        exact ⟨s.direction, by omega, hne, rfl⟩
      · simp only [hne, ↓reduceIte] at hs
        omega
    · rintro ⟨W, hW, hne, rfl⟩
      rw [rk_affineSubspace]
      simp only [hne, ↓reduceIte, hW]
  have hdisj : (Ws : Set (Submodule Fq (Fin r → Fq))).PairwiseDisjoint Fib := by
    intro W₁ _ W₂ _ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    exact hne (hs₁.2.symm.trans hs₂.2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hconst : ∀ W ∈ Ws, (Fib W).card = Fintype.card Fq ^ (r - k) := by
    intro W hW
    simp only [Ws, Finset.mem_filter, Finset.mem_univ, true_and] at hW
    rw [card_affineSubspace_direction_eq Fq W, hW]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    Submodule.card_finrank_eq, Module.finrank_fin_fun, mul_comm]

/-- Number of atoms (points) below `s : AffineSubspace Fq (Fin r → Fq)`: `0` for `⊥` and
$q^{\dim s.\mathrm{direction}}$ for nonempty subspaces. -/
theorem atomCount_affineSubspace {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    (s : AffineSubspace Fq (Fin r → Fq)) :
    atomCount s =
      let _ := Classical.propDecidable ((s : Set (Fin r → Fq)).Nonempty)
      if (s : Set (Fin r → Fq)).Nonempty then Fintype.card Fq ^ Module.finrank Fq s.direction
      else 0 := by
  classical
  by_cases hne : (s : Set (Fin r → Fq)).Nonempty
  · simp only [hne, ↓reduceIte, atomCount_def]
    obtain ⟨p₀, hp₀⟩ := hne
    have hbij : (Finset.univ : Finset s.direction).card =
        (@Finset.filter (AffineSubspace Fq (Fin r → Fq))
          (fun a ↦ IsAtom a ∧ a ≤ s) (Classical.decPred _) Finset.univ).card := by
      refine Finset.card_bij
        (fun v _ ↦ ({(v : Fin r → Fq) +ᵥ p₀} : AffineSubspace Fq (Fin r → Fq))) ?_ ?_ ?_
      · intro v _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨isAtom_affineSubspace_iff.mpr ⟨_, rfl⟩, ?_⟩
        simpa [AffineSubspace.le_def] using AffineSubspace.vadd_mem_of_mem_direction v.2 hp₀
      · intro v₁ _ v₂ _ heq
        rw [AffineSubspace.singleton_eq_singleton_iff] at heq
        exact Subtype.ext (add_right_cancel heq)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨p, rfl⟩ := isAtom_affineSubspace_iff.mp ha.1
        have hp : p ∈ s := ha.2 (AffineSubspace.mem_singleton p)
        refine ⟨⟨p -ᵥ p₀, AffineSubspace.vsub_mem_direction hp hp₀⟩, Finset.mem_univ _, ?_⟩
        simp
    rw [← hbij, Finset.card_univ, Module.card_eq_pow_finrank (K := Fq) (V := s.direction)]
  · simp only [hne, ↓reduceIte]
    have hbot : s = ⊥ :=
      (AffineSubspace.coe_eq_bot_iff s).mp (Set.not_nonempty_iff_eq_empty.mp hne)
    rw [hbot, atomCount_bot]

/-- For a nonempty affine subspace `s : AffineSubspace Fq (Fin r → Fq)` with direction dimension
`k`, the number of upward covers `t` (`s ⋖ t`) equals `qBinom (Fintype.card Fq) (r - k) 1`. -/
theorem card_covBy_affineSubspace {Fq : Type*} [Field Fq] [Fintype Fq] {r k : ℕ}
    {s : AffineSubspace Fq (Fin r → Fq)} (hs : (s : Set (Fin r → Fq)).Nonempty)
    (hdim : Module.finrank Fq s.direction = k) :
    (@Finset.filter (AffineSubspace Fq (Fin r → Fq)) (fun t ↦ s ⋖ t)
      (Classical.decPred _) Finset.univ).card =
      qBinom (Fintype.card Fq) (r - k) 1 := by
  classical
  obtain ⟨p₀, hp₀⟩ := hs
  have hs_bot : s ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot s).mp ⟨p₀, hp₀⟩
  let Ws := Finset.univ.filter (fun W : Submodule Fq (Fin r → Fq) ↦
    s.direction ≤ W ∧ W ≤ ⊤ ∧ Module.finrank Fq W = Module.finrank Fq s.direction + 1)
  have hbij : Ws.card =
      (@Finset.filter (AffineSubspace Fq (Fin r → Fq)) (fun t ↦ s ⋖ t)
        (Classical.decPred _) Finset.univ).card := by
    refine Finset.card_bij (fun W _ ↦ AffineSubspace.mk' p₀ W) ?_ ?_ ?_
    · intro W hW
      simp only [Ws, Finset.mem_filter, Finset.mem_univ, true_and] at hW
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : s ≤ AffineSubspace.mk' p₀ W := by
        rw [← AffineSubspace.mk'_eq hp₀]
        exact (AffineSubspace.mk'_le_mk'_iff p₀).mpr hW.1
      have hlt : s < AffineSubspace.mk' p₀ W := lt_of_le_of_ne hle fun h ↦ by
        have hdir := congrArg (fun u ↦ Module.finrank Fq u.direction) h
        rw [AffineSubspace.direction_mk', hW.2.2] at hdir
        omega
      refine covBy_affineSubspace_iff.mpr (Or.inr ⟨hlt, hs_bot, ?_⟩)
      rw [AffineSubspace.direction_mk', hW.2.2]
    · intro W₁ _ W₂ _ heq
      have h := congrArg AffineSubspace.direction heq
      simpa [AffineSubspace.direction_mk'] using h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases covBy_affineSubspace_iff.mp ht with ⟨hbot, _⟩ | ⟨hlt, _, ht_dim⟩
      · exact (hs_bot hbot).elim
      · refine ⟨t.direction, ?_, ?_⟩
        · simp only [Ws, Finset.mem_filter, Finset.mem_univ, true_and, le_top]
          exact ⟨AffineSubspace.direction_le hlt.le, ht_dim⟩
        · exact AffineSubspace.mk'_eq (hlt.le hp₀)
  rw [← hbij, Submodule.card_le_and_le_and_finrank_eq (u := s.direction) (a := ⊤) le_top 1,
    finrank_top, Module.finrank_fin_fun, hdim]

/-- Initial radial Jacobi coefficient for $\mathrm{AG}(r, q)$:
$\beta_0 = \frac{1}{2}\sqrt{q^r}$. -/
theorem jacobiBeta_affineGeom_zero (Fq : Type*) [Field Fq] [Fintype Fq] (r : ℕ) :
    jacobiBeta (AffineSubspace Fq (Fin r → Fq)) 0 =
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Fq : ℝ) ^ r) := by
  classical
  let q := Fintype.card Fq
  let L := AffineSubspace Fq (Fin r → Fq)
  have hlt : (0 : ℕ) < latticeRank L := by
    rw [latticeRank_affineSubspace]; exact Nat.succ_pos r
  rw [jacobiBeta_eq_sum_covBy hlt]
  let S := @Finset.filter (L × L) (fun xy ↦ rk xy.1 = 0 ∧ xy.1 ⋖ xy.2)
    (Classical.decPred _) Finset.univ
  have hterm : ∀ xy ∈ S, (atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ) = 1 := by
    intro ⟨X, Y⟩ hxy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have hX : X = ⊥ := rk_eq_zero_iff.mp hxy.1
    have hY : IsAtom Y := by
      rw [← bot_covBy_iff, ← hX]
      exact hxy.2
    rw [hX, atomCount_bot, atomCount_of_isAtom hY]
    norm_num
  have hS_card : S.card = q ^ r := by
    have hbij : (Finset.univ : Finset (Fin r → Fq)).card = S.card := by
      refine Finset.card_bij
        (fun p _ ↦ (⊥, ({p} : AffineSubspace Fq (Fin r → Fq)))) ?_ ?_ ?_
      · intro p _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rk_bot, true_and]
        exact covBy_affineSubspace_iff.mpr (Or.inl ⟨rfl, p, rfl⟩)
      · intro p₁ _ p₂ _ heq
        have h := congrArg Prod.snd heq
        exact (AffineSubspace.singleton_eq_singleton_iff p₁ p₂).mp h
      · rintro ⟨X, Y⟩ hxy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        have hX : X = ⊥ := rk_eq_zero_iff.mp hxy.1
        rcases covBy_affineSubspace_iff.mp hxy.2 with ⟨_, p, rfl⟩ | ⟨_, hne, _⟩
        · exact ⟨p, Finset.mem_univ p, by subst hX; rfl⟩
        · exact (hne hX).elim
    rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hsum : (∑ xy ∈ S, ((atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ))) = (q : ℝ) ^ r := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hS_card, Nat.cast_pow]
  have hn0 : layerCard L 0 = 1 := layerCard_zero L
  have hn1 : layerCard L 1 = q ^ r := by
    have h := layerCard_affineSubspace Fq r 0
    simpa using h
  rw [hsum, hn0, hn1, Nat.cast_one, one_mul, Nat.cast_pow]
  have hpos : (0 : ℝ) < (q : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) r
  have hsqrt : Real.sqrt ((q : ℝ) ^ r) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  change 1 / (2 * Real.sqrt ((q : ℝ) ^ r)) * (q : ℝ) ^ r = (1 / 2 : ℝ) * Real.sqrt ((q : ℝ) ^ r)
  field_simp [hsqrt]
  exact (Real.sq_sqrt hpos.le).symm

/-- Radial Jacobi coefficients for $\mathrm{AG}(r, q)$ at rank $1 \le k \le r$:
$\beta_k = \frac{(q-1)q^{k-1}}{2}\sqrt{q [k]_q [r-k+1]_q}$, where $q = |F_q|$. -/
theorem jacobiBeta_affineGeom (Fq : Type*) [Field Fq] [Fintype Fq] {r k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    let q := Fintype.card Fq
    jacobiBeta (AffineSubspace Fq (Fin r → Fq)) k =
      (((q : ℝ) - 1) * (q : ℝ) ^ (k - 1) / 2) *
        Real.sqrt ((q : ℝ) * qNumber q k * qNumber q (r - k + 1)) := by
  classical
  intro q
  have hq : 1 < q := Fintype.one_lt_card
  let L := AffineSubspace Fq (Fin r → Fq)
  have hlt : k < latticeRank L := by
    rw [latticeRank_affineSubspace]; omega
  rw [jacobiBeta_eq_sum_covBy hlt]
  let S := @Finset.filter (L × L) (fun xy ↦ rk xy.1 = k ∧ xy.1 ⋖ xy.2)
    (Classical.decPred _) Finset.univ
  have hterm : ∀ xy ∈ S,
      (atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ) = ((q : ℝ) - 1) * (q : ℝ) ^ (k - 1) := by
    intro ⟨X, Y⟩ hxy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have hX_ne : (X : Set (Fin r → Fq)).Nonempty := by
      refine (AffineSubspace.nonempty_iff_ne_bot X).mpr fun hbot ↦ ?_
      rw [hbot, rk_bot] at hxy; omega
    have hY_ne : (Y : Set (Fin r → Fq)).Nonempty := hX_ne.mono hxy.2.lt.le
    have hX_dim : Module.finrank Fq X.direction = k - 1 := by
      have hr := hxy.1
      rw [rk_affineSubspace] at hr
      simp only [hX_ne, ↓reduceIte] at hr
      omega
    have hY_dim : Module.finrank Fq Y.direction = k := by
      have hr := rk_covBy hxy.2
      rw [hxy.1, rk_affineSubspace] at hr
      simp only [hY_ne, ↓reduceIte] at hr
      omega
    rw [atomCount_affineSubspace X, atomCount_affineSubspace Y]
    simp only [hX_ne, hY_ne, ↓reduceIte, hX_dim, hY_dim, Nat.cast_pow]
    change (q : ℝ) ^ k - (q : ℝ) ^ (k - 1) = ((q : ℝ) - 1) * (q : ℝ) ^ (k - 1)
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, pow_succ']
    simp only [Nat.add_sub_cancel]
    ring
  let T := (rankLayer L k).sigma (fun X ↦
    @Finset.filter L (fun Y ↦ X ⋖ Y) (Classical.decPred _) Finset.univ)
  have hS_card : S.card = q ^ (r - (k - 1)) * qBinom q r (k - 1) * qBinom q (r - (k - 1)) 1 := by
    have hbij : S.card = T.card := by
      refine Finset.card_bij (fun xy _ ↦ ⟨xy.1, xy.2⟩) ?_ ?_ ?_
      · intro ⟨X, Y⟩ hxy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        simp only [T, Finset.mem_sigma, mem_rankLayer, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact hxy
      · intro ⟨X₁, Y₁⟩ _ ⟨X₂, Y₂⟩ _ heq
        cases heq; rfl
      · intro ⟨X, Y⟩ hxy
        simp only [T, Finset.mem_sigma, mem_rankLayer, Finset.mem_filter, Finset.mem_univ,
          true_and] at hxy
        exact ⟨(X, Y), by simpa [S] using hxy, rfl⟩
    rw [hbij, Finset.card_sigma]
    have hconst : ∀ X ∈ rankLayer L k,
        (@Finset.filter L (fun Y ↦ X ⋖ Y) (Classical.decPred _) Finset.univ).card =
          qBinom q (r - (k - 1)) 1 := fun X hX ↦ by
      have hX_rk : rk X = k := mem_rankLayer.mp hX
      have hX_ne : (X : Set (Fin r → Fq)).Nonempty := by
        refine (AffineSubspace.nonempty_iff_ne_bot X).mpr fun hbot ↦ ?_
        rw [hbot, rk_bot] at hX_rk; omega
      have hX_dim : Module.finrank Fq X.direction = k - 1 := by
        rw [rk_affineSubspace] at hX_rk
        simp only [hX_ne, ↓reduceIte] at hX_rk
        omega
      exact card_covBy_affineSubspace hX_ne hX_dim
    have hlayer : layerCard L k = q ^ (r - (k - 1)) * qBinom q r (k - 1) := by
      have h := layerCard_affineSubspace Fq r (k - 1)
      simpa [show k - 1 + 1 = k by omega] using h
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ← layerCard_def, hlayer]
  have hsum : (∑ xy ∈ S, ((atomCount xy.2 : ℝ) - (atomCount xy.1 : ℝ))) =
      (((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ) *
        qNumber q (r - k + 1)) * (((q : ℝ) - 1) * (q : ℝ) ^ (k - 1)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hS_card,
      Nat.cast_mul, Nat.cast_mul, show r - (k - 1) = r - k + 1 by omega,
      ← qNumber_eq_natCast_qBinom_one hq (r - k + 1)]
  have hn_k : (layerCard L k : ℝ) =
      ((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ) := by
    have h := layerCard_affineSubspace Fq r (k - 1)
    rw [show k - 1 + 1 = k by omega, show r - (k - 1) = r - k + 1 by omega] at h
    rw [h, Nat.cast_mul]
  have hn_k1 : (layerCard L (k + 1) : ℝ) =
      ((q ^ (r - k) : ℕ) : ℝ) * ((qBinom q r k : ℕ) : ℝ) := by
    rw [layerCard_affineSubspace Fq r k, Nat.cast_mul]
  rw [hsum, hn_k, hn_k1]
  have hA_pos : (0 : ℝ) < ((qBinom q r (k - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega))
  have hB_pos : (0 : ℝ) < ((qBinom q r k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos q hkr)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hp1_pos : (0 : ℝ) < ((q ^ (r - k + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos hq_pos _
  have hp0_pos : (0 : ℝ) < ((q ^ (r - k) : ℕ) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos hq_pos _
  have hC_pos : 0 < qNumber q k := qNumber_pos hq hk1
  have hD_pos : 0 < qNumber q (r - k + 1) := qNumber_pos hq (Nat.succ_pos _)
  have hstep_nat := congrArg (Nat.cast : ℕ → ℝ) (qBinom_mul_pow_sub_one q r (k - 1))
  have hq1 : 1 ≤ q := hq.le
  have hk_pow : 1 ≤ q ^ k := Nat.one_le_pow _ q hq1
  have hrk1_pow : 1 ≤ q ^ (r - k + 1) := Nat.one_le_pow _ q hq1
  rw [show k - 1 + 1 = k by omega, show r - (k - 1) = r - k + 1 by omega,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk_pow, Nat.cast_sub hrk1_pow,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hstep_nat
  have hstep : ((qBinom q r k : ℕ) : ℝ) * qNumber q k =
      ((qBinom q r (k - 1) : ℕ) : ℝ) * qNumber q (r - k + 1) := by
    rw [qNumber_def, qNumber_def, mul_div_assoc', mul_div_assoc', hstep_nat]
  have hpow_rel : ((q ^ (r - k + 1) : ℕ) : ℝ) = (q : ℝ) * ((q ^ (r - k) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, pow_succ']
  have hsqrt_eq :
      (((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ) * qNumber q (r - k + 1)) /
        Real.sqrt ((((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ)) *
          (((q ^ (r - k) : ℕ) : ℝ) * ((qBinom q r k : ℕ) : ℝ))) =
        Real.sqrt ((q : ℝ) * qNumber q k * qNumber q (r - k + 1)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hden : (((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ)) *
        (((q ^ (r - k) : ℕ) : ℝ) * ((qBinom q r k : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [div_eq_iff hden]
    calc
      (((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ) *
          qNumber q (r - k + 1)) ^ 2
        = ((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ) *
            qNumber q (r - k + 1) * ((q ^ (r - k + 1) : ℕ) : ℝ) *
            (((qBinom q r (k - 1) : ℕ) : ℝ) * qNumber q (r - k + 1)) := by ring
      _ = ((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ) *
            qNumber q (r - k + 1) * ((q : ℝ) * ((q ^ (r - k) : ℕ) : ℝ)) *
            (((qBinom q r k : ℕ) : ℝ) * qNumber q k) := by
          rw [hpow_rel, hstep]
      _ = (q : ℝ) * qNumber q k * qNumber q (r - k + 1) *
            ((((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ)) *
              (((q ^ (r - k) : ℕ) : ℝ) * ((qBinom q r k : ℕ) : ℝ))) := by ring
  calc
    1 / (2 * Real.sqrt ((((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ)) *
        (((q ^ (r - k) : ℕ) : ℝ) * ((qBinom q r k : ℕ) : ℝ)))) *
        ((((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ) * qNumber q (r - k + 1)) *
          (((q : ℝ) - 1) * (q : ℝ) ^ (k - 1)))
      = (((q : ℝ) - 1) * (q : ℝ) ^ (k - 1) / 2) *
          ((((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ) *
            qNumber q (r - k + 1)) /
            Real.sqrt ((((q ^ (r - k + 1) : ℕ) : ℝ) * ((qBinom q r (k - 1) : ℕ) : ℝ)) *
              (((q ^ (r - k) : ℕ) : ℝ) * ((qBinom q r k : ℕ) : ℝ)))) := by ring
    _ = (((q : ℝ) - 1) * (q : ℝ) ^ (k - 1) / 2) *
          Real.sqrt ((q : ℝ) * qNumber q k * qNumber q (r - k + 1)) := by
      rw [hsqrt_eq]

/-- Fractional-exponent form of the radial Jacobi coefficients for $\mathrm{AG}(r, q)$ at rank
$1 \le k \le r$: $\beta_k = \frac{1}{2}(q-1)q^{k - 1/2}\sqrt{[k]_q [r-k+1]_q}$. -/
theorem jacobiBeta_affineGeom_rpow (Fq : Type*) [Field Fq] [Fintype Fq] {r k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    let q := Fintype.card Fq
    jacobiBeta (AffineSubspace Fq (Fin r → Fq)) k =
      (1 / 2 : ℝ) * ((q : ℝ) - 1) * (q : ℝ) ^ ((k : ℝ) - 1 / 2) *
        Real.sqrt (qNumber q k * qNumber q (r - k + 1)) := by
  intro q
  rw [jacobiBeta_affineGeom Fq hk1 hkr]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : (q : ℝ) * qNumber q k * qNumber q (r - k + 1) =
      (q : ℝ) * (qNumber q k * qNumber q (r - k + 1)) := mul_assoc _ _ _
  rw [hmul, Real.sqrt_mul hq_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast (q : ℝ) (k - 1)]
  have hexp : ((k - 1 : ℕ) : ℝ) + 1 / 2 = (k : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
    ring
  calc
    ((q : ℝ) - 1) * (q : ℝ) ^ ((k - 1 : ℕ) : ℝ) / 2 *
        ((q : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (qNumber q k * qNumber q (r - k + 1)))
      = (1 / 2 : ℝ) * ((q : ℝ) - 1) *
          ((q : ℝ) ^ ((k - 1 : ℕ) : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) *
          Real.sqrt (qNumber q k * qNumber q (r - k + 1)) := by ring
    _ = (1 / 2 : ℝ) * ((q : ℝ) - 1) * (q : ℝ) ^ ((k : ℝ) - 1 / 2) *
          Real.sqrt (qNumber q k * qNumber q (r - k + 1)) := by
        rw [← Real.rpow_add hq_pos, hexp]

/-- On $\mathrm{AG}(1, 2) = \mathrm{AffineSubspace}\,(\mathrm{ZMod}\,2)\,(\mathrm{Fin}\,1 \to
\mathrm{ZMod}\,2)$ ($q = 2$, $r = 1$, rank $2$), the initial radial Jacobi coefficient
$J_{0,1} = \beta_0$ equals $\frac{1}{2}\sqrt{2} > 0$, whereas
$\frac{1}{2}(q-1)q^{k-1/2}\sqrt{[k]_q[r-k+1]_q}$ vanishes at $k = 0$ because $[0]_2 = 0$. -/
theorem affineGeom_zmod2_fin1_beta_zero_counterexample :
    let L := AffineSubspace (ZMod 2) (Fin 1 → ZMod 2)
    let q := Fintype.card (ZMod 2)
    0 < latticeRank L ∧
      jacobiBeta L 0 = (1 / 2 : ℝ) * Real.sqrt 2 ∧
      (1 / 2 : ℝ) * ((q : ℝ) - 1) * (q : ℝ) ^ ((0 : ℝ) - 1 / 2) *
        Real.sqrt (qNumber q 0 * qNumber q (1 - 0 + 1)) = 0 ∧
      jacobiBeta L 0 ≠
        (1 / 2 : ℝ) * ((q : ℝ) - 1) * (q : ℝ) ^ ((0 : ℝ) - 1 / 2) *
          Real.sqrt (qNumber q 0 * qNumber q (1 - 0 + 1)) := by
  intro L q
  have hq : q = 2 := ZMod.card 2
  have hbeta : jacobiBeta L 0 = (1 / 2 : ℝ) * Real.sqrt 2 := by
    simpa [L, q, hq] using jacobiBeta_affineGeom_zero (ZMod 2) 1
  have hrhs : (1 / 2 : ℝ) * ((q : ℝ) - 1) * (q : ℝ) ^ ((0 : ℝ) - 1 / 2) *
      Real.sqrt (qNumber q 0 * qNumber q (1 - 0 + 1)) = 0 := by
    simp [qNumber_zero]
  refine ⟨by simp [L], hbeta, hrhs, ?_⟩
  rw [hbeta, hrhs]
  positivity

end AffineGeometry

end Papers.arxiv_2603_24949
