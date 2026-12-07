module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muskan Khaneja, Prasant Singh, "Minimum
   Schubert Codewords and Second-Minimum Grassmann Codewords", arXiv:2609.04916 (v2),
   https://arxiv.org/abs/2609.04916v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Decomposable

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Exterior Decomposability and Annihilator Subspaces

This module develops the multilinear algebra foundations needed throughout the formalization of
Muskan Khaneja and Prasant Singh, *Minimum Schubert Codewords and Second-Minimum Grassmann
Codewords* (`arXiv:2609.04916v2`): `wedgeVec`, `annihilatorSubspace` ($V_f$), `IsDecomposable`,
$\dim V_f \le k$ for $f \ne 0$ with equality iff $f$ is completely decomposable, and
decomposability in degrees $1$, $\dim_F V - 1$, and $\dim_F V$.

## Main declarations

- `Papers.arxiv_2609_04916.wedgeVec`, `Papers.arxiv_2609_04916.annihilatorSubspace`,
  `Papers.arxiv_2609_04916.IsDecomposable`,
  `Papers.arxiv_2609_04916.finrank_annihilatorSubspace_le`,
  `Papers.arxiv_2609_04916.finrank_annihilatorSubspace_eq_iff_isDecomposable`,
  `Papers.arxiv_2609_04916.exists_smul_ιMulti_of_basis_annihilatorSubspace`.

## Source correspondence

- Section 2 (`main.tex`, lines 169–174): annihilator subspace $V_f$
  and decomposability criterion.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators

section WedgeAndAnnihilator

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The right-wedge linear map $x \mapsto f \wedge x$ from $V$ to $\bigwedge^{k+1} V$. -/
noncomputable def wedgeVec {k : ℕ} (f : ⋀[F]^k V) : V →ₗ[F] ⋀[F]^(k + 1) V :=
  (exteriorPower.wedge F V k 1 f).comp (exteriorPower.oneEquiv F V).symm.toLinearMap

/-- Definitional unfolding of `wedgeVec`. -/
theorem wedgeVec_def {k : ℕ} (f : ⋀[F]^k V) :
    wedgeVec f =
      (exteriorPower.wedge F V k 1 f).comp (exteriorPower.oneEquiv F V).symm.toLinearMap := by
  rfl

/-- Pointwise evaluation of `wedgeVec`. -/
theorem wedgeVec_apply {k : ℕ} (f : ⋀[F]^k V) (x : V) :
    wedgeVec f x = exteriorPower.wedge F V k 1 f ((exteriorPower.oneEquiv F V).symm x) := by
  rfl

/-- Inside `ExteriorAlgebra F V`, `wedgeVec f x` is right multiplication by $\iota(x)$. -/
@[simp, grind =]
theorem coe_wedgeVec_apply {k : ℕ} (f : ⋀[F]^k V) (x : V) :
    (wedgeVec f x : ExteriorAlgebra F V) =
      (f : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x := by
  simp [wedgeVec_apply, exteriorPower.oneEquiv_symm_apply, ExteriorAlgebra.ιMulti_succ_apply]

/-- Right-wedging a pure exterior product `ιMulti F k v` with `x` appends `x` via `Fin.snoc`. -/
@[simp]
theorem wedgeVec_ιMulti {k : ℕ} (v : Fin k → V) (x : V) :
    wedgeVec (exteriorPower.ιMulti F k v) x =
      exteriorPower.ιMulti F (k + 1) (Fin.snoc v x) := by
  rw [wedgeVec_apply, exteriorPower.oneEquiv_symm_apply, exteriorPower.wedge_ιMulti,
    Fin.append_right_eq_snoc]

/-- Right-wedging the zero exterior vector yields the zero linear map. -/
@[simp]
theorem wedgeVec_zero (k : ℕ) : wedgeVec (0 : ⋀[F]^k V) = 0 := by ext x; simp [wedgeVec_apply]

/-- Right-wedging is additive in the exterior vector $f$. -/
theorem wedgeVec_add {k : ℕ} (f g : ⋀[F]^k V) : wedgeVec (f + g) = wedgeVec f + wedgeVec g := by
  ext x; simp [wedgeVec_apply]

/-- Right-wedging commutes with scalar multiplication in the exterior vector $f$. -/
theorem wedgeVec_smul {k : ℕ} (c : F) (f : ⋀[F]^k V) : wedgeVec (c • f) = c • wedgeVec f := by
  ext x; simp [wedgeVec_apply]

/-- `wedgeVec f x` vanishes iff `(f : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x = 0`. -/
theorem wedgeVec_eq_zero_iff {k : ℕ} (f : ⋀[F]^k V) (x : V) :
    wedgeVec f x = 0 ↔ (f : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x = 0 := by
  rw [← Subtype.coe_inj, coe_wedgeVec_apply, ZeroMemClass.coe_zero]

/-- The annihilator subspace $V_f = \{x \in V : f \wedge x = 0\}$ of $f \in \bigwedge^k V$. -/
noncomputable def annihilatorSubspace {k : ℕ} (f : ⋀[F]^k V) : Submodule F V :=
  LinearMap.ker (wedgeVec f)

/-- Definitional unfolding of `annihilatorSubspace`. -/
theorem annihilatorSubspace_def {k : ℕ} (f : ⋀[F]^k V) :
    annihilatorSubspace f = LinearMap.ker (wedgeVec f) := by
  rfl

/-- A vector $x \in V$ belongs to `annihilatorSubspace f` if and only if `wedgeVec f x = 0`. -/
@[simp, grind =]
theorem mem_annihilatorSubspace_iff {k : ℕ} (f : ⋀[F]^k V) (x : V) :
    x ∈ annihilatorSubspace f ↔ wedgeVec f x = 0 := by
  rfl

/-- A vector $x \in V$ belongs to $V_f$ iff $(f : \mathrm{ExteriorAlgebra}\,F\,V) * \iota(x) = 0$.
-/
theorem mem_annihilatorSubspace_iff_mul_ι_eq_zero {k : ℕ} (f : ⋀[F]^k V) (x : V) :
    x ∈ annihilatorSubspace f ↔ (f : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x = 0 :=
  wedgeVec_eq_zero_iff f x

/-- Scaling $f$ by a nonzero scalar leaves `annihilatorSubspace f` invariant. -/
theorem annihilatorSubspace_smul_of_ne_zero {k : ℕ} {c : F} (hc : c ≠ 0) (f : ⋀[F]^k V) :
    annihilatorSubspace (c • f) = annihilatorSubspace f := by
  ext x; simp [mem_annihilatorSubspace_iff, wedgeVec_smul, hc]

/-- Scaling $f$ by a unit leaves `annihilatorSubspace f` invariant. -/
@[simp]
theorem annihilatorSubspace_units_smul {k : ℕ} (c : Fˣ) (f : ⋀[F]^k V) :
    annihilatorSubspace ((c : F) • f) = annihilatorSubspace f :=
  annihilatorSubspace_smul_of_ne_zero c.ne_zero f

/-- The intersection $V_f \cap V_g$ is contained in $V_{f + g}$. -/
theorem inf_annihilatorSubspace_le_add {k : ℕ} (f g : ⋀[F]^k V) :
    annihilatorSubspace f ⊓ annihilatorSubspace g ≤ annihilatorSubspace (f + g) := by
  intro x ⟨hf, hg⟩
  rw [mem_annihilatorSubspace_iff, wedgeVec_add, LinearMap.add_apply,
    (mem_annihilatorSubspace_iff f x).mp hf, (mem_annihilatorSubspace_iff g x).mp hg, add_zero]

/-- An element $f \in \bigwedge^k V$ is completely decomposable if $f \ne 0$ and
$f = c \,(v_1 \wedge \dots \wedge v_k)$ for some $c \in F^\times$ and $v_1, \dots, v_k \in V$
(for $k \ge 1$, equivalently $f \in \mathrm{range}(\iota_{\mathrm{Multi}})$; for $k = 0$, every
nonzero element of $\bigwedge^0 V \cong F$). -/
def IsDecomposable {k : ℕ} (f : ⋀[F]^k V) : Prop :=
  f ≠ 0 ∧ ∃ (c : Fˣ) (v : Fin k → V), f = c.1 • exteriorPower.ιMulti F k v

/-- Definitional unfolding of `IsDecomposable`. -/
theorem isDecomposable_def {k : ℕ} (f : ⋀[F]^k V) :
    IsDecomposable f =
      (f ≠ 0 ∧ ∃ (c : Fˣ) (v : Fin k → V), f = c.1 • exteriorPower.ιMulti F k v) := by
  rfl

/-- Unfolding equivalence for `IsDecomposable`. -/
@[simp, grind =]
theorem isDecomposable_iff {k : ℕ} (f : ⋀[F]^k V) :
    IsDecomposable f ↔
      f ≠ 0 ∧ ∃ (c : Fˣ) (v : Fin k → V), f = c.1 • exteriorPower.ιMulti F k v := by
  rfl

/-- Any completely decomposable element of $\bigwedge^k V$ is nonzero. -/
theorem IsDecomposable.ne_zero {k : ℕ} {f : ⋀[F]^k V} (hf : IsDecomposable f) : f ≠ 0 := by
  exact ((isDecomposable_iff f).mp hf).1

/-- For $1 \le k$, complete decomposability is equivalent to $f \ne 0$ and $f$ lying in the range
of `exteriorPower.ιMulti F k`. -/
theorem isDecomposable_iff_of_one_le {k : ℕ} (hk : 1 ≤ k) (f : ⋀[F]^k V) :
    IsDecomposable f ↔ f ≠ 0 ∧ f ∈ Set.range (exteriorPower.ιMulti F k) := by
  rw [isDecomposable_iff]
  refine ⟨fun ⟨hf0, c, v, hv⟩ ↦ ⟨hf0, Function.update v ⟨0, hk⟩ (c.1 • v ⟨0, hk⟩), ?_⟩,
    fun ⟨hf0, v, hv⟩ ↦ ⟨hf0, 1, v, by simpa using hv.symm⟩⟩
  rw [hv, AlternatingMap.map_update_smul, Function.update_eq_self]

/-- An element $f \in \bigwedge^k V$ is completely decomposable iff it is a unit multiple of the
exterior product of a linearly independent $k$-tuple of vectors in $V$. -/
theorem isDecomposable_iff_exists_units_smul_linearIndependent {k : ℕ} (f : ⋀[F]^k V) :
    IsDecomposable f ↔
      ∃ (c : Fˣ) (v : Fin k → V),
        LinearIndependent F v ∧ c.1 • exteriorPower.ιMulti F k v = f := by
  rw [isDecomposable_iff]
  constructor
  · rintro ⟨hf0, c, v, rfl⟩
    refine ⟨c, v, (exteriorPower.ιMulti_ne_zero_iff v).mp ?_, rfl⟩
    intro h0; exact hf0 (by simp [h0])
  · rintro ⟨c, v, hv, rfl⟩
    exact ⟨smul_ne_zero c.ne_zero ((exteriorPower.ιMulti_ne_zero_iff v).mpr hv), c, v, rfl⟩

/-- For $1 \le k$, an element $f \in \bigwedge^k V$ is completely decomposable iff it is the
exterior product of a linearly independent $k$-tuple of vectors in $V$. -/
theorem isDecomposable_iff_exists_linearIndependent_of_one_le {k : ℕ} (hk : 1 ≤ k)
    (f : ⋀[F]^k V) :
    IsDecomposable f ↔ ∃ v : Fin k → V, LinearIndependent F v ∧ exteriorPower.ιMulti F k v = f := by
  rw [isDecomposable_iff_of_one_le hk]
  constructor
  · rintro ⟨hf0, v, rfl⟩; exact ⟨v, (exteriorPower.ιMulti_ne_zero_iff v).mp hf0, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨(exteriorPower.ιMulti_ne_zero_iff v).mpr hv, v, rfl⟩

/-- For a linearly independent $v : \mathrm{Fin}\,k \to V$, `ιMulti F k v` is decomposable. -/
theorem isDecomposable_ιMulti_of_linearIndependent {k : ℕ} {v : Fin k → V}
    (hv : LinearIndependent F v) : IsDecomposable (exteriorPower.ιMulti F k v) :=
  (isDecomposable_iff_exists_units_smul_linearIndependent _).mpr ⟨1, v, hv, one_smul _ _⟩

/-- Scaling a completely decomposable element by $c \ne 0$ preserves complete decomposability. -/
theorem IsDecomposable.smul {k : ℕ} {c : F} (hc : c ≠ 0) {f : ⋀[F]^k V}
    (hf : IsDecomposable f) : IsDecomposable (c • f) := by
  obtain ⟨hf0, c₀, v, rfl⟩ := (isDecomposable_iff f).mp hf
  refine ⟨smul_ne_zero hc hf0, Units.mk0 c hc * c₀, v, ?_⟩
  simp [Units.val_mul, mul_smul]

/-- For a linearly independent family $v : \mathrm{Fin}\,k \to V$, the annihilator subspace of
$v_1 \wedge \dots \wedge v_k$ is the span of $\{v_1, \dots, v_k\}$. -/
theorem annihilatorSubspace_ιMulti {k : ℕ} {v : Fin k → V} (hv : LinearIndependent F v) :
    annihilatorSubspace (exteriorPower.ιMulti F k v) = Submodule.span F (Set.range v) := by
  ext x
  rw [mem_annihilatorSubspace_iff_mul_ι_eq_zero,
    TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hv,
    ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (exteriorPower.ιMulti F k v).2, smul_eq_zero]
  have : (-1 : F) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr one_ne_zero); tauto

/-- For a linearly independent family $v : \mathrm{Fin}\,k \to V$, the annihilator subspace of
$v_1 \wedge \dots \wedge v_k$ has dimension $k$. -/
theorem finrank_annihilatorSubspace_ιMulti {k : ℕ} {v : Fin k → V} (hv : LinearIndependent F v) :
    Module.finrank F (annihilatorSubspace (exteriorPower.ιMulti F k v)) = k := by
  rw [annihilatorSubspace_ιMulti hv, finrank_span_eq_card hv, Fintype.card_fin]

/-- If $f \in \bigwedge^k V$ is completely decomposable, then $\dim_F V_f = k$. -/
theorem IsDecomposable.finrank_annihilatorSubspace {k : ℕ} {f : ⋀[F]^k V}
    (hf : IsDecomposable f) : Module.finrank F (annihilatorSubspace f) = k := by
  obtain ⟨c, v, hv, rfl⟩ := (isDecomposable_iff_exists_units_smul_linearIndependent f).mp hf
  rw [annihilatorSubspace_units_smul]
  exact finrank_annihilatorSubspace_ιMulti hv

/-- If $f \in \bigwedge^k V$ is completely decomposable, then $V_f$ is finite-dimensional. -/
theorem IsDecomposable.finiteDimensional_annihilatorSubspace {k : ℕ} {f : ⋀[F]^k V}
    (hf : IsDecomposable f) : FiniteDimensional F (annihilatorSubspace f) := by
  obtain ⟨c, v, hv, rfl⟩ := (isDecomposable_iff_exists_units_smul_linearIndependent f).mp hf
  rw [annihilatorSubspace_units_smul, annihilatorSubspace_ιMulti hv]
  exact FiniteDimensional.span_of_finite F (Set.finite_range v)

/-- Every nonzero element of $\bigwedge^0 V$ is completely decomposable. -/
theorem isDecomposable_of_degree_zero {f : ⋀[F]^0 V} (hf : f ≠ 0) : IsDecomposable f := by
  have hc0 : exteriorPower.zeroEquiv F V f ≠ 0 :=
    fun h0 ↦ hf ((exteriorPower.zeroEquiv F V).injective (by simpa using h0))
  refine ⟨hf, Units.mk0 _ hc0, Fin.elim0, (exteriorPower.zeroEquiv F V).injective ?_⟩
  simp [exteriorPower.zeroEquiv_ιMulti]

/-- Every nonzero element of $\bigwedge^1 V$ is completely decomposable. -/
theorem isDecomposable_of_degree_one {f : ⋀[F]^1 V} (hf : f ≠ 0) : IsDecomposable f := by
  rw [isDecomposable_iff_of_one_le le_rfl]
  exact ⟨hf, fun _ ↦ exteriorPower.oneEquiv F V f, (exteriorPower.oneEquiv F V).symm_apply_apply f⟩

/-- Right-wedging a completely decomposable $f \in \bigwedge^k V$ by $x \notin V_f$ yields a
completely decomposable element of $\bigwedge^{k+1} V$ with annihilator $V_f \oplus \langle x
\rangle$. -/
theorem isDecomposable_wedgeVec {k : ℕ} {f : ⋀[F]^k V} (hf : IsDecomposable f) {x : V}
    (hx : x ∉ annihilatorSubspace f) :
    IsDecomposable (wedgeVec f x) ∧
      annihilatorSubspace (wedgeVec f x) = annihilatorSubspace f ⊔ Submodule.span F {x} := by
  obtain ⟨c, v, hv, rfl⟩ := (isDecomposable_iff_exists_units_smul_linearIndependent f).mp hf
  rw [annihilatorSubspace_units_smul, annihilatorSubspace_ιMulti hv] at hx
  have hvx : LinearIndependent F (Fin.snoc v x) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
    have hglast : g (Fin.last k) = 0 := by
      by_contra hne
      apply hx
      have h1 : g (Fin.last k) • x = -∑ i : Fin k, g i.castSucc • v i :=
        eq_neg_of_add_eq_zero_right hg
      have hx_eq : x = -((g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • v i) := by
        calc x = (g (Fin.last k))⁻¹ • (g (Fin.last k) • x) := (inv_smul_smul₀ hne x).symm
          _ = -((g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • v i) := by rw [h1, smul_neg]
      rw [hx_eq]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))
    rw [hglast, zero_smul, add_zero] at hg
    intro i
    exact i.lastCases hglast (fun j ↦ Fintype.linearIndependent_iff.mp hv (g ∘ Fin.castSucc) hg j)
  refine ⟨?_, ?_⟩
  · rw [wedgeVec_smul, LinearMap.smul_apply, wedgeVec_ιMulti]
    exact (isDecomposable_ιMulti_of_linearIndependent hvx).smul c.ne_zero
  · rw [wedgeVec_smul, LinearMap.smul_apply, wedgeVec_ιMulti, annihilatorSubspace_units_smul,
      annihilatorSubspace_units_smul, annihilatorSubspace_ιMulti hvx, annihilatorSubspace_ιMulti hv]
    have hrange : Set.range (Fin.snoc v x) = Set.range v ∪ {x} := by
      ext y; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
      · refine i.lastCases (fun h ↦ Or.inr ?_) (fun j h ↦ Or.inl ⟨j, ?_⟩) hi
        · simpa using h.symm
        · simpa using h
      · rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, by simp⟩
        · exact ⟨Fin.last k, by simp⟩
    rw [hrange, Submodule.span_union]

private lemma linearIndepOn_range_of_linearIndependent {ι : Type*} {g : ι → V}
    (hg : LinearIndependent F g) : LinearIndepOn F id (Set.range g) := by
  have hcomp : ((↑) : Set.range g → V) = g ∘ (Equiv.ofInjective g hg.injective).symm := by
    ext x; exact (Equiv.apply_ofInjective_symm hg.injective x).symm
  change LinearIndependent F (Subtype.val : Set.range g → V)
  rw [hcomp]; exact hg.comp _ (Equiv.injective _)

end WedgeAndAnnihilator

section FiniteDimensionalAnnihilator

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- For any nonzero $f \in \bigwedge^k V$ over a finite-dimensional vector space $V$, the
annihilator subspace $V_f$ satisfies $\dim_F V_f \le k$. -/
theorem finrank_annihilatorSubspace_le {k : ℕ} {f : ⋀[F]^k V} (hf : f ≠ 0) :
    Module.finrank F (annihilatorSubspace f) ≤ k := by
  classical
  set A := annihilatorSubspace f
  let bA : Module.Basis (Fin (Module.finrank F A)) F A := Module.finBasis F A
  have hliA := bA.linearIndependent.map' A.subtype A.ker_subtype
  have hs' := linearIndepOn_range_of_linearIndependent hliA
  let I := hs'.extend (Set.subset_univ _)
  let e : Module.Basis I F V := Module.Basis.extend hs'
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have hf_repr : (e.exteriorPower k).repr f ≠ 0 := fun h0 ↦
    hf ((e.exteriorPower k).repr.injective (by simpa using h0))
  obtain ⟨t, ht⟩ : ∃ t : Set.powersetCard I k, (e.exteriorPower k).repr f t ≠ 0 := by
    by_contra h; push Not at h; exact hf_repr (Finsupp.ext h)
  let emb : Fin (Module.finrank F A) ↪ I :=
    ⟨fun i ↦ ⟨A.subtype (bA i), hs'.subset_extend _ ⟨i, rfl⟩⟩,
      fun _ _ hij ↦ hliA.injective (congr_arg (Subtype.val : I → V) hij)⟩
  have hsub : Finset.univ.map emb ⊆ t.val := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩
    by_contra hnot
    refine ht (exteriorPower.basis_repr_eq_zero_of_mul_ι_eq_zero e f ?_ hnot)
    rw [Module.Basis.extend_apply_self hs', ← mem_annihilatorSubspace_iff_mul_ι_eq_zero]
    exact (bA i).2
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Set.powersetCard.mem_iff.mp t.2] at hcard

/-- If $\dim_F V_f = k$ for a nonzero $f \in \bigwedge^k V$, then $f$ is a nonzero scalar multiple
of a pure exterior product of $k$ linearly independent vectors. -/
theorem exists_smul_ιMulti_of_finrank_annihilatorSubspace_eq {k : ℕ} {f : ⋀[F]^k V}
    (hf : f ≠ 0) (hdim : Module.finrank F (annihilatorSubspace f) = k) :
    ∃ c : F, c ≠ 0 ∧ ∃ v : Fin k → V, LinearIndependent F v ∧
      c • exteriorPower.ιMulti F k v = f := by
  classical
  set A := annihilatorSubspace f
  let bA : Module.Basis (Fin k) F A := Module.finBasisOfFinrankEq F A hdim
  have hliA := bA.linearIndependent.map' A.subtype A.ker_subtype
  have hs' := linearIndepOn_range_of_linearIndependent hliA
  let I := hs'.extend (Set.subset_univ _)
  let e : Module.Basis I F V := Module.Basis.extend hs'
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let emb : Fin k ↪ I :=
    ⟨fun i ↦ ⟨A.subtype (bA i), hs'.subset_extend _ ⟨i, rfl⟩⟩,
      fun _ _ hij ↦ hliA.injective (congr_arg (Subtype.val : I → V) hij)⟩
  let t₀ : Set.powersetCard I k :=
    ⟨Finset.univ.map emb, by
      rw [Set.powersetCard.mem_iff, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
  have hsub : ∀ t : Set.powersetCard I k, (e.exteriorPower k).repr f t ≠ 0 → t = t₀ := fun t ht ↦
    Subtype.ext <| (Finset.eq_of_subset_of_card_le (s := t₀.val) (t := t.val) (fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩
      by_contra hnot
      refine ht (exteriorPower.basis_repr_eq_zero_of_mul_ι_eq_zero e f ?_ hnot)
      rw [Module.Basis.extend_apply_self hs', ← mem_annihilatorSubspace_iff_mul_ι_eq_zero]
      exact (bA i).2)
      (by rw [Set.powersetCard.mem_iff.mp t.2, Set.powersetCard.mem_iff.mp t₀.2])).symm
  have hf_sum := (e.exteriorPower k).sum_repr f
  rw [Finset.sum_eq_single t₀] at hf_sum
  · set c := (e.exteriorPower k).repr f t₀
    let v : Fin k → V := e ∘ Set.powersetCard.ofFinEmbEquiv.symm t₀
    have hv_eq : exteriorPower.ιMulti F k v = e.exteriorPower k t₀ := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    have hc : c ≠ 0 := fun hc0 ↦ hf (by rw [← hf_sum, hc0, zero_smul])
    have hv_li : LinearIndependent F v := by
      rw [← exteriorPower.ιMulti_ne_zero_iff, hv_eq]; exact (e.exteriorPower k).ne_zero t₀
    exact ⟨c, hc, v, hv_li, by rw [hv_eq, hf_sum]⟩
  · intro t _ hne
    have h0 : (e.exteriorPower k).repr f t = 0 := by by_contra hnz; exact hne (hsub t hnz)
    simp [h0]
  · intro hnot; exact (hnot (Finset.mem_univ t₀)).elim

/-- For any nonzero $f \in \bigwedge^k V$, $\dim_F V_f = k$ iff $f$ is completely decomposable. -/
theorem finrank_annihilatorSubspace_eq_iff_isDecomposable {k : ℕ} {f : ⋀[F]^k V}
    (hf : f ≠ 0) : Module.finrank F (annihilatorSubspace f) = k ↔ IsDecomposable f := by
  refine ⟨fun hdim ↦ ?_, fun hdec ↦ hdec.finrank_annihilatorSubspace⟩
  obtain ⟨c, hc, v, hv, rfl⟩ := exists_smul_ιMulti_of_finrank_annihilatorSubspace_eq hf hdim
  exact (isDecomposable_ιMulti_of_linearIndependent hv).smul hc

/-- For $k = \dim_F V$, every nonzero element of $\bigwedge^k V$ is completely decomposable. -/
theorem isDecomposable_of_eq_finrank {k : ℕ} (hdim : k = Module.finrank F V)
    {f : ⋀[F]^k V} (hf : f ≠ 0) : IsDecomposable f := by
  let b : Module.Basis (Fin k) F V := Module.finBasisOfFinrankEq F V hdim.symm
  obtain ⟨c, rfl⟩ := b.exists_smul_ιMulti_eq f
  exact (isDecomposable_ιMulti_of_linearIndependent b.linearIndependent).smul
    (fun hc0 ↦ hf (by simp [hc0]))

/-- For $k + 1 = \dim_F V$, every nonzero element of $\bigwedge^k V$ is completely decomposable. -/
theorem isDecomposable_of_succ_eq_finrank {k : ℕ}
    (hdim : k + 1 = Module.finrank F V) {f : ⋀[F]^k V} (hf : f ≠ 0) : IsDecomposable f := by
  rw [← finrank_annihilatorSubspace_eq_iff_isDecomposable hf]
  have hle : Module.finrank F (annihilatorSubspace f) ≤ k := finrank_annihilatorSubspace_le hf
  have hrn := LinearMap.finrank_range_add_finrank_ker (wedgeVec f)
  have hrange : Module.finrank F (LinearMap.range (wedgeVec f)) ≤ 1 := by
    have h1 := Submodule.finrank_le (LinearMap.range (wedgeVec f))
    rwa [exteriorPower.finrank_eq, ← hdim, Nat.choose_self] at h1
  rw [← annihilatorSubspace_def] at hrn; omega

/-- If a nonzero $f \in \bigwedge^k V$ satisfies $\dim_F V_f = k$, then any basis
$w_1, \dots, w_k$ of $V_f$ expresses $f$ as a nonzero scalar multiple of
$w_1 \wedge \dots \wedge w_k$. -/
theorem exists_smul_ιMulti_of_basis_annihilatorSubspace {k : ℕ} {f : ⋀[F]^k V} (hf : f ≠ 0)
    (hdim : Module.finrank F (annihilatorSubspace f) = k)
    (w : Module.Basis (Fin k) F (annihilatorSubspace f)) :
    ∃ c : F, c ≠ 0 ∧ c • exteriorPower.ιMulti F k (fun i ↦ (w i : V)) = f := by
  obtain ⟨c', hc', v, hv, hfv⟩ := exists_smul_ιMulti_of_finrank_annihilatorSubspace_eq hf hdim
  have hv_span : Submodule.span F (Set.range v) = annihilatorSubspace f := by
    rw [← hfv, annihilatorSubspace_smul_of_ne_zero hc', annihilatorSubspace_ιMulti hv]
  let bV : Module.Basis (Fin k) F (annihilatorSubspace f) :=
    (Module.Basis.span hv).map (LinearEquiv.ofEq _ _ hv_span)
  have hbV_apply : ∀ i : Fin k, (bV i : V) = v i := fun i ↦ by
    simp [bV, Module.Basis.span_apply]
  have hmul : (bV.toMatrix w * w.toMatrix bV).det = (1 : Matrix (Fin k) (Fin k) F).det := by
    rw [Module.Basis.toMatrix_mul_toMatrix_flip]
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  have hdet : bV.det w ≠ 0 := by
    rw [bV.det_apply]
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hw_eq : exteriorPower.ιMulti F k (fun i ↦ (w i : V)) =
      bV.det w • exteriorPower.ιMulti F k v := by
    have h1 : (fun i : Fin k ↦ (w i : V)) = (annihilatorSubspace f).subtype ∘ w := rfl
    have h2 : (annihilatorSubspace f).subtype ∘ bV = v := by
      ext i; exact hbV_apply i
    rw [h1, ← exteriorPower.map_apply_ιMulti, bV.exteriorPower_ιMulti_eq_det_smul w,
      map_smul, exteriorPower.map_apply_ιMulti, h2]
  refine ⟨c' * (bV.det w)⁻¹, mul_ne_zero hc' (inv_ne_zero hdet), ?_⟩
  rw [hw_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hdet, mul_one, hfv]

end FiniteDimensionalAnnihilator

end Papers.arxiv_2609_04916
