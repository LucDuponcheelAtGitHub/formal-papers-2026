module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Manuilov, "On ideals in the
   semilattice of coarse equivalence classes of metrics", arXiv:2606.27816v2,
   https://arxiv.org/abs/2606.27816v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27816.CoarseIdeals

import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Generalized Uniform Roe Algebras for Semilattice Ideals and Counterexamples

Formalization of Section 5 ("Uniform Roe algebras for ideals",
`corona-metrics.tex`, lines 440–482) and the exact Section 1
(line 136) / Section 5 (line 479) counterexamples of Vladimir Manuilov, *On ideals in the
semilattice of coarse equivalence classes of metrics* (`arXiv:2606.27816v2`), in Lean with standard
axioms:

1. **Generalized uniform Roe $C^*$-algebra `idealUniformRoe`**: $C^*_u(X, F)$ defined as the
   norm-topological closure of $\bigvee_{\alpha \in F} C^*_u(X, \alpha)$ inside
   `L2Space X →L[ℂ] L2Space X`, with its `CStarAlgebra` structure, values on `principal α`, `⊥`,
   and `⊤`, directed union closure formula for nonempty `F`, and the $C^*$-algebraic direct-limit
   universal property (`existsUnique_starAlgHom_idealUniformRoe`).
2. **Least upper bound characterization**: if $C^*_u(X, F) = C^*_u(X, \alpha)$ then $\alpha$ is
   the least upper bound of $F$ (`isLUB_of_idealUniformRoe_eq`).
3. **Comparison with $C^*_u(X, \Phi(F))$**: for nonempty ideals `F`,
   `algUniformRoe X (coarseSpaceOfIdeal F)` is the directed union of
   `algUniformRoe X α.toCoarseSpace` and `idealUniformRoe X F = uniformRoe X (coarseSpaceOfIdeal F)`
   (`idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal`), while on any nontrivial type `X`, the empty
   ideal `⊥` separates `idealUniformRoe X ⊥ = ⊥` from `uniformRoe X (coarseSpaceOfIdeal ⊥)`
   (`idealUniformRoe_bot_ne_uniformRoe_coarseSpaceOfIdeal_bot`).
4. **Proper-metric ideal and Hilbert-Schmidt tail counterexamples**: properness is closed under
   binary metric join (`isProperMetric_sup`), yielding the ideal `properIdeal X`. On `ℕ`,
   `coarseSpaceOfIdeal (properIdeal ℕ)` is strictly smaller than `⊤` and non-metrizable
   (`not_exists_metric_toCoarseSpace_eq_coarseSpaceOfIdeal_properIdeal_nat`), yet every bounded
   operator on `ℓ²(ℕ)` is norm-approximated by finite-slice truncations supported in proper
   graph metrics (`idealUniformRoe_properIdeal_nat_eq_top`), refuting both the converse direction
   of line 136 (`exists_nonempty_ideals_idealUniformRoe_eq_and_coarseSpaceOfIdeal_ne`) and the
   non-metrizable injectivity claim on line 479
   (`exists_not_metrizable_coarseSpace_uniformRoe_eq_metric`).

## Main declarations

- `CoarseSpace.idealUniformRoe`, `CoarseSpace.idealUniformRoe_def`,
  `CoarseSpace.coe_idealUniformRoe`, `CoarseSpace.isClosed_idealUniformRoe`,
  `CoarseSpace.instIsClosedIdealUniformRoe`, `CoarseSpace.instCStarAlgebraIdealUniformRoe`,
  `CoarseSpace.idealUniformRoe_mono`, `CoarseSpace.uniformRoe_le_idealUniformRoe_of_mem`,
  `CoarseSpace.idealUniformRoe_principal`, `CoarseSpace.idealUniformRoe_bot`,
  `CoarseSpace.idealUniformRoe_top`, `CoarseSpace.coe_idealUniformRoe_of_nonempty`,
  `CoarseSpace.existsUnique_starAlgHom_idealUniformRoe`.
- `CoarseSpace.isLUB_of_idealUniformRoe_eq`.
- `CoarseSpace.coe_algUniformRoe_coarseSpaceOfIdeal_of_nonempty`,
  `CoarseSpace.idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal`,
  `CoarseSpace.idealUniformRoe_bot_ne_uniformRoe_coarseSpaceOfIdeal_bot`,
  `CoarseSpace.idealUniformRoe_eq_of_coarseSpaceOfIdeal_eq`.
- `CoarseSpace.isProperMetric_sup`, `CoarseSpace.properIdeal`, `CoarseSpace.mem_properIdeal_iff`,
  `CoarseSpace.nonempty_properIdeal_of_countable`,
  `CoarseSpace.coarseSpaceOfIdeal_properIdeal_ne_top_nat`,
  `CoarseSpace.not_exists_metric_toCoarseSpace_eq_coarseSpaceOfIdeal_properIdeal_nat`,
  `CoarseSpace.idealUniformRoe_properIdeal_nat_eq_top`,
  `CoarseSpace.exists_nonempty_ideals_idealUniformRoe_eq_and_coarseSpaceOfIdeal_ne`,
  `CoarseSpace.exists_not_metrizable_coarseSpace_uniformRoe_eq_metric`.

## Source correspondence

- `corona-metrics.tex`, Section 5, lines 442–445 (direct-limit
  generalized uniform Roe $C^*$-algebra $C^*_u(X, F)$ and $C^*_u(X, F_\alpha) = C^*_u(X, \alpha)$):
  `CoarseSpace.idealUniformRoe`, `CoarseSpace.idealUniformRoe_principal`,
  `CoarseSpace.existsUnique_starAlgHom_idealUniformRoe`.
- Lines 446–458 (Proposition 5.1): `CoarseSpace.isLUB_of_idealUniformRoe_eq`.
- Lines 465–476 (Proposition 5.2) and line 136 (forward direction):
  `CoarseSpace.coe_algUniformRoe_coarseSpaceOfIdeal_of_nonempty`,
  `CoarseSpace.idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal`,
  `CoarseSpace.idealUniformRoe_eq_of_coarseSpaceOfIdeal_eq`, and the empty-ideal separation
  `CoarseSpace.idealUniformRoe_bot_ne_uniformRoe_coarseSpaceOfIdeal_bot`.
- Lines 136 (converse direction) and 479 (non-metrizable Roe non-equality):
  `CoarseSpace.isProperMetric_sup`, `CoarseSpace.properIdeal`,
  `CoarseSpace.idealUniformRoe_properIdeal_nat_eq_top`,
  `CoarseSpace.not_exists_metric_toCoarseSpace_eq_coarseSpaceOfIdeal_properIdeal_nat`,
  `CoarseSpace.exists_nonempty_ideals_idealUniformRoe_eq_and_coarseSpaceOfIdeal_ne`,
  `CoarseSpace.exists_not_metrizable_coarseSpace_uniformRoe_eq_metric`.

## Formalization notes

- In `corona-metrics.tex` (Section 5, lines 465–476, and Section 1, line 136, `arXiv:2606.27816v2`),
  Proposition 5.2 states $C^*_u(X, F) = C^*_u(X, \Phi(F))$ for every ideal $F \in I(M(X))$,
  writing $\Phi(F) = \bigcup_{\alpha \in F} \mathcal{E}_\alpha$ in its proof. For the empty ideal
  $F = \perp$ on any nontrivial type `X`, `idealUniformRoe X ⊥ = ⊥` (scalar multiples of the
  identity), whereas `coarseSpaceOfIdeal ⊥ = ⊥` and `uniformRoe X ⊥` contains non-scalar bounded
  diagonal operators (`idealUniformRoe_bot_ne_uniformRoe_coarseSpaceOfIdeal_bot`). Requiring `F` to
  be nonempty repairs both Proposition 5.2 (`idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal`) and
  the forward implication of line 136 (`idealUniformRoe_eq_of_coarseSpaceOfIdeal_eq`).
- In `corona-metrics.tex` (Section 1, line 136, and Section 5, line 479, `arXiv:2606.27816v2`),
  line 136 asserts that $C^*_u(X, F_1) = C^*_u(X, F_2)$ implies $\Phi(F_1) = \Phi(F_2)$, and
  line 479 asserts that for non-metrizable $\mathcal{E}$, $C^*_u(X, \mathcal{E})$ does not equal
  $C^*_u(X, d)$ for any metric $d \in \mathcal{M}(X)$. On `ℕ`, the nonempty ideal `properIdeal ℕ`
  of proper metric classes satisfies `coarseSpaceOfIdeal (properIdeal ℕ) ≠ ⊤` and is not induced
  by any uniformly discrete metric
  (`not_exists_metric_toCoarseSpace_eq_coarseSpaceOfIdeal_properIdeal_nat`), yet
  `idealUniformRoe ℕ (properIdeal ℕ) = ⊤` (`idealUniformRoe_properIdeal_nat_eq_top`), yielding
  counterexamples to both statements
  (`exists_nonempty_ideals_idealUniformRoe_eq_and_coarseSpaceOfIdeal_ne`,
  `exists_not_metrizable_coarseSpace_uniformRoe_eq_metric`).
-/

public section

open Filter Function Set CoarseSpace
open scoped SetRel NNReal ENNReal

namespace Papers.arxiv_2606_27816

namespace CoarseSpace

/-! ### 1. Generalized uniform Roe $C^*$-algebra `idealUniformRoe` -/

section IdealUniformRoe

/-- The **generalized uniform Roe $C^*$-algebra** $C^*_u(X, F)$ of a semilattice ideal
`F : Order.SemilatticeIdeal (CoarseMetricClass X)`, defined as the norm-topological closure of the
join of the uniform Roe algebras `uniformRoe X α.toCoarseSpace` for `α ∈ F`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def idealUniformRoe (X : Type*)
    (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    StarSubalgebra ℂ (L2Space X →L[ℂ] L2Space X) :=
  (⨆ α ∈ (F : Set (CoarseMetricClass X)), uniformRoe X α.toCoarseSpace).topologicalClosure

/-- Definitional unfolding of `idealUniformRoe`. -/
theorem idealUniformRoe_def (X : Type*) (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    idealUniformRoe X F =
      (⨆ α ∈ (F : Set (CoarseMetricClass X)), uniformRoe X α.toCoarseSpace).topologicalClosure :=
  rfl

/-- Carrier set of `idealUniformRoe X F` as the norm closure of the directed join subalgebra. -/
theorem coe_idealUniformRoe (X : Type*) (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    (idealUniformRoe X F : Set (L2Space X →L[ℂ] L2Space X)) =
      closure ((⨆ α ∈ (F : Set (CoarseMetricClass X)),
        uniformRoe X α.toCoarseSpace : StarSubalgebra ℂ (L2Space X →L[ℂ] L2Space X)) :
          Set (L2Space X →L[ℂ] L2Space X)) :=
  StarSubalgebra.topologicalClosure_coe _

/-- The carrier of `idealUniformRoe X F` is norm-closed in `L2Space X →L[ℂ] L2Space X`. -/
theorem isClosed_idealUniformRoe (X : Type*) (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    IsClosed (idealUniformRoe X F : Set (L2Space X →L[ℂ] L2Space X)) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- Typeclass instance registering that `(idealUniformRoe X F : Set _)` is norm-closed. -/
instance instIsClosedIdealUniformRoe (X : Type*)
    (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    IsClosed (idealUniformRoe X F : Set (L2Space X →L[ℂ] L2Space X)) :=
  isClosed_idealUniformRoe X F

/-- Canonical complex $C^*$-algebra structure on `idealUniformRoe X F`. -/
@[nolint defsWithUnderscore]
noncomputable instance instCStarAlgebraIdealUniformRoe (X : Type*)
    (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    CStarAlgebra (idealUniformRoe X F) :=
  StarSubalgebra.cstarAlgebra (idealUniformRoe X F) (h_closed := isClosed_idealUniformRoe X F)

/-- Monotonicity of `idealUniformRoe` with respect to inclusion of semilattice ideals. -/
@[mono, gcongr] theorem idealUniformRoe_mono {X : Type*} :
    Monotone (idealUniformRoe X) := fun _ _ hFG ↦ by
  rw [idealUniformRoe_def, idealUniformRoe_def]
  exact StarSubalgebra.topologicalClosure_mono
    (iSup₂_le fun α hα ↦ le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace)
      (hFG hα))

/-- Every constituent uniform Roe algebra `uniformRoe X α.toCoarseSpace` for `α ∈ F` is contained
in `idealUniformRoe X F`. -/
theorem uniformRoe_le_idealUniformRoe_of_mem {X : Type*}
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)} {α : CoarseMetricClass X} (hα : α ∈ F) :
    uniformRoe X α.toCoarseSpace ≤ idealUniformRoe X F := by
  rw [idealUniformRoe_def]
  exact (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα).trans
    (StarSubalgebra.le_topologicalClosure _)

@[simp] theorem idealUniformRoe_principal (X : Type*) (α : CoarseMetricClass X) :
    idealUniformRoe X (Order.SemilatticeIdeal.principal α) = uniformRoe X α.toCoarseSpace := by
  refine le_antisymm ?_ (uniformRoe_le_idealUniformRoe_of_mem
    (Order.SemilatticeIdeal.mem_principal_self α))
  rw [idealUniformRoe_def]
  refine StarSubalgebra.topologicalClosure_minimal (iSup₂_le fun β hβ ↦ ?_)
    (isClosed_uniformRoe X α.toCoarseSpace)
  exact uniformRoe_mono (CoarseMetricClass.toCoarseSpace_le_iff.mpr
    (Order.SemilatticeIdeal.mem_principal.mp hβ))

private lemma isClosed_bot_starSubalgebra (X : Type*) :
    IsClosed ((⊥ : StarSubalgebra ℂ (L2Space X →L[ℂ] L2Space X)) :
      Set (L2Space X →L[ℂ] L2Space X)) := by
  rw [StarSubalgebra.coe_bot]
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have hisom : Isometry (algebraMap ℂ (L2Space X →L[ℂ] L2Space X)) := by
      refine AddMonoidHomClass.isometry_of_norm _ fun c ↦ le_antisymm ?_ ?_
      · rw [Algebra.algebraMap_eq_smul_one]
        exact (norm_smul_le c (1 : L2Space X →L[ℂ] L2Space X)).trans
          (mul_le_of_le_one_right (norm_nonneg c) ContinuousLinearMap.norm_id_le)
      · calc
          ‖c‖ = ‖matrixEntry (algebraMap ℂ (L2Space X →L[ℂ] L2Space X) c) x₀ x₀‖ := by
            rw [Algebra.algebraMap_eq_smul_one, matrixEntry_smul, matrixEntry_one_self, mul_one]
          _ ≤ ‖algebraMap ℂ (L2Space X →L[ℂ] L2Space X) c‖ := norm_matrixEntry_le _ _ _
    exact hisom.isClosedEmbedding.isClosed_range
  · rw [not_nonempty_iff] at hne
    have hsub : Subsingleton (L2Space X →L[ℂ] L2Space X) :=
      ⟨fun S T ↦ ext_matrixEntry fun x _ ↦ (hne.false x).elim⟩
    have huniv : Set.range (algebraMap ℂ (L2Space X →L[ℂ] L2Space X)) = Set.univ :=
      eq_univ_of_forall fun T ↦ ⟨0, Subsingleton.elim _ T⟩
    rw [huniv]
    exact isClosed_univ

@[simp] theorem idealUniformRoe_bot (X : Type*) :
    idealUniformRoe X ⊥ = ⊥ := by
  rw [idealUniformRoe_def]
  have hsup : (⨆ α ∈ ((⊥ : Order.SemilatticeIdeal (CoarseMetricClass X)) :
      Set (CoarseMetricClass X)), uniformRoe X α.toCoarseSpace) = ⊥ := by
    simp [Order.SemilatticeIdeal.coe_bot]
  rw [hsup]
  exact le_antisymm
    (StarSubalgebra.topologicalClosure_minimal le_rfl (isClosed_bot_starSubalgebra X))
    (StarSubalgebra.le_topologicalClosure _)

@[simp] theorem idealUniformRoe_top (X : Type*) :
    idealUniformRoe X ⊤ = ⊤ := by
  refine top_unique ?_
  have hle : uniformRoe X (⊤ : CoarseMetricClass X).toCoarseSpace ≤ idealUniformRoe X ⊤ :=
    uniformRoe_le_idealUniformRoe_of_mem
      (Order.SemilatticeIdeal.mem_top (⊤ : CoarseMetricClass X))
  rwa [CoarseMetricClass.toCoarseSpace_top, uniformRoe_top] at hle

private lemma biSup_uniformRoe_eq_iSup {X : Type*}
    (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    (⨆ α ∈ (F : Set (CoarseMetricClass X)), uniformRoe X α.toCoarseSpace) =
      ⨆ α : (F : Set (CoarseMetricClass X)), uniformRoe X α.1.toCoarseSpace :=
  iSup_subtype'

private lemma coe_biSup_uniformRoe_of_nonempty {X : Type*}
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)}
    (hF : (F : Set (CoarseMetricClass X)).Nonempty) :
    ((⨆ α ∈ (F : Set (CoarseMetricClass X)),
      uniformRoe X α.toCoarseSpace : StarSubalgebra ℂ (L2Space X →L[ℂ] L2Space X)) :
        Set (L2Space X →L[ℂ] L2Space X)) =
      ⋃ α ∈ (F : Set (CoarseMetricClass X)),
        (uniformRoe X α.toCoarseSpace : Set (L2Space X →L[ℂ] L2Space X)) := by
  have : Nonempty (F : Set (CoarseMetricClass X)) := hF.to_subtype
  have hdir : Directed (· ≤ ·)
      (fun α : (F : Set (CoarseMetricClass X)) ↦ uniformRoe X α.1.toCoarseSpace) := by
    intro α β
    exact ⟨⟨α.1 ⊔ β.1, F.sup_mem α.2 β.2⟩,
      uniformRoe_mono (CoarseMetricClass.toCoarseSpace_le_iff.mpr le_sup_left),
      uniformRoe_mono (CoarseMetricClass.toCoarseSpace_le_iff.mpr le_sup_right)⟩
  rw [biSup_uniformRoe_eq_iSup, StarSubalgebra.coe_iSup_of_directed hdir, Set.iUnion_coe_set]

/-- For any nonempty ideal `F`, the underlying set of `idealUniformRoe X F` is the norm closure of
the directed union `⋃ α ∈ F, uniformRoe X α.toCoarseSpace`. -/
theorem coe_idealUniformRoe_of_nonempty {X : Type*}
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)}
    (hF : (F : Set (CoarseMetricClass X)).Nonempty) :
    (idealUniformRoe X F : Set (L2Space X →L[ℂ] L2Space X)) =
      closure (⋃ α ∈ (F : Set (CoarseMetricClass X)),
        (uniformRoe X α.toCoarseSpace : Set (L2Space X →L[ℂ] L2Space X))) := by
  rw [coe_idealUniformRoe, coe_biSup_uniformRoe_of_nonempty hF]

private lemma mem_biSup_uniformRoe_iff {X : Type*}
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)}
    (hF : (F : Set (CoarseMetricClass X)).Nonempty) {T : L2Space X →L[ℂ] L2Space X} :
    T ∈ (⨆ α ∈ (F : Set (CoarseMetricClass X)), uniformRoe X α.toCoarseSpace) ↔
      ∃ α ∈ F, T ∈ uniformRoe X α.toCoarseSpace := by
  rw [← SetLike.mem_coe, coe_biSup_uniformRoe_of_nonempty hF]
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]

private noncomputable def directLimitUnionHom {X B : Type*} [CStarAlgebra B]
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)}
    (hF : (F : Set (CoarseMetricClass X)).Nonempty)
    (φ : ∀ α ∈ F, uniformRoe X α.toCoarseSpace →⋆ₐ[ℂ] B)
    (hcompat : ∀ (α : CoarseMetricClass X) (hα : α ∈ F) (β : CoarseMetricClass X) (hβ : β ∈ F)
      (hab : α ≤ β) (T : uniformRoe X α.toCoarseSpace),
      φ β hβ (StarSubalgebra.inclusion
        (uniformRoe_mono (CoarseMetricClass.toCoarseSpace_le_iff.mpr hab)) T) = φ α hα T) :
    ((⨆ α ∈ (F : Set (CoarseMetricClass X)),
      uniformRoe X α.toCoarseSpace : StarSubalgebra ℂ (L2Space X →L[ℂ] L2Space X)) →⋆ₐ[ℂ] B) := by
  classical
  let U : StarSubalgebra ℂ (L2Space X →L[ℂ] L2Space X) :=
    ⨆ α ∈ (F : Set (CoarseMetricClass X)), uniformRoe X α.toCoarseSpace
  have hU_mem : ∀ x : U, ∃ α ∈ F, (x : L2Space X →L[ℂ] L2Space X) ∈ uniformRoe X α.toCoarseSpace :=
    fun x ↦ (mem_biSup_uniformRoe_iff hF).mp x.2
  have hcompat_pair : ∀ {α : CoarseMetricClass X} (hα : α ∈ F) {β : CoarseMetricClass X}
      (hβ : β ∈ F) {T : L2Space X →L[ℂ] L2Space X} (hTα : T ∈ uniformRoe X α.toCoarseSpace)
      (hTβ : T ∈ uniformRoe X β.toCoarseSpace),
      φ α hα ⟨T, hTα⟩ = φ β hβ ⟨T, hTβ⟩ := by
    intro α hα β hβ T hTα hTβ
    have hγ := F.sup_mem hα hβ
    have h1 := hcompat α hα (α ⊔ β) hγ le_sup_left ⟨T, hTα⟩
    have h2 := hcompat β hβ (α ⊔ β) hγ le_sup_right ⟨T, hTβ⟩
    exact h1.symm.trans h2
  let ψ₀Fun : U → B := fun x ↦
    let h := hU_mem x
    φ h.choose h.choose_spec.1 ⟨x.1, h.choose_spec.2⟩
  have hψ₀_eq : ∀ (α : CoarseMetricClass X) (hα : α ∈ F) (T : uniformRoe X α.toCoarseSpace),
      ψ₀Fun (StarSubalgebra.inclusion
        (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα) T) =
        φ α hα T := by
    intro α hα T
    dsimp only [ψ₀Fun]
    have h := hU_mem (StarSubalgebra.inclusion
      (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα) T)
    exact hcompat_pair h.choose_spec.1 hα h.choose_spec.2 T.2
  have hjoint : ∀ (x y : U), ∃ γ ∈ F,
      x.1 ∈ uniformRoe X γ.toCoarseSpace ∧ y.1 ∈ uniformRoe X γ.toCoarseSpace := fun x y ↦ by
    obtain ⟨α, hα, hxα⟩ := hU_mem x
    obtain ⟨β, hβ, hyβ⟩ := hU_mem y
    exact ⟨α ⊔ β, F.sup_mem hα hβ,
      uniformRoe_mono (CoarseMetricClass.toCoarseSpace_le_iff.mpr le_sup_left) hxα,
      uniformRoe_mono (CoarseMetricClass.toCoarseSpace_le_iff.mpr le_sup_right) hyβ⟩
  let α₀ := hF.choose
  have hα₀ : α₀ ∈ F := hF.choose_spec
  exact
    { toFun := ψ₀Fun
      map_one' := by
        have h1 : (1 : U) = StarSubalgebra.inclusion
            (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα₀) 1 := rfl
        rw [h1, hψ₀_eq α₀ hα₀ 1, map_one]
      map_mul' := fun x y ↦ by
        obtain ⟨γ, hγ, hxγ, hyγ⟩ := hjoint x y
        have hxy : x * y = StarSubalgebra.inclusion
            (le_biSup (fun δ : CoarseMetricClass X ↦ uniformRoe X δ.toCoarseSpace) hγ)
            (⟨x.1, hxγ⟩ * ⟨y.1, hyγ⟩) := rfl
        have hx' : x = StarSubalgebra.inclusion
            (le_biSup (fun δ : CoarseMetricClass X ↦ uniformRoe X δ.toCoarseSpace) hγ)
            ⟨x.1, hxγ⟩ := rfl
        have hy' : y = StarSubalgebra.inclusion
            (le_biSup (fun δ : CoarseMetricClass X ↦ uniformRoe X δ.toCoarseSpace) hγ)
            ⟨y.1, hyγ⟩ := rfl
        rw [hxy, hψ₀_eq γ hγ, map_mul]
        conv_rhs => rw [hx', hy', hψ₀_eq γ hγ, hψ₀_eq γ hγ]
      map_zero' := by
        have h0 : (0 : U) = StarSubalgebra.inclusion
            (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα₀) 0 := rfl
        rw [h0, hψ₀_eq α₀ hα₀ 0, map_zero]
      map_add' := fun x y ↦ by
        obtain ⟨γ, hγ, hxγ, hyγ⟩ := hjoint x y
        have hxy : x + y = StarSubalgebra.inclusion
            (le_biSup (fun δ : CoarseMetricClass X ↦ uniformRoe X δ.toCoarseSpace) hγ)
            (⟨x.1, hxγ⟩ + ⟨y.1, hyγ⟩) := rfl
        have hx' : x = StarSubalgebra.inclusion
            (le_biSup (fun δ : CoarseMetricClass X ↦ uniformRoe X δ.toCoarseSpace) hγ)
            ⟨x.1, hxγ⟩ := rfl
        have hy' : y = StarSubalgebra.inclusion
            (le_biSup (fun δ : CoarseMetricClass X ↦ uniformRoe X δ.toCoarseSpace) hγ)
            ⟨y.1, hyγ⟩ := rfl
        rw [hxy, hψ₀_eq γ hγ, map_add]
        conv_rhs => rw [hx', hy', hψ₀_eq γ hγ, hψ₀_eq γ hγ]
      commutes' := fun r ↦ by
        have hr : algebraMap ℂ U r = StarSubalgebra.inclusion
            (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα₀)
            (algebraMap ℂ (uniformRoe X α₀.toCoarseSpace) r) := rfl
        rw [hr, hψ₀_eq α₀ hα₀, AlgHomClass.commutes]
      map_star' := fun x ↦ by
        obtain ⟨α, hα, hxα⟩ := hU_mem x
        have hxs : star x = StarSubalgebra.inclusion
            (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα)
            (star ⟨x.1, hxα⟩) := rfl
        have hx' : x = StarSubalgebra.inclusion
            (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα)
            ⟨x.1, hxα⟩ := rfl
        rw [hxs, hψ₀_eq α hα, map_star]
        conv_rhs => rw [hx', hψ₀_eq α hα] }

private lemma directLimitUnionHom_inclusion {X B : Type*} [CStarAlgebra B]
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)}
    (hF : (F : Set (CoarseMetricClass X)).Nonempty)
    (φ : ∀ α ∈ F, uniformRoe X α.toCoarseSpace →⋆ₐ[ℂ] B)
    (hcompat : ∀ (α : CoarseMetricClass X) (hα : α ∈ F) (β : CoarseMetricClass X) (hβ : β ∈ F)
      (hab : α ≤ β) (T : uniformRoe X α.toCoarseSpace),
      φ β hβ (StarSubalgebra.inclusion
        (uniformRoe_mono (CoarseMetricClass.toCoarseSpace_le_iff.mpr hab)) T) = φ α hα T)
    (α : CoarseMetricClass X) (hα : α ∈ F) (T : uniformRoe X α.toCoarseSpace) :
    directLimitUnionHom hF φ hcompat (StarSubalgebra.inclusion
      (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα) T) =
      φ α hα T := by
  classical
  dsimp only [directLimitUnionHom, StarAlgHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  have hmem := (mem_biSup_uniformRoe_iff hF).mp (StarSubalgebra.inclusion
    (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα) T).2
  have hγ := F.sup_mem hmem.choose_spec.1 hα
  have h1 := hcompat hmem.choose hmem.choose_spec.1 (hmem.choose ⊔ α) hγ le_sup_left
    ⟨T.1, hmem.choose_spec.2⟩
  have h2 := hcompat α hα (hmem.choose ⊔ α) hγ le_sup_right T
  exact h1.symm.trans h2

/-- Universal property of `idealUniformRoe X F` as the $C^*$-algebraic direct limit of the
uniform Roe algebras `uniformRoe X α.toCoarseSpace` for `α ∈ F` when `F` is nonempty. -/
theorem existsUnique_starAlgHom_idealUniformRoe {X B : Type*} [CStarAlgebra B]
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)}
    (hF : (F : Set (CoarseMetricClass X)).Nonempty)
    (φ : ∀ α ∈ F, uniformRoe X α.toCoarseSpace →⋆ₐ[ℂ] B)
    (hcompat : ∀ (α : CoarseMetricClass X) (hα : α ∈ F) (β : CoarseMetricClass X) (hβ : β ∈ F)
      (hab : α ≤ β) (T : uniformRoe X α.toCoarseSpace),
      φ β hβ (StarSubalgebra.inclusion
        (uniformRoe_mono (CoarseMetricClass.toCoarseSpace_le_iff.mpr hab)) T) = φ α hα T) :
    ∃! Ψ : idealUniformRoe X F →⋆ₐ[ℂ] B,
      ∀ (α : CoarseMetricClass X) (hα : α ∈ F) (T : uniformRoe X α.toCoarseSpace),
        Ψ (StarSubalgebra.inclusion (uniformRoe_le_idealUniformRoe_of_mem hα) T) = φ α hα T := by
  let U : StarSubalgebra ℂ (L2Space X →L[ℂ] L2Space X) :=
    ⨆ α ∈ (F : Set (CoarseMetricClass X)), uniformRoe X α.toCoarseSpace
  let ψ₀ : U →⋆ₐ[ℂ] B := directLimitUnionHom hF φ hcompat
  have hψ₀_eq : ∀ (α : CoarseMetricClass X) (hα : α ∈ F) (T : uniformRoe X α.toCoarseSpace),
      ψ₀ (StarSubalgebra.inclusion
        (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα) T) =
        φ α hα T :=
    directLimitUnionHom_inclusion hF φ hcompat
  have hψ₀_lip : LipschitzWith 1 ψ₀ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    obtain ⟨α, hα, hxyα⟩ := (mem_biSup_uniformRoe_iff hF).mp (x - y).2
    have hxy_eq : x - y = StarSubalgebra.inclusion
        (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα)
        ⟨(x - y).1, hxyα⟩ := rfl
    rw [hxy_eq, hψ₀_eq α hα]
    exact (NonUnitalStarAlgHom.norm_apply_le (φ α hα) ⟨(x - y).1, hxyα⟩).trans le_rfl
  let ι : U → idealUniformRoe X F :=
    StarSubalgebra.inclusion (StarSubalgebra.le_topologicalClosure U)
  have hι_unif : IsUniformInducing ι := by
    rw [← (isUniformInducing_val
      (idealUniformRoe X F : Set (L2Space X →L[ℂ] L2Space X))).of_comp_iff]
    exact isUniformInducing_val (U : Set (L2Space X →L[ℂ] L2Space X))
  have hι_dense : DenseRange ι := by
    change DenseRange (Set.inclusion (StarSubalgebra.le_topologicalClosure U))
    rw [denseRange_inclusion_iff (StarSubalgebra.le_topologicalClosure U)]
    exact subset_rfl
  let de : IsDenseInducing ι := hι_unif.isDenseInducing hι_dense
  let ΨFun : idealUniformRoe X F → B := de.extend ψ₀
  have hΨ_cont : Continuous ΨFun :=
    (uniformContinuous_uniformly_extend hι_unif hι_dense hψ₀_lip.uniformContinuous).continuous
  have hΨ_coe : ∀ x : U, ΨFun (ι x) = ψ₀ x :=
    fun x ↦ uniformly_extend_of_ind hι_unif hι_dense hψ₀_lip.uniformContinuous x
  let Ψ : idealUniformRoe X F →⋆ₐ[ℂ] B :=
    { toFun := ΨFun
      map_one' := by
        have h1 : (1 : idealUniformRoe X F) = ι 1 := rfl
        rw [h1, hΨ_coe, map_one]
      map_mul' := fun x y ↦ by
        refine congrFun (Continuous.ext_on hι_dense
          (hΨ_cont.comp (continuous_id.mul continuous_const))
          ((hΨ_cont.comp continuous_id).mul continuous_const) ?_) x
        rintro _ ⟨u, rfl⟩
        refine congrFun (Continuous.ext_on hι_dense
          (hΨ_cont.comp (continuous_const.mul continuous_id))
          (continuous_const.mul (hΨ_cont.comp continuous_id)) ?_) y
        rintro _ ⟨v, rfl⟩
        have huv : ι u * ι v = ι (u * v) := rfl
        change ΨFun (ι u * ι v) = ΨFun (ι u) * ΨFun (ι v)
        rw [huv, hΨ_coe, hΨ_coe, hΨ_coe, map_mul]
      map_zero' := by
        have h0 : (0 : idealUniformRoe X F) = ι 0 := rfl
        rw [h0, hΨ_coe, map_zero]
      map_add' := fun x y ↦ by
        refine congrFun (Continuous.ext_on hι_dense
          (hΨ_cont.comp (continuous_id.add continuous_const))
          ((hΨ_cont.comp continuous_id).add continuous_const) ?_) x
        rintro _ ⟨u, rfl⟩
        refine congrFun (Continuous.ext_on hι_dense
          (hΨ_cont.comp (continuous_const.add continuous_id))
          (continuous_const.add (hΨ_cont.comp continuous_id)) ?_) y
        rintro _ ⟨v, rfl⟩
        have huv : ι u + ι v = ι (u + v) := rfl
        change ΨFun (ι u + ι v) = ΨFun (ι u) + ΨFun (ι v)
        rw [huv, hΨ_coe, hΨ_coe, hΨ_coe, map_add]
      commutes' := fun r ↦ by
        have hr : algebraMap ℂ (idealUniformRoe X F) r = ι (algebraMap ℂ U r) := rfl
        rw [hr, hΨ_coe, AlgHomClass.commutes]
      map_star' := fun x ↦ by
        refine congrFun (Continuous.ext_on hι_dense (hΨ_cont.comp continuous_star)
          (continuous_star.comp hΨ_cont) ?_) x
        rintro _ ⟨u, rfl⟩
        have hs : star (ι u) = ι (star u) := rfl
        change ΨFun (star (ι u)) = star (ΨFun (ι u))
        rw [hs, hΨ_coe, hΨ_coe, map_star] }
  refine ⟨Ψ, fun α hα T ↦ ?_, fun Ψ' hΨ' ↦ ?_⟩
  · have hinc : StarSubalgebra.inclusion (uniformRoe_le_idealUniformRoe_of_mem hα) T =
        ι (StarSubalgebra.inclusion
          (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα) T) := rfl
    rw [hinc]
    change ΨFun (ι _) = φ α hα T
    rw [hΨ_coe]
    exact hψ₀_eq α hα T
  · have hΨ'_cont : Continuous Ψ' :=
      AddMonoidHomClass.continuous_of_bound Ψ' 1 fun a ↦ by
        simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le Ψ' a
    refine StarAlgHom.ext fun x ↦ congrFun (Continuous.ext_on hι_dense hΨ'_cont hΨ_cont ?_) x
    rintro _ ⟨u, rfl⟩
    obtain ⟨α, hα, huα⟩ := (mem_biSup_uniformRoe_iff hF).mp u.2
    have hu_eq : u = StarSubalgebra.inclusion
        (le_biSup (fun β : CoarseMetricClass X ↦ uniformRoe X β.toCoarseSpace) hα) ⟨u.1, huα⟩ :=
      rfl
    have hinc1 : ι u =
        StarSubalgebra.inclusion (uniformRoe_le_idealUniformRoe_of_mem hα) ⟨u.1, huα⟩ := rfl
    change Ψ' (ι u) = ΨFun (ι u)
    conv_lhs => rw [hinc1, hΨ' α hα ⟨u.1, huα⟩]
    conv_rhs => rw [hΨ_coe, hu_eq, hψ₀_eq α hα ⟨u.1, huα⟩]

end IdealUniformRoe

/-! ### 2. Least upper bound characterization -/

section LeastUpperBound

private lemma uniformRoe_toCoarseSpace_le_iff {X : Type*} {α β : CoarseMetricClass X} :
    uniformRoe X α.toCoarseSpace ≤ uniformRoe X β.toCoarseSpace ↔ α ≤ β := by
  induction α using Quotient.ind with
  | _ a =>
    induction β using Quotient.ind with
    | _ b =>
      rw [CoarseMetricClass.toCoarseSpace_mk, CoarseMetricClass.toCoarseSpace_mk,
        ← CoarseMetricClass.toCoarseSpace_le_iff, CoarseMetricClass.toCoarseSpace_mk,
        CoarseMetricClass.toCoarseSpace_mk]
      exact @uniformRoe_ofPseudoMetricSpace_le_iff X
        a.toMetricSpace.toPseudoMetricSpace b.toMetricSpace.toPseudoMetricSpace

private lemma uniformRoe_toCoarseSpace_lt_iff {X : Type*} {α β : CoarseMetricClass X} :
    uniformRoe X α.toCoarseSpace < uniformRoe X β.toCoarseSpace ↔ α < β := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, uniformRoe_toCoarseSpace_le_iff,
    uniformRoe_toCoarseSpace_le_iff]

/-- If `idealUniformRoe X F = uniformRoe X α.toCoarseSpace`, then `α` is the least upper bound
of `F` in `CoarseMetricClass X`. -/
theorem isLUB_of_idealUniformRoe_eq {X : Type*}
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)} {α : CoarseMetricClass X}
    (h : idealUniformRoe X F = uniformRoe X α.toCoarseSpace) :
    IsLUB (F : Set (CoarseMetricClass X)) α := by
  have hupper : α ∈ upperBounds (F : Set (CoarseMetricClass X)) := by
    intro β hβ
    rw [← uniformRoe_toCoarseSpace_le_iff, ← h]
    exact uniformRoe_le_idealUniformRoe_of_mem hβ
  refine ⟨hupper, fun γ' hγ' ↦ ?_⟩
  by_contra hnot
  let γ : CoarseMetricClass X := α ⊓ γ'
  have hγ_lt : γ < α := lt_of_le_not_ge inf_le_left fun hle ↦ hnot (hle.trans inf_le_right)
  have hγ_upper : ∀ β ∈ F, β ≤ γ := fun β hβ ↦ le_inf (hupper hβ) (hγ' hβ)
  have hle_ideal : idealUniformRoe X F ≤ uniformRoe X γ.toCoarseSpace := by
    rw [idealUniformRoe_def]
    refine StarSubalgebra.topologicalClosure_minimal (iSup₂_le fun β hβ ↦ ?_)
      (isClosed_uniformRoe X γ.toCoarseSpace)
    exact uniformRoe_mono (CoarseMetricClass.toCoarseSpace_le_iff.mpr (hγ_upper β hβ))
  rw [h] at hle_ideal
  exact (uniformRoe_toCoarseSpace_lt_iff.mpr hγ_lt).not_ge hle_ideal

end LeastUpperBound

/-! ### 3. Comparison with `uniformRoe X (coarseSpaceOfIdeal F)` and empty-ideal separation -/

section ComparisonWithCoarseSpaceOfIdeal

/-- For any nonempty ideal `F`, the algebraic uniform Roe algebra of `coarseSpaceOfIdeal F` equals
the union of the algebraic uniform Roe algebras of the metric classes in `F`. -/
theorem coe_algUniformRoe_coarseSpaceOfIdeal_of_nonempty {X : Type*}
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)}
    (hF : (F : Set (CoarseMetricClass X)).Nonempty) :
    (algUniformRoe X (coarseSpaceOfIdeal F) : Set (L2Space X →L[ℂ] L2Space X)) =
      ⋃ α ∈ (F : Set (CoarseMetricClass X)),
        (algUniformRoe X α.toCoarseSpace : Set (L2Space X →L[ℂ] L2Space X)) := by
  ext T
  simp only [SetLike.mem_coe, mem_algUniformRoe_iff, isControlled_coarseSpaceOfIdeal_of_nonempty hF,
    Set.mem_iUnion, exists_prop]

/-- For any nonempty ideal `F`, the generalized uniform Roe $C^*$-algebra `idealUniformRoe X F`
equals `uniformRoe X (coarseSpaceOfIdeal F)`. -/
theorem idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal {X : Type*}
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)}
    (hF : (F : Set (CoarseMetricClass X)).Nonempty) :
    idealUniformRoe X F = uniformRoe X (coarseSpaceOfIdeal F) := by
  refine le_antisymm ?_ ?_
  · rw [idealUniformRoe_def]
    refine StarSubalgebra.topologicalClosure_minimal (iSup₂_le fun α hα ↦ ?_)
      (isClosed_uniformRoe X (coarseSpaceOfIdeal F))
    refine uniformRoe_mono ?_
    rw [coarseSpaceOfIdeal_def]
    exact le_iSup₂ (f := fun (β : CoarseMetricClass X) _ ↦ β.toCoarseSpace) α hα
  · rw [uniformRoe_def]
    refine StarSubalgebra.topologicalClosure_minimal ?_ (isClosed_idealUniformRoe X F)
    intro T hT
    rw [← SetLike.mem_coe, coe_algUniformRoe_coarseSpaceOfIdeal_of_nonempty hF] at hT
    rcases Set.mem_iUnion₂.mp hT with ⟨α, hα, hTα⟩
    exact uniformRoe_le_idealUniformRoe_of_mem hα
      (algUniformRoe_le_uniformRoe X α.toCoarseSpace hTα)

/-- On any nontrivial type `X`, the empty ideal `⊥` violates $C^*_u(X, F) = C^*_u(X, \Phi(F))$:
`idealUniformRoe X ⊥ = ⊥`, whereas `uniformRoe X (coarseSpaceOfIdeal ⊥)` contains non-scalar
diagonal projections. -/
theorem idealUniformRoe_bot_ne_uniformRoe_coarseSpaceOfIdeal_bot {X : Type*} [Nontrivial X] :
    idealUniformRoe X ⊥ ≠
      uniformRoe X (coarseSpaceOfIdeal (⊥ : Order.SemilatticeIdeal (CoarseMetricClass X))) := by
  classical
  rw [idealUniformRoe_bot, coarseSpaceOfIdeal_bot]
  obtain ⟨x₀, y₀, hne⟩ := exists_pair_ne X
  let P : L2Space X →L[ℂ] L2Space X := (innerSL ℂ (deltaBasis x₀)).smulRight (deltaBasis x₀)
  have hP_entry : ∀ u v : X,
      matrixEntry P u v = if u = x₀ ∧ v = x₀ then (1 : ℂ) else 0 := fun u v ↦ by
    rw [matrixEntry_def]
    change inner ℂ (deltaBasis u)
      (inner ℂ (deltaBasis x₀) (deltaBasis v) • deltaBasis x₀) = _
    rw [inner_smul_right, inner_deltaBasis u x₀, inner_deltaBasis x₀ v]
    by_cases hu : u = x₀ <;> by_cases hv : v = x₀
    · simp [hu, hv]
    · simp [hu, hv, Ne.symm hv]
    · simp [hu]
    · simp [hu]
  have hP_mem : P ∈ uniformRoe X ⊥ := by
    refine algUniformRoe_le_uniformRoe X ⊥ ?_
    rw [mem_algUniformRoe_iff, isControlled_bot_iff]
    rintro ⟨u, v⟩ huv
    rw [mem_operatorSupport_iff, hP_entry] at huv
    by_cases h : u = x₀ ∧ v = x₀
    · exact h.1.trans h.2.symm
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at huv
  intro heq
  rw [← heq, StarSubalgebra.mem_bot] at hP_mem
  rcases hP_mem with ⟨c, hc⟩
  have h1 : c = 1 := by
    have hc1 := congrArg (fun T ↦ matrixEntry T x₀ x₀) hc
    rw [Algebra.algebraMap_eq_smul_one, matrixEntry_smul, matrixEntry_one_self, mul_one,
      hP_entry] at hc1
    simpa using hc1
  have h0 : c = 0 := by
    have hc0 := congrArg (fun T ↦ matrixEntry T y₀ y₀) hc
    rw [Algebra.algebraMap_eq_smul_one, matrixEntry_smul, matrixEntry_one_self, mul_one,
      hP_entry] at hc0
    simpa [hne.symm] using hc0
  exact one_ne_zero (h1.symm.trans h0)

/-- Nonempty ideals inducing the same coarse structure have the same generalized uniform Roe
$C^*$-algebra. -/
theorem idealUniformRoe_eq_of_coarseSpaceOfIdeal_eq {X : Type*}
    {F G : Order.SemilatticeIdeal (CoarseMetricClass X)}
    (hF : (F : Set (CoarseMetricClass X)).Nonempty)
    (hG : (G : Set (CoarseMetricClass X)).Nonempty)
    (h : coarseSpaceOfIdeal F = coarseSpaceOfIdeal G) :
    idealUniformRoe X F = idealUniformRoe X G := by
  rw [idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal hF,
    idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal hG, h]

end ComparisonWithCoarseSpaceOfIdeal

/-! ### 4. Proper-metric ideal and Hilbert-Schmidt tail counterexamples -/

section ProperIdealAndCounterexamples

private lemma chainWeight_nonneg' {X : Type*} {w : X → X → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (x y : X) (l : List X) : 0 ≤ chainWeight w x l y := by
  induction l generalizing x with
  | nil => exact hw x y
  | cons z l ih => exact add_nonneg (hw x z) (ih z)

private lemma chainWeight_append' {X : Type*} (w : X → X → ℝ) (x z y : X) (l₁ l₂ : List X) :
    chainWeight w x (l₁ ++ z :: l₂) y = chainWeight w x l₁ z + chainWeight w z l₂ y := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons u l₁ ih => simp only [List.cons_append, chainWeight_cons, ih, add_assoc]

private lemma chainWeight_reverse' {X : Type*} (w : X → X → ℝ) (hw : ∀ u v, w u v = w v u)
    (x y : X) (l : List X) : chainWeight w x l.reverse y = chainWeight w y l x := by
  induction l generalizing y with
  | nil => simp [hw]
  | cons z l ih =>
    rw [List.reverse_cons, chainWeight_append', chainWeight_nil, ih, hw z y, add_comm,
      chainWeight_cons]

private lemma chainWeight_sep' {X : Type*} {w : X → X → ℝ} {r : ℝ} (hw0 : ∀ u v, 0 ≤ w u v)
    (hwsep : ∀ u v, u ≠ v → r ≤ w u v) {x y : X} (hxy : x ≠ y) (l : List X) :
    r ≤ chainWeight w x l y := by
  induction l generalizing x with
  | nil => exact hwsep x y hxy
  | cons z l ih =>
    classical by_cases hxz : x = z
    · subst hxz; exact (ih hxy).trans (le_add_of_nonneg_left (hw0 x x))
    · exact (hwsep x z hxz).trans (le_add_of_nonneg_right (chainWeight_nonneg' hw0 z y l))

private lemma isProperMetric_of_dist_eq_sInf_chainWeight {X : Type*}
    (d : UniformlyDiscreteMetric X) (w : X → X → ℝ) {r : ℝ} (hr : 0 < r)
    (hw0 : ∀ u v, 0 ≤ w u v) (hwsep : ∀ u v, u ≠ v → r ≤ w u v)
    (hwprop : ∀ (x₀ : X) (M : ℝ), {y : X | w x₀ y ≤ M}.Finite)
    (hdist : ∀ x y : X, d.dist x y = sInf {s : ℝ | ∃ l : List X, s = chainWeight w x l y}) :
    IsProperMetric d := by
  intro x₀ R
  let M : ℝ := max R 0 + 1
  let step : Set X → Set X := fun S ↦ S ∪ ⋃ u ∈ S, {v : X | w u v ≤ M}
  have hsub_step : ∀ S : Set X, S ⊆ step S := fun S ↦ Set.subset_union_left
  have hstep_iter_mono : ∀ {S : Set X} {k m : ℕ}, k ≤ m → step^[k] S ⊆ step^[m] S := by
    intro S k m hkm
    induction m with
    | zero =>
      obtain rfl : k = 0 := Nat.le_zero.mp hkm
      exact Subset.rfl
    | succ m ih =>
      rcases Nat.le_succ_iff.mp hkm with hkm' | rfl
      · exact (ih hkm').trans (by rw [Function.iterate_succ_apply']; exact hsub_step _)
      · exact Subset.rfl
  have hstep_finite : ∀ {S : Set X}, S.Finite → (step S).Finite := fun hS ↦
    hS.union (hS.biUnion fun u _ ↦ hwprop u M)
  have hiter_finite : ∀ n : ℕ, (step^[n] {x₀}).Finite := fun n ↦ by
    induction n with
    | zero => exact Set.finite_singleton x₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hstep_finite ih
  have hchain : ∀ (l : List X) (x y : X) (S : Set X),
      x ∈ S → chainWeight w x l y ≤ M →
      y ∈ step^[⌊chainWeight w x l y / r⌋₊] S := by
    intro l
    induction l with
    | nil =>
      intro x y S hx hM
      rw [chainWeight_nil] at hM ⊢
      by_cases hxy : x = y
      · subst hxy
        exact hstep_iter_mono (Nat.zero_le _) hx
      · have hrw : r ≤ w x y := hwsep x y hxy
        have hfloor : 1 ≤ ⌊w x y / r⌋₊ :=
          Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_div hr).mpr hrw)
        have hy_step : y ∈ step S := Or.inr (Set.mem_biUnion hx hM)
        exact hstep_iter_mono hfloor (by simpa only [Function.iterate_one] using hy_step)
    | cons z l ih =>
      intro x y S hx hM
      have hcons : chainWeight w x (z :: l) y = w x z + chainWeight w z l y := rfl
      have hw_nn : 0 ≤ w x z := hw0 x z
      have hl_nn : 0 ≤ chainWeight w z l y := chainWeight_nonneg' hw0 z y l
      have hxzM : w x z ≤ M := by linarith
      have hlM : chainWeight w z l y ≤ M := by linarith
      by_cases hxz : x = z
      · subst hxz
        have hy := ih x y S hx hlM
        have hle : ⌊chainWeight w x l y / r⌋₊ ≤ ⌊chainWeight w x (x :: l) y / r⌋₊ :=
          Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hr.le)
        exact hstep_iter_mono hle hy
      · have hz_step : z ∈ step S := Or.inr (Set.mem_biUnion hx hxzM)
        have hy := ih z y (step S) hz_step hlM
        rw [← Function.iterate_succ_apply step _ S] at hy
        have hdiv_le : chainWeight w z l y / r + 1 ≤ chainWeight w x (z :: l) y / r := by
          calc
            chainWeight w z l y / r + 1
              = chainWeight w z l y / r + r / r := by rw [div_self hr.ne']
            _ ≤ chainWeight w z l y / r + w x z / r := by
                gcongr
                exact hwsep x z hxz
            _ = chainWeight w x (z :: l) y / r := by
                rw [hcons, add_comm (w x z), add_div]
        have hfloor : ⌊chainWeight w z l y / r⌋₊ + 1 ≤ ⌊chainWeight w x (z :: l) y / r⌋₊ := by
          rw [← Nat.floor_add_one (div_nonneg hl_nn hr.le)]
          exact Nat.floor_mono hdiv_le
        exact hstep_iter_mono hfloor hy
  refine (hiter_finite ⌊M / r⌋₊).subset fun y hy ↦ ?_
  have hlt : d.dist x₀ y < M := lt_of_le_of_lt hy (by linarith [le_max_left R 0])
  rw [hdist] at hlt
  have hne : {s : ℝ | ∃ l : List X, s = chainWeight w x₀ l y}.Nonempty := ⟨_, ⟨[], rfl⟩⟩
  have hbdd : BddBelow {s : ℝ | ∃ l : List X, s = chainWeight w x₀ l y} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact chainWeight_nonneg' hw0 x₀ y l
  obtain ⟨s, ⟨l, rfl⟩, hls⟩ := (csInf_lt_iff hbdd hne).mp hlt
  have hy_in := hchain l x₀ y {x₀} rfl hls.le
  have hN : ⌊chainWeight w x₀ l y / r⌋₊ ≤ ⌊M / r⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right hls.le hr.le)
  exact hstep_iter_mono hN hy_in

/-- The join `a ⊔ b` of two proper uniformly discrete metrics is proper. -/
theorem isProperMetric_sup {X : Type*} {a b : UniformlyDiscreteMetric X}
    (ha : IsProperMetric a) (hb : IsProperMetric b) : IsProperMetric (a ⊔ b) := by
  obtain ⟨ra, hra, hsepa⟩ := a.exists_sep
  obtain ⟨rb, hrb, hsepb⟩ := b.exists_sep
  let w : X → X → ℝ := fun u v ↦ min (a.dist u v) (b.dist u v)
  refine isProperMetric_of_dist_eq_sInf_chainWeight (a ⊔ b) w (lt_min hra hrb)
    (fun u v ↦ le_min (a.dist_nonneg u v) (b.dist_nonneg u v))
    (fun u v huv ↦ le_min ((min_le_left _ _).trans (hsepa u v huv))
      ((min_le_right _ _).trans (hsepb u v huv)))
    (fun x₀ M ↦ by
      have heq : {y : X | w x₀ y ≤ M} =
          {y : X | a.dist x₀ y ≤ M} ∪ {y : X | b.dist x₀ y ≤ M} := by
        ext y
        simp [w, min_le_iff]
      rw [heq]
      exact (ha x₀ M).union (hb x₀ M))
    (fun x y ↦ by rw [UniformlyDiscreteMetric.sup_dist, supDist_def])

variable (X) in
/-- The semilattice ideal of coarse equivalence classes of proper uniformly discrete metrics on
`X`. -/
@[expose, nolint defsWithUnderscore]
def properIdeal : Order.SemilatticeIdeal (CoarseMetricClass X) where
  carrier := {α : CoarseMetricClass X |
    ∃ a : UniformlyDiscreteMetric X, (⟦a⟧ : CoarseMetricClass X) = α ∧ IsProperMetric a}
  lower' := by
    rintro α β hβα ⟨a, rfl, ha⟩
    obtain ⟨b, rfl⟩ := Quotient.exists_rep β
    refine ⟨b, rfl, fun x₀ R ↦ ?_⟩
    obtain ⟨φ, hmono, _, _, hbd⟩ := mk_le_mk_iff.mp hβα
    refine (ha x₀ (φ (max R 0))).subset fun y hy ↦ (hbd x₀ y).trans ?_
    exact hmono (b.dist_nonneg x₀ y) (le_max_right _ _) (hy.trans (le_max_left _ _))
  sup_mem' := by
    rintro α β ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a ⊔ b, rfl, isProperMetric_sup ha hb⟩

/-- Characterization of membership in `properIdeal X`. -/
theorem mem_properIdeal_iff {X : Type*} {α : CoarseMetricClass X} :
    α ∈ properIdeal X ↔
      ∃ a : UniformlyDiscreteMetric X, (⟦a⟧ : CoarseMetricClass X) = α ∧ IsProperMetric a :=
  Iff.rfl

/-- A quotient class `⟦a⟧` belongs to `properIdeal X` iff `a` is proper. -/
@[simp, grind =] theorem mem_properIdeal_mk_iff {X : Type*} {a : UniformlyDiscreteMetric X} :
    (⟦a⟧ : CoarseMetricClass X) ∈ properIdeal X ↔ IsProperMetric a := by
  refine ⟨fun ⟨b, hb, hprop⟩ ↦ ?_, fun ha ↦ ⟨a, rfl, ha⟩⟩
  exact hprop.of_coarselyEquiv (Quotient.exact hb)

/-- Whenever `X` is countable, `properIdeal X` is nonempty (witnessed by `expTwoMetric`). -/
theorem nonempty_properIdeal_of_countable {X : Type*} [Countable X] :
    (properIdeal X : Set (CoarseMetricClass X)).Nonempty := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
  exact ⟨⟦expTwoMetric ⟨f, hf⟩⟧,
    mem_properIdeal_mk_iff.mpr (isProperMetric_expTwoMetric ⟨f, hf⟩)⟩

/-- On `ℕ`, the coarse structure `coarseSpaceOfIdeal (properIdeal ℕ)` is strictly finer than
`⊤`. -/
theorem coarseSpaceOfIdeal_properIdeal_ne_top_nat :
    coarseSpaceOfIdeal (properIdeal ℕ) ≠ (⊤ : CoarseSpace ℕ) := by
  intro heq
  have hctrl : @IsControlled ℕ (coarseSpaceOfIdeal (properIdeal ℕ)) Set.univ := by
    rw [heq]
    exact isControlled_top _
  obtain ⟨α, hα, hα_ctrl⟩ :=
    (isControlled_coarseSpaceOfIdeal_of_nonempty nonempty_properIdeal_of_countable).mp hctrl
  obtain ⟨a, rfl, ha_prop⟩ := mem_properIdeal_iff.mp hα
  rw [CoarseMetricClass.toCoarseSpace_mk, a.isControlled_toCoarseSpace_iff] at hα_ctrl
  rcases hα_ctrl with ⟨R, _, hR⟩
  have huniv : {y : ℕ | a.dist 0 y ≤ R} = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ hR (0, y) (Set.mem_univ _)
  exact Set.infinite_univ (huniv ▸ ha_prop 0 R)

private lemma exists_nat_tail_sum_lt {f : ℕ → ℝ} {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, ∑' k : ℕ, f (k + M) < η :=
  ((tendsto_order.mp (tendsto_sum_nat_add f)).2 η hη).exists

private lemma finset_sum_ite_ge_le_tsum {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n)
    (hg_sum : Summable g) (M : ℕ) (t : Finset ℕ) :
    ∑ j ∈ t, (if M ≤ j then g j else 0) ≤ ∑' k : ℕ, g (k + M) := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun j : ℕ ↦ j - M) (t.filter (M ≤ ·)) := by
    intro a ha b hb hab
    dsimp only at hab
    have haM : M ≤ a := (Finset.mem_filter.mp ha).2
    have hbM : M ≤ b := (Finset.mem_filter.mp hb).2
    omega
  have hsum_eq : ∑ j ∈ t.filter (M ≤ ·), g j =
      ∑ k ∈ (t.filter (M ≤ ·)).image (· - M), g (k + M) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjM : M ≤ j := (Finset.mem_filter.mp hj).2
    rw [Nat.sub_add_cancel hjM]
  rw [hsum_eq]
  exact ((summable_nat_add_iff M).mpr hg_sum).sum_le_tsum _ fun k _ ↦ hg_nn (k + M)

private noncomputable def properNatGraphMetric (F : SetRel ℕ ℕ)
    (hF_symm : ∀ i j, (i, j) ∈ F → (j, i) ∈ F) (hF_fin : ∀ i : ℕ, {j : ℕ | (i, j) ∈ F}.Finite) :
    {d : UniformlyDiscreteMetric ℕ // IsProperMetric d ∧ @IsControlled ℕ d.toCoarseSpace F} := by
  classical
  let w : ℕ → ℕ → ℝ := fun i j ↦
    if i = j then 0 else if (i, j) ∈ F then 1 else |(2 : ℝ) ^ i - (2 : ℝ) ^ j|
  have hw_self : ∀ i, w i i = 0 := fun i ↦ by simp [w]
  have hw_comm : ∀ i j, w i j = w j i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [w]
    · have hF_iff : (i, j) ∈ F ↔ (j, i) ∈ F := ⟨hF_symm i j, hF_symm j i⟩
      simp only [w, hij, Ne.symm hij, ↓reduceIte, hF_iff, abs_sub_comm]
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ by
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
    · exact abs_nonneg _
  have hw_sep : ∀ i j, i ≠ j → 1 ≤ w i j := fun i j hij ↦ by
    dsimp only [w]
    simp only [hij, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · have hne : (2 : ℤ) ^ i ≠ (2 : ℤ) ^ j := fun h ↦
        hij (Nat.pow_right_injective (a := 2) (by norm_num) (by exact_mod_cast h))
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  let rawDist : ℕ → ℕ → ℝ := fun i j ↦ sInf {s : ℝ | ∃ l : List ℕ, s = chainWeight w i l j}
  have hne : ∀ i j, {s : ℝ | ∃ l : List ℕ, s = chainWeight w i l j}.Nonempty :=
    fun i j ↦ ⟨_, ⟨[], rfl⟩⟩
  have hbdd : ∀ i j, BddBelow {s : ℝ | ∃ l : List ℕ, s = chainWeight w i l j} := fun i j ↦
    ⟨0, by rintro _ ⟨l, rfl⟩; exact chainWeight_nonneg' hw_nn i j l⟩
  let d : UniformlyDiscreteMetric ℕ :=
    { dist := rawDist
      dist_self := fun i ↦ le_antisymm
        ((csInf_le (hbdd i i) ⟨[], rfl⟩).trans (by simp [hw_self]))
        (le_csInf (hne i i) fun _ ⟨l, hl⟩ ↦ hl ▸ chainWeight_nonneg' hw_nn i i l)
      dist_comm := fun i j ↦ by
        dsimp only [rawDist]
        congr 1
        ext s
        constructor <;> rintro ⟨l, rfl⟩ <;>
          exact ⟨l.reverse, (chainWeight_reverse' w hw_comm _ _ l).symm⟩
      dist_triangle := fun x y z ↦ by
        have h1 : ∀ s₂ ∈ {s : ℝ | ∃ l : List ℕ, s = chainWeight w y l z},
            rawDist x z - s₂ ≤ rawDist x y := by
          rintro s₂ ⟨l₂, rfl⟩
          refine le_csInf (hne x y) ?_
          rintro s₁ ⟨l₁, rfl⟩
          have hle := csInf_le (hbdd x z) ⟨l₁ ++ y :: l₂, rfl⟩
          change rawDist x z ≤ chainWeight w x (l₁ ++ y :: l₂) z at hle
          rw [chainWeight_append'] at hle
          linarith
        have h2 : rawDist x z - rawDist x y ≤ rawDist y z :=
          le_csInf (hne y z) fun s₂ hs₂ ↦ by linarith [h1 s₂ hs₂]
        linarith
      exists_sep := ⟨1, zero_lt_one, fun i j hij ↦
        le_csInf (hne i j) fun _ ⟨l, hl⟩ ↦ hl ▸ chainWeight_sep' hw_nn hw_sep hij l⟩ }
  have hd_prop : IsProperMetric d := by
    refine isProperMetric_of_dist_eq_sInf_chainWeight d w zero_lt_one hw_nn hw_sep
      (fun i₀ M ↦ ?_) (fun _ _ ↦ rfl)
    refine (((Set.finite_singleton i₀).union (hF_fin i₀)).union
      (isProperMetric_expTwoMetric (Function.Embedding.refl ℕ) i₀ M)).subset fun j hj ↦ ?_
    change w i₀ j ≤ M at hj
    by_cases heq : i₀ = j
    · exact Or.inl (Or.inl heq.symm)
    · by_cases hF : (i₀, j) ∈ F
      · exact Or.inl (Or.inr hF)
      · refine Or.inr ?_
        dsimp only [w] at hj
        simp only [heq, hF, ↓reduceIte] at hj
        simpa [expTwoMetric_dist] using hj
  have hd_ctrl : @IsControlled ℕ d.toCoarseSpace F := by
    refine d.isControlled_toCoarseSpace_iff.mpr ⟨1, zero_le_one, fun ⟨i, j⟩ hij ↦ ?_⟩
    have hle_w : d.dist i j ≤ w i j := (csInf_le (hbdd i j) ⟨[], rfl⟩).trans (by simp)
    refine hle_w.trans ?_
    dsimp only [w]
    by_cases heq : i = j
    · simp [heq]
    · simp [heq, hij]
  exact ⟨d, hd_prop, hd_ctrl⟩

private lemma tail_finset_sum_le (T : L2Space ℕ →L[ℂ] L2Space ℕ) {M₁ M₂ : ℕ → ℕ}
    {δ C : ℝ} (hδ : 0 < δ) (hC : 4 * δ = C)
    (hrow_sum : ∀ i : ℕ, Summable fun j : ℕ ↦ ‖matrixEntry T i j‖ ^ 2)
    (hcol_sum : ∀ j : ℕ, Summable fun i : ℕ ↦ ‖matrixEntry T i j‖ ^ 2)
    (hM₁ : ∀ i : ℕ, ∑' k : ℕ, ‖matrixEntry T i (k + M₁ i)‖ ^ 2 < δ * (1 / 2 : ℝ) ^ i)
    (hM₂ : ∀ j : ℕ, ∑' k : ℕ, ‖matrixEntry T (k + M₂ j) j‖ ^ 2 < δ * (1 / 2 : ℝ) ^ j)
    (dEntry : ℕ → ℕ → ℂ)
    (hbound : ∀ i j : ℕ, ‖dEntry i j‖ ^ 2 ≤
      (if M₁ i ≤ j then ‖matrixEntry T i j‖ ^ 2 else 0) +
        (if M₂ j ≤ i then ‖matrixEntry T i j‖ ^ 2 else 0))
    (s t : Finset ℕ) :
    ∑ i ∈ s, ∑ j ∈ t, ‖dEntry i j‖ ^ 2 ≤ C := by
  have hgeom : Summable fun n : ℕ ↦ δ * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left δ
  have hgeom_val : ∑' n : ℕ, δ * (1 / 2 : ℝ) ^ n = 2 * δ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have h1 : ∑ i ∈ s, ∑ j ∈ t, (if M₁ i ≤ j then ‖matrixEntry T i j‖ ^ 2 else 0) ≤ 2 * δ := by
    calc
      ∑ i ∈ s, ∑ j ∈ t, (if M₁ i ≤ j then ‖matrixEntry T i j‖ ^ 2 else 0)
        ≤ ∑ i ∈ s, ∑' k : ℕ, ‖matrixEntry T i (k + M₁ i)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            finset_sum_ite_ge_le_tsum (fun _ ↦ sq_nonneg _) (hrow_sum i) (M₁ i) t
      _ ≤ ∑ i ∈ s, δ * (1 / 2 : ℝ) ^ i := Finset.sum_le_sum fun i _ ↦ (hM₁ i).le
      _ ≤ ∑' i : ℕ, δ * (1 / 2 : ℝ) ^ i := hgeom.sum_le_tsum s fun _ _ ↦ by positivity
      _ = 2 * δ := hgeom_val
  have h2 : ∑ j ∈ t, ∑ i ∈ s, (if M₂ j ≤ i then ‖matrixEntry T i j‖ ^ 2 else 0) ≤ 2 * δ := by
    calc
      ∑ j ∈ t, ∑ i ∈ s, (if M₂ j ≤ i then ‖matrixEntry T i j‖ ^ 2 else 0)
        ≤ ∑ j ∈ t, ∑' k : ℕ, ‖matrixEntry T (k + M₂ j) j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            finset_sum_ite_ge_le_tsum (fun _ ↦ sq_nonneg _) (hcol_sum j) (M₂ j) s
      _ ≤ ∑ j ∈ t, δ * (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j _ ↦ (hM₂ j).le
      _ ≤ ∑' j : ℕ, δ * (1 / 2 : ℝ) ^ j := hgeom.sum_le_tsum t fun _ _ ↦ by positivity
      _ = 2 * δ := hgeom_val
  calc
    ∑ i ∈ s, ∑ j ∈ t, ‖dEntry i j‖ ^ 2
      ≤ ∑ i ∈ s, ∑ j ∈ t,
          ((if M₁ i ≤ j then ‖matrixEntry T i j‖ ^ 2 else 0) +
            (if M₂ j ≤ i then ‖matrixEntry T i j‖ ^ 2 else 0)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hbound i j
    _ = (∑ i ∈ s, ∑ j ∈ t, (if M₁ i ≤ j then ‖matrixEntry T i j‖ ^ 2 else 0)) +
          (∑ j ∈ t, ∑ i ∈ s, (if M₂ j ≤ i then ‖matrixEntry T i j‖ ^ 2 else 0)) := by
        simp_rw [Finset.sum_add_distrib]
        conv_lhs => rhs; rw [Finset.sum_comm]
    _ ≤ 2 * δ + 2 * δ := add_le_add h1 h2
    _ = C := by linarith

private noncomputable def tailMatrixOp {dEntry : ℕ → ℕ → ℂ} {η : ℝ} (hη : 0 ≤ η)
    (hrow_mem : ∀ i : ℕ, Memℓp (dEntry i) 2)
    (hdouble : ∀ s t : Finset ℕ, ∑ i ∈ s, ∑ j ∈ t, ‖dEntry i j‖ ^ 2 ≤ η ^ 2) :
    {D : L2Space ℕ →L[ℂ] L2Space ℕ // ‖D‖ ≤ η ∧ ∀ i j : ℕ, matrixEntry D i j = dEntry i j} := by
  let row : ℕ → L2Space ℕ := fun i ↦ ⟨dEntry i, hrow_mem i⟩
  have hrow_norm_sq : ∀ i : ℕ, ‖row i‖ ^ 2 = ∑' j : ℕ, ‖dEntry i j‖ ^ 2 := fun i ↦ by
    have h := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) (row i)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hd_sq_summable : ∀ i : ℕ, Summable fun j : ℕ ↦ ‖dEntry i j‖ ^ 2 := fun i ↦ by
    have h := (hrow_mem i).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hrow_finset_sum : ∀ s : Finset ℕ, ∑ i ∈ s, ‖row i‖ ^ 2 ≤ η ^ 2 := fun s ↦ by
    simp_rw [hrow_norm_sq]
    rw [← Summable.tsum_finsetSum fun i _ ↦ hd_sq_summable i]
    refine Real.tsum_le_of_sum_le (fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun t ↦ ?_
    rw [Finset.sum_comm]
    exact hdouble s t
  have hhc : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]
    norm_num
  have htail_entry_summable : ∀ (f : L2Space ℕ) (i : ℕ), Summable fun j : ℕ ↦ dEntry i j * f j :=
    fun f i ↦ Summable.of_norm ((lp.summable_mul hhc (row i) f).congr fun j ↦ by simp [row])
  have htail_sum_le : ∀ (f : L2Space ℕ) (s : Finset ℕ),
      ∑ i ∈ s, ‖∑' j : ℕ, dEntry i j * f j‖ ^ (2 : ℝ≥0∞).toReal ≤
        (η * ‖f‖) ^ (2 : ℝ≥0∞).toReal := fun f s ↦ by
    have hterm : ∀ i : ℕ, ‖∑' j : ℕ, dEntry i j * f j‖ ^ 2 ≤ ‖row i‖ ^ 2 * ‖f‖ ^ 2 := fun i ↦ by
      have hmul : ‖∑' j : ℕ, dEntry i j * f j‖ ≤ ‖row i‖ * ‖f‖ :=
        (norm_tsum_le_tsum_norm ((lp.summable_mul hhc (row i) f).congr fun j ↦ by simp [row])).trans
          (by simpa [row] using lp.tsum_mul_le_mul_norm' hhc (row i) f)
      calc
        ‖∑' j : ℕ, dEntry i j * f j‖ ^ 2 ≤ (‖row i‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hmul 2
        _ = ‖row i‖ ^ 2 * ‖f‖ ^ 2 := by ring
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    calc
      ∑ i ∈ s, ‖∑' j : ℕ, dEntry i j * f j‖ ^ 2
        ≤ ∑ i ∈ s, ‖row i‖ ^ 2 * ‖f‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i ∈ s, ‖row i‖ ^ 2) * ‖f‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ η ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (hrow_finset_sum s) (sq_nonneg _)
      _ = (η * ‖f‖) ^ 2 := by ring
  let D : L2Space ℕ →L[ℂ] L2Space ℕ := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ ∑' j : ℕ, dEntry i j * f j, memℓp_gen' (htail_sum_le f)⟩
      map_add' := fun f g ↦ by
        ext i
        change (∑' j : ℕ, dEntry i j * (f j + g j)) =
          (∑' j : ℕ, dEntry i j * f j) + ∑' j : ℕ, dEntry i j * g j
        simp_rw [mul_add]
        exact (htail_entry_summable f i).tsum_add (htail_entry_summable g i)
      map_smul' := fun c f ↦ by
        ext i
        change (∑' j : ℕ, dEntry i j * (c * f j)) = c * ∑' j : ℕ, dEntry i j * f j
        simp_rw [mul_left_comm (dEntry i _)]
        exact tsum_mul_left }
    η
    (fun f ↦ lp.norm_le_of_forall_sum_le (by simp : 0 < (2 : ℝ≥0∞).toReal)
      (mul_nonneg hη (norm_nonneg f)) (htail_sum_le f))
  refine ⟨D, LinearMap.mkContinuous_norm_le _ hη _, fun i j ↦ ?_⟩
  rw [matrixEntry_eq_apply]
  change (∑' k : ℕ, dEntry i k * (deltaBasis j : ℕ → ℂ) k) = dEntry i j
  have hfun : (fun k : ℕ ↦ dEntry i k * (deltaBasis j : ℕ → ℂ) k) =
      fun k : ℕ ↦ if k = j then dEntry i j else 0 := by
    ext k
    rw [deltaBasis_apply]
    by_cases hkj : k = j
    · simp [hkj]
    · simp [hkj]
  rw [hfun, tsum_ite_eq]

private lemma exists_properMetric_approx_of_nat (T : L2Space ℕ →L[ℂ] L2Space ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (d : UniformlyDiscreteMetric ℕ) (A : L2Space ℕ →L[ℂ] L2Space ℕ),
      IsProperMetric d ∧ A ∈ algUniformRoe ℕ d.toCoarseSpace ∧ ‖T - A‖ < ε := by
  classical
  let δ : ℝ := (ε / 2) ^ 2 / 4
  have hδ : 0 < δ := by positivity
  have hrow_sum : ∀ i : ℕ, Summable fun j : ℕ ↦ ‖matrixEntry T i j‖ ^ 2 := fun i ↦ by
    have h := (lp.memℓp (T.adjoint (deltaBasis i))).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    refine h.congr fun j ↦ ?_
    have hj : matrixEntry T i j = starRingEnd ℂ ((T.adjoint (deltaBasis i) : ℕ → ℂ) j) := by
      rw [matrixEntry_def, ← ContinuousLinearMap.adjoint_inner_left, inner_deltaBasis_right]
    simp [hj]
  have hcol_sum : ∀ j : ℕ, Summable fun i : ℕ ↦ ‖matrixEntry T i j‖ ^ 2 := fun j ↦ by
    have h := (lp.memℓp (T (deltaBasis j))).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
    refine h.congr fun i ↦ ?_
    rw [matrixEntry_eq_apply]
    simp
  have hM₁_ex : ∀ i : ℕ, ∃ M : ℕ,
      ∑' k : ℕ, ‖matrixEntry T i (k + M)‖ ^ 2 < δ * (1 / 2 : ℝ) ^ i := fun i ↦
    exists_nat_tail_sum_lt (f := fun j ↦ ‖matrixEntry T i j‖ ^ 2)
      (mul_pos hδ (pow_pos (by norm_num) i))
  have hM₂_ex : ∀ j : ℕ, ∃ M : ℕ,
      ∑' k : ℕ, ‖matrixEntry T (k + M) j‖ ^ 2 < δ * (1 / 2 : ℝ) ^ j := fun j ↦
    exists_nat_tail_sum_lt (f := fun i ↦ ‖matrixEntry T i j‖ ^ 2)
      (mul_pos hδ (pow_pos (by norm_num) j))
  choose M₁ hM₁ using hM₁_ex
  choose M₂ hM₂ using hM₂_ex
  let K : ℕ → ℕ := fun n ↦ max (M₁ n) (M₂ n)
  let F : SetRel ℕ ℕ := {p : ℕ × ℕ | p.2 < K p.1 ∧ p.1 < K p.2}
  let dEntry : ℕ → ℕ → ℂ := fun i j ↦ if (i, j) ∈ F then 0 else matrixEntry T i j
  have hd_mem_row : ∀ i : ℕ, Memℓp (dEntry i) 2 := fun i ↦ by
    refine memℓp_gen' (C := ‖T.adjoint (deltaBasis i)‖ ^ (2 : ℝ≥0∞).toReal) fun s ↦ ?_
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (lp.sum_rpow_le_norm_rpow (by simp) _ s)
    gcongr
    have hj : ‖matrixEntry T i j‖ = ‖(T.adjoint (deltaBasis i) : ℕ → ℂ) j‖ := by
      rw [matrixEntry_def, ← ContinuousLinearMap.adjoint_inner_left, inner_deltaBasis_right,
        Complex.norm_conj]
    dsimp only [dEntry]
    split_ifs
    · simpa only [norm_zero] using norm_nonneg _
    · exact hj.le
  have hbound : ∀ i j : ℕ, ‖dEntry i j‖ ^ 2 ≤
      (if M₁ i ≤ j then ‖matrixEntry T i j‖ ^ 2 else 0) +
        (if M₂ j ≤ i then ‖matrixEntry T i j‖ ^ 2 else 0) := fun i j ↦ by
    dsimp only [dEntry]
    by_cases hF : (i, j) ∈ F
    · simp only [hF, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · simp only [hF, ↓reduceIte]
      have hnot : K i ≤ j ∨ K j ≤ i := by
        change ¬ (j < K i ∧ i < K j) at hF
        omega
      rcases hnot with hi | hj
      · have hi' : M₁ i ≤ j := (le_max_left _ _).trans hi
        simp only [hi', ↓reduceIte]
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · have hj' : M₂ j ≤ i := (le_max_right _ _).trans hj
        simp only [hj', ↓reduceIte]
        exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  have hdouble : ∀ s t : Finset ℕ, ∑ i ∈ s, ∑ j ∈ t, ‖dEntry i j‖ ^ 2 ≤ (ε / 2) ^ 2 :=
    tail_finset_sum_le T hδ (by dsimp only [δ]; ring) hrow_sum hcol_sum hM₁ hM₂ dEntry hbound
  obtain ⟨D, hD_norm, hD_entry⟩ := tailMatrixOp (half_pos hε).le hd_mem_row hdouble
  obtain ⟨d, hd_prop, hd_ctrl⟩ := properNatGraphMetric F
    (fun i j ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
    (fun i ↦ (Finset.range (K i)).finite_toSet.subset fun j ⟨hj, _⟩ ↦ Finset.mem_range.mpr hj)
  refine ⟨d, T - D, hd_prop, ?_, ?_⟩
  · rw [mem_algUniformRoe_iff]
    refine @IsControlled.mono ℕ d.toCoarseSpace _ _ hd_ctrl fun ⟨i, j⟩ hij ↦ ?_
    rw [mem_operatorSupport_iff, matrixEntry_sub, hD_entry] at hij
    by_contra hnot
    exact hij (sub_eq_zero.mpr (by simp [dEntry, hnot]))
  · rw [show T - (T - D) = D by abel]
    exact hD_norm.trans_lt (half_lt_self hε)

/-- On `ℕ`, the generalized uniform Roe $C^*$-algebra of `properIdeal ℕ` is all of
`L2Space ℕ →L[ℂ] L2Space ℕ`. -/
theorem idealUniformRoe_properIdeal_nat_eq_top :
    idealUniformRoe ℕ (properIdeal ℕ) = ⊤ := by
  refine StarSubalgebra.eq_top_iff.mpr fun T ↦ ?_
  rw [← SetLike.mem_coe, ← (isClosed_idealUniformRoe ℕ (properIdeal ℕ)).closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨d, A, hd_prop, hA_mem, hTA⟩ := exists_properMetric_approx_of_nat T hε
  refine ⟨A, ?_, by rwa [dist_eq_norm]⟩
  exact uniformRoe_le_idealUniformRoe_of_mem (mem_properIdeal_mk_iff.mpr hd_prop)
    (algUniformRoe_le_uniformRoe ℕ d.toCoarseSpace hA_mem)

/-- The coarse structure `coarseSpaceOfIdeal (properIdeal ℕ)` is not induced by any uniformly
discrete metric on `ℕ`. -/
theorem not_exists_metric_toCoarseSpace_eq_coarseSpaceOfIdeal_properIdeal_nat :
    ¬ ∃ d : UniformlyDiscreteMetric ℕ, d.toCoarseSpace = coarseSpaceOfIdeal (properIdeal ℕ) := by
  rintro ⟨d, hd⟩
  have hroe : uniformRoe ℕ d.toCoarseSpace =
      uniformRoe ℕ (discreteUnitMetric ℕ).toCoarseSpace := by
    rw [hd, ← idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal nonempty_properIdeal_of_countable,
      idealUniformRoe_properIdeal_nat_eq_top, toCoarseSpace_discreteUnitMetric, uniformRoe_top]
  have hcs := (@uniformRoe_ofPseudoMetricSpace_eq_iff ℕ
    d.toMetricSpace.toPseudoMetricSpace
    (discreteUnitMetric ℕ).toMetricSpace.toPseudoMetricSpace).mp hroe
  change d.toCoarseSpace = (discreteUnitMetric ℕ).toCoarseSpace at hcs
  rw [hd, toCoarseSpace_discreteUnitMetric] at hcs
  exact coarseSpaceOfIdeal_properIdeal_ne_top_nat hcs

/-- Counterexample to the converse implication of Section 1 (line 136): `properIdeal ℕ` and `⊤`
are nonempty ideals on `ℕ` with identical generalized uniform Roe algebras (`⊤`), yet distinct
coarse structures `coarseSpaceOfIdeal`. -/
theorem exists_nonempty_ideals_idealUniformRoe_eq_and_coarseSpaceOfIdeal_ne :
    ∃ F₁ F₂ : Order.SemilatticeIdeal (CoarseMetricClass ℕ),
      (F₁ : Set (CoarseMetricClass ℕ)).Nonempty ∧
      (F₂ : Set (CoarseMetricClass ℕ)).Nonempty ∧
      idealUniformRoe ℕ F₁ = idealUniformRoe ℕ F₂ ∧
      coarseSpaceOfIdeal F₁ ≠ coarseSpaceOfIdeal F₂ := by
  refine ⟨properIdeal ℕ, ⊤, nonempty_properIdeal_of_countable,
    ⟨⊤, Order.SemilatticeIdeal.mem_top _⟩,
    idealUniformRoe_properIdeal_nat_eq_top.trans (idealUniformRoe_top ℕ).symm, ?_⟩
  have htop : coarseSpaceOfIdeal (⊤ : Order.SemilatticeIdeal (CoarseMetricClass ℕ)) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← CoarseMetricClass.toCoarseSpace_top (X := ℕ), coarseSpaceOfIdeal_def]
    exact le_iSup₂ (f := fun (α : CoarseMetricClass ℕ) _ ↦ α.toCoarseSpace)
      (⊤ : CoarseMetricClass ℕ) (Order.SemilatticeIdeal.mem_top _)
  rw [htop]
  exact coarseSpaceOfIdeal_properIdeal_ne_top_nat

/-- Counterexample to Section 5 (line 479): `coarseSpaceOfIdeal (properIdeal ℕ)` is a
non-metrizable coarse structure whose uniform Roe $C^*$-algebra equals the uniform Roe
$C^*$-algebra of the discrete unit metric on `ℕ`. -/
theorem exists_not_metrizable_coarseSpace_uniformRoe_eq_metric :
    ∃ c : CoarseSpace ℕ,
      (¬ ∃ d : UniformlyDiscreteMetric ℕ, d.toCoarseSpace = c) ∧
      ∃ d : UniformlyDiscreteMetric ℕ, uniformRoe ℕ c = uniformRoe ℕ d.toCoarseSpace := by
  refine ⟨coarseSpaceOfIdeal (properIdeal ℕ),
    not_exists_metric_toCoarseSpace_eq_coarseSpaceOfIdeal_properIdeal_nat,
    discreteUnitMetric ℕ, ?_⟩
  rw [← idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal nonempty_properIdeal_of_countable,
    idealUniformRoe_properIdeal_nat_eq_top, toCoarseSpace_discreteUnitMetric, uniformRoe_top]

end ProperIdealAndCounterexamples

end CoarseSpace

end Papers.arxiv_2606_27816
