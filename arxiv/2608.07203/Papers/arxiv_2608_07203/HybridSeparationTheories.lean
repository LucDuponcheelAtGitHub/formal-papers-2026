module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Sansoni, Ranald Clouston,
   "Embedding Modal Logics into Logics of Bunched Implications", arXiv:2608.07203 (v1),
   https://arxiv.org/abs/2608.07203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07203.MultiUnitFrame

/-!
# Hybrid Separation Theories (Table 2), Observation 6.2, and Binder Extension

This module formalizes Section 6.1 Table 2 (`main_archive_version.tex` L882–929) and
Observation 6.2 (`main_archive_version.tex` L878–880) of Daniele Sansoni and Ranald Clouston,
"Embedding Modal Logics into Logics of Bunched Implications" (`arXiv:2608.07203v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Table 2 separation axioms & semantic frame conditions: `sepDiv`, `sepIndivUnit`,
  `sepIndivUnitNom`, `sepFunc`, `sepCancel`, `sepSingleUnit`, `sepDisjoint`, `sepCrossSplit`;
  `ResourceFrame.IsDivisible`, `ResourceFrame.IsIndivisibleUnits`, `ResourceFrame.IsFunctional`,
  `ResourceFrame.IsCancellative`, `MultiUnitResourceFrame.IsSingleUnit`, `ResourceFrame.IsDisjoint`,
  `ResourceFrame.IsCrossSplit`, together with all 7 frame-correspondence theorems.
- Observation 6.2 & binder extension: `obs_6_2_sepDiv`, `obs_6_2_sepIndivUnit`,
  `obs_6_2_sepIndivUnitNom`, `obs_6_2_sepFunc`, `obs_6_2_sepCancel`, `obs_6_2_sepDisjoint`,
  `hyBindToBBI`, `hyBindToModal`, `forces_hyBindToBBI_iff_satisfies_inducedS4Rel`,
  `obs_6_2_crossSplit_validOnFrame`.
- Unconditional `t`-embeddings for strict-rooted-preorder separation axioms:
  `hybrid_embedding_iff_sepDiv`, `hybrid_embedding_iff_sepIndivUnit`,
  `hybrid_embedding_iff_sepIndivUnitNom`.
- Counterexamples: `isDivisibleRaw_always`, `exists_isDivisibleRaw_not_sepDiv`,
  `not_hyBBIDerives_sepSingleUnit`, `not_hyS4_toModal_sepSingleUnit`,
  `not_hy_embedding_sepSingleUnit`.

## Source correspondence

- `main_archive_version.tex` (Section 6.1, Table 2, L882–929): formulas `sepDiv`,
  `sepIndivUnit`, `sepIndivUnitNom`, `sepFunc`, `sepCancel`, `sepSingleUnit`, `sepDisjoint`,
  `sepCrossSplit`, semantic predicates `ResourceFrame.IsDivisible`,
  `ResourceFrame.IsIndivisibleUnits`, `ResourceFrame.IsFunctional`, `ResourceFrame.IsCancellative`,
  `MultiUnitResourceFrame.IsSingleUnit`, `ResourceFrame.IsDisjoint`, `ResourceFrame.IsCrossSplit`,
  and correspondence theorems `validOnFrame_sep*_iff`, `validOnMultiUnitFrame_sepSingleUnit_iff`.
- `main_archive_version.tex` (Section 6.1, Observation 6.2, L878–880): `obs_6_2_sepDiv`,
  `obs_6_2_sepIndivUnit`, `obs_6_2_sepIndivUnitNom`, `obs_6_2_sepFunc`, `obs_6_2_sepCancel`,
  `obs_6_2_sepDisjoint`, `hyBindToBBI`, `hyBindToModal`,
  `forces_hyBindToBBI_iff_satisfies_inducedS4Rel`, and `obs_6_2_crossSplit_validOnFrame`.

## Formalization Notes

1. Table 2 `Divisibility` (`main_archive_version.tex` L896) prints
   $\forall w \notin E,\; \exists w_1, w_2.\; w \in w_1 \circ w_2$, omitting $w_1 \notin E \land
   w_2 \notin E$; the printed condition holds on every `ResourceFrame` (`isDivisibleRaw_always`),
   including `twoElemXorFrame` where $\neg I \to (\neg I * \neg I)$ fails
   (`exists_isDivisibleRaw_not_sepDiv`).
2. Table 2 `Cross-split` (`main_archive_version.tex` L917–918) prints `@a` and `@b` instead of
   `@_a` and `@_b`; formalized using `@_a` and `@_b`.
3. Observation 6.2 (`main_archive_version.tex` L878–880) claims all Table 2 separation axioms
   map into $\mathbf{S4}_{\mathcal{H}(@)}$ under $[-]'$. While this holds for `Divisibility`,
   `Indivisible Units`, `Functionality`, `Cancellativity`, `Disjointness`, and `Cross-split`, the
   `Single Unit` axiom $@_{l_1} I \land @_{l_2} I \to @_{l_1} l_2$ translates to $(@_{l_1} \top
   \land @_{l_2} \top) \to @_{l_1} l_2$, which is not derivable in `HyS4Derives`
   (`not_hyS4_toModal_sepSingleUnit`) and refutes Theorem 6.1's forward direction
   (`not_hy_embedding_sepSingleUnit`).
-/

public section

namespace Papers.arxiv_2608_07203

universe u v w

section Table2FormulasAndPredicates

/-- Divisibility axiom $\neg I \to (\neg I * \neg I)$. -/
@[expose, nolint defsWithUnderscore]
def sepDiv {K : Type u} {N : Type v} : HyBBIFormula K N :=
  HyBBIFormula.unitI.neg.imp (HyBBIFormula.unitI.neg.sepConj HyBBIFormula.unitI.neg)

/-- Definitional expansion of `sepDiv`. -/
lemma sepDiv_def {K : Type u} {N : Type v} :
    (sepDiv : HyBBIFormula K N) =
      HyBBIFormula.unitI.neg.imp (HyBBIFormula.unitI.neg.sepConj HyBBIFormula.unitI.neg) := rfl

/-- Indivisible Units general schema $(I \land (\alpha * \beta)) \to \alpha$. -/
@[expose, nolint defsWithUnderscore]
def sepIndivUnit {K : Type u} {N : Type v} (α β : HyBBIFormula K N) :
    HyBBIFormula K N :=
  (HyBBIFormula.unitI.and (α.sepConj β)).imp α

/-- Definitional expansion of `sepIndivUnit`. -/
lemma sepIndivUnit_def {K : Type u} {N : Type v} (α β : HyBBIFormula K N) :
    sepIndivUnit α β = (HyBBIFormula.unitI.and (α.sepConj β)).imp α := rfl

/-- Indivisible Units nominal schema $(I \land (l_1 * l_2)) \to l_1$. -/
@[expose, nolint defsWithUnderscore]
def sepIndivUnitNom {K : Type u} {N : Type v} (l₁ l₂ : N) : HyBBIFormula K N :=
  (HyBBIFormula.unitI.and ((HyBBIFormula.nom l₁).sepConj (.nom l₂))).imp (.nom l₁)

/-- Definitional expansion of `sepIndivUnitNom`. -/
lemma sepIndivUnitNom_def {K : Type u} {N : Type v} (l₁ l₂ : N) :
    (sepIndivUnitNom l₁ l₂ : HyBBIFormula K N) =
      (HyBBIFormula.unitI.and ((HyBBIFormula.nom l₁).sepConj (.nom l₂))).imp (.nom l₁) := rfl

/-- Functionality axiom $@_l (j * k) \land @_{l'} (j * k) \to @_l l'$. -/
@[expose, nolint defsWithUnderscore]
def sepFunc {K : Type u} {N : Type v} (l l' j k : N) : HyBBIFormula K N :=
  ((HyBBIFormula.at l ((HyBBIFormula.nom j).sepConj (.nom k))).and
    (.at l' ((HyBBIFormula.nom j).sepConj (.nom k)))).imp (.at l (.nom l'))

/-- Definitional expansion of `sepFunc`. -/
lemma sepFunc_def {K : Type u} {N : Type v} (l l' j k : N) :
    (sepFunc l l' j k : HyBBIFormula K N) =
      ((HyBBIFormula.at l ((HyBBIFormula.nom j).sepConj (.nom k))).and
        (.at l' ((HyBBIFormula.nom j).sepConj (.nom k)))).imp (.at l (.nom l')) := rfl

/-- Cancellativity axiom $(l * j) \land (l * k) \to @_j k$. -/
@[expose, nolint defsWithUnderscore]
def sepCancel {K : Type u} {N : Type v} (l j k : N) : HyBBIFormula K N :=
  (((HyBBIFormula.nom l).sepConj (.nom j)).and
    ((HyBBIFormula.nom l).sepConj (.nom k))).imp (.at j (.nom k))

/-- Definitional expansion of `sepCancel`. -/
lemma sepCancel_def {K : Type u} {N : Type v} (l j k : N) :
    (sepCancel l j k : HyBBIFormula K N) =
      (((HyBBIFormula.nom l).sepConj (.nom j)).and
        ((HyBBIFormula.nom l).sepConj (.nom k))).imp (.at j (.nom k)) := rfl

/-- Single Unit axiom $@_{l_1} I \land @_{l_2} I \to @_{l_1} l_2$. -/
@[expose, nolint defsWithUnderscore]
def sepSingleUnit {K : Type u} {N : Type v} (l₁ l₂ : N) : HyBBIFormula K N :=
  ((HyBBIFormula.at l₁ .unitI).and (.at l₂ .unitI)).imp (.at l₁ (.nom l₂))

/-- Definitional expansion of `sepSingleUnit`. -/
lemma sepSingleUnit_def {K : Type u} {N : Type v} (l₁ l₂ : N) :
    (sepSingleUnit l₁ l₂ : HyBBIFormula K N) =
      ((HyBBIFormula.at l₁ .unitI).and (.at l₂ .unitI)).imp (.at l₁ (.nom l₂)) := rfl

/-- Disjointness axiom $(l * l) \to (I \land l)$. -/
@[expose, nolint defsWithUnderscore]
def sepDisjoint {K : Type u} {N : Type v} (l : N) : HyBBIFormula K N :=
  ((HyBBIFormula.nom l).sepConj (.nom l)).imp (HyBBIFormula.unitI.and (.nom l))

/-- Definitional expansion of `sepDisjoint`. -/
lemma sepDisjoint_def {K : Type u} {N : Type v} (l : N) :
    (sepDisjoint l : HyBBIFormula K N) =
      ((HyBBIFormula.nom l).sepConj (.nom l)).imp (HyBBIFormula.unitI.and (.nom l)) := rfl

/-- Cross-split axiom in `HyBindBBIFormula K N` using satisfaction operators `@_a` and `@_b`. -/
@[expose, nolint defsWithUnderscore]
def sepCrossSplit {K : Type u} {N : Type v}
    (a b c d ac ad bc bd : N) : HyBindBBIFormula K N :=
  (((HyBindBBIFormula.nom a).sepConj (.nom b)).and
      ((HyBindBBIFormula.nom c).sepConj (.nom d))).imp
    (.at a (.sepConj .top (.bind ac (.at a (.sepConj .top (.bind ad
      ((HyBindBBIFormula.at a ((HyBindBBIFormula.nom ac).sepConj (.nom ad))).and
        (.at b (.sepConj .top (.bind bc (.at b (.sepConj .top (.bind bd
          (((HyBindBBIFormula.at b ((HyBindBBIFormula.nom bc).sepConj (.nom bd))).and
            (.at c ((HyBindBBIFormula.nom ac).sepConj (.nom bc)))).and
            (.at d ((HyBindBBIFormula.nom ad).sepConj (.nom bd)))))))))))))))))

/-- Definitional expansion of `sepCrossSplit`. -/
lemma sepCrossSplit_def {K : Type u} {N : Type v} (a b c d ac ad bc bd : N) :
    (sepCrossSplit a b c d ac ad bc bd : HyBindBBIFormula K N) =
      (((HyBindBBIFormula.nom a).sepConj (.nom b)).and
          ((HyBindBBIFormula.nom c).sepConj (.nom d))).imp
        (.at a (.sepConj .top (.bind ac (.at a (.sepConj .top (.bind ad
          ((HyBindBBIFormula.at a ((HyBindBBIFormula.nom ac).sepConj (.nom ad))).and
            (.at b (.sepConj .top (.bind bc (.at b (.sepConj .top (.bind bd
              (((HyBindBBIFormula.at b ((HyBindBBIFormula.nom bc).sepConj (.nom bd))).and
                (.at c ((HyBindBBIFormula.nom ac).sepConj (.nom bc)))).and
                (.at d ((HyBindBBIFormula.nom ad).sepConj (.nom bd))))))))))))))))) := rfl

namespace ResourceFrame

/-- Unconstrained divisibility predicate omitting `w₁ ≠ F.e ∧ w₂ ≠ F.e`. -/
@[expose, nolint defsWithUnderscore]
def IsDivisibleRaw {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ w : M, w ≠ F.e → ∃ w₁ w₂ : M, F.rel w₁ w₂ w

/-- Definitional unfolding of `ResourceFrame.IsDivisibleRaw`. -/
lemma isDivisibleRaw_def {M : Type w} (F : ResourceFrame M) :
    F.IsDivisibleRaw = (∀ w : M, w ≠ F.e → ∃ w₁ w₂ : M, F.rel w₁ w₂ w) := rfl

/-- Repaired divisibility semantic condition: every non-unit splits into two non-units. -/
@[expose, nolint defsWithUnderscore]
def IsDivisible {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ w : M, w ≠ F.e → ∃ w₁ w₂ : M, F.rel w₁ w₂ w ∧ w₁ ≠ F.e ∧ w₂ ≠ F.e

/-- Definitional unfolding of `ResourceFrame.IsDivisible`. -/
lemma isDivisible_def {M : Type w} (F : ResourceFrame M) :
    F.IsDivisible =
      (∀ w : M, w ≠ F.e → ∃ w₁ w₂ : M, F.rel w₁ w₂ w ∧ w₁ ≠ F.e ∧ w₂ ≠ F.e) := rfl

/-- Indivisible-units semantic condition: $w, w' \triangleright e \implies w = e$. -/
@[expose, nolint defsWithUnderscore]
def IsIndivisibleUnits {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ w w' : M, F.rel w w' F.e → w = F.e

/-- Definitional unfolding of `ResourceFrame.IsIndivisibleUnits`. -/
lemma isIndivisibleUnits_def {M : Type w} (F : ResourceFrame M) :
    F.IsIndivisibleUnits = (∀ w w' : M, F.rel w w' F.e → w = F.e) := rfl

/-- Functionality semantic condition: composition is at most single-valued. -/
@[expose, nolint defsWithUnderscore]
def IsFunctional {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ w w' w₁ w₂ : M, F.rel w₁ w₂ w → F.rel w₁ w₂ w' → w = w'

/-- Definitional unfolding of `ResourceFrame.IsFunctional`. -/
lemma isFunctional_def {M : Type w} (F : ResourceFrame M) :
    F.IsFunctional = (∀ w w' w₁ w₂ : M, F.rel w₁ w₂ w → F.rel w₁ w₂ w' → w = w') := rfl

/-- Cancellativity semantic condition: $u \in (w \circ w_1) \cap (w \circ w_2)
\implies w_1 = w_2$. -/
@[expose, nolint defsWithUnderscore]
def IsCancellative {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ w w₁ w₂ u : M, F.rel w w₁ u → F.rel w w₂ u → w₁ = w₂

/-- Definitional unfolding of `ResourceFrame.IsCancellative`. -/
lemma isCancellative_def {M : Type w} (F : ResourceFrame M) :
    F.IsCancellative = (∀ w w₁ w₂ u : M, F.rel w w₁ u → F.rel w w₂ u → w₁ = w₂) := rfl

/-- Disjointness semantic condition: $w \circ w \neq \varnothing \implies w = e$. -/
@[expose, nolint defsWithUnderscore]
def IsDisjoint {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ w u : M, F.rel w w u → w = F.e

/-- Definitional unfolding of `ResourceFrame.IsDisjoint`. -/
lemma isDisjoint_def {M : Type w} (F : ResourceFrame M) :
    F.IsDisjoint = (∀ w u : M, F.rel w w u → w = F.e) := rfl

/-- Cross-split semantic condition on a `ResourceFrame`. -/
@[expose, nolint defsWithUnderscore]
def IsCrossSplit {M : Type w} (F : ResourceFrame M) : Prop :=
  ∀ t u v w x : M, F.rel t u x → F.rel v w x →
    ∃ tv tw uv uw : M, F.rel tv tw t ∧ F.rel uv uw u ∧ F.rel tv uv v ∧ F.rel tw uw w

/-- Definitional unfolding of `ResourceFrame.IsCrossSplit`. -/
lemma isCrossSplit_def {M : Type w} (F : ResourceFrame M) :
    F.IsCrossSplit =
      (∀ t u v w x : M, F.rel t u x → F.rel v w x →
        ∃ tv tw uv uw : M, F.rel tv tw t ∧ F.rel uv uw u ∧ F.rel tv uv v ∧ F.rel tw uw w) :=
  rfl

end ResourceFrame

/-- Single-unit semantic condition $|E| = 1$ on a `MultiUnitResourceFrame`. -/
@[expose, nolint defsWithUnderscore]
def MultiUnitResourceFrame.IsSingleUnit {M : Type w} (F : MultiUnitResourceFrame M) :
    Prop :=
  ∃ e : M, F.E = {e}

/-- Definitional unfolding of `MultiUnitResourceFrame.IsSingleUnit`. -/
lemma MultiUnitResourceFrame.isSingleUnit_def {M : Type w} (F : MultiUnitResourceFrame M) :
    F.IsSingleUnit = (∃ e : M, F.E = {e}) := rfl

/-- Model validity of `HyBindBBIFormula`. -/
@[expose, nolint defsWithUnderscore]
def HyBindBBIFormula.ValidInModel {K : Type u} {N : Type v} {M : Type w}
    (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (φ : HyBindBBIFormula K N) : Prop :=
  ∀ r : M, φ.Forces F v ρ r

@[simp] theorem HyBindBBIFormula.validInModel_iff {K : Type u} {N : Type v} {M : Type w}
    {F : ResourceFrame M} {v : K → Set M} {ρ : N → M} {φ : HyBindBBIFormula K N} :
    φ.ValidInModel F v ρ ↔ ∀ r : M, φ.Forces F v ρ r := Iff.rfl

/-- Frame validity of `HyBindBBIFormula` on a `ResourceFrame`. -/
@[expose, nolint defsWithUnderscore]
def HyBindBBIFormula.ValidOnFrame {K : Type u} {N : Type v} {M : Type w}
    (F : ResourceFrame M) (φ : HyBindBBIFormula K N) : Prop :=
  ∀ (v : K → Set M) (ρ : N → M), φ.ValidInModel F v ρ

@[simp] theorem HyBindBBIFormula.validOnFrame_iff {K : Type u} {N : Type v} {M : Type w}
    {F : ResourceFrame M} {φ : HyBindBBIFormula K N} :
    φ.ValidOnFrame F ↔ ∀ (v : K → Set M) (ρ : N → M) (r : M), φ.Forces F v ρ r := Iff.rfl

/-- Model validity of `HyBindModalFormula`. -/
@[expose, nolint defsWithUnderscore]
def HyBindModalFormula.ValidInModel {K : Type u} {N : Type v} {W : Type w}
    (R : SetRel W W) (V : K → Set W) (ρ : N → W) (φ : HyBindModalFormula K N) : Prop :=
  ∀ w : W, φ.Satisfies R V ρ w

@[simp] theorem HyBindModalFormula.validInModel_iff {K : Type u} {N : Type v} {W : Type w}
    {R : SetRel W W} {V : K → Set W} {ρ : N → W} {φ : HyBindModalFormula K N} :
    φ.ValidInModel R V ρ ↔ ∀ w : W, φ.Satisfies R V ρ w := Iff.rfl

/-- Frame validity of `HyBindModalFormula` on a Kripke frame `(W, R)`. -/
@[expose, nolint defsWithUnderscore]
def HyBindModalFormula.ValidOnFrame {K : Type u} {N : Type v} {W : Type w}
    (R : SetRel W W) (φ : HyBindModalFormula K N) : Prop :=
  ∀ (V : K → Set W) (ρ : N → W), φ.ValidInModel R V ρ

@[simp] theorem HyBindModalFormula.validOnFrame_iff {K : Type u} {N : Type v} {W : Type w}
    {R : SetRel W W} {φ : HyBindModalFormula K N} :
    φ.ValidOnFrame R ↔ ∀ (V : K → Set W) (ρ : N → W) (w : W), φ.Satisfies R V ρ w := Iff.rfl

end Table2FormulasAndPredicates

section Table2Correspondences

/-- Unconstrained divisibility predicate `IsDivisibleRaw` holds trivially on every
`ResourceFrame`. -/
theorem isDivisibleRaw_always {M : Type w} (F : ResourceFrame M) : F.IsDivisibleRaw :=
  fun w _ ↦ ⟨w, F.e, (F.identity_right w w).mpr rfl⟩

/-- Counterexample showing `twoElemXorFrame` satisfies the unconstrained condition `IsDivisibleRaw`
while falsifying `sepDiv`. -/
theorem exists_isDivisibleRaw_not_sepDiv :
    twoElemXorFrame.IsDivisibleRaw ∧
      ¬ (sepDiv : HyBBIFormula ℕ ℕ).ValidOnFrame twoElemXorFrame := by
  refine ⟨isDivisibleRaw_always twoElemXorFrame, fun hval ↦ ?_⟩
  have hf := hval (fun _ ↦ ∅) (fun _ ↦ false) true
  simp only [sepDiv_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_neg,
    HyBBIFormula.forces_unitI, HyBBIFormula.forces_sepConj, twoElemXorFrame_e,
    twoElemXorFrame_rel] at hf
  obtain ⟨r₁, r₂, hxor, hr₁, hr₂⟩ := hf (by decide)
  cases r₁ <;> cases r₂ <;> simp_all

/-- Divisibility frame correspondence: `F.IsDivisible` iff `sepDiv` is valid on `F`. -/
theorem validOnFrame_sepDiv_iff {K : Type u} {N : Type v} {M : Type w} (F : ResourceFrame M) :
    F.IsDivisible ↔ (sepDiv : HyBBIFormula K N).ValidOnFrame F := by
  simp only [ResourceFrame.isDivisible_def, HyBBIFormula.validOnFrame_iff,
    sepDiv_def, HyBBIFormula.forces_imp,
    HyBBIFormula.forces_neg, HyBBIFormula.forces_unitI, HyBBIFormula.forces_sepConj]
  exact ⟨fun h _ _ r hr ↦ h r hr, fun h r hr ↦ h (fun _ ↦ ∅) (fun _ ↦ F.e) r hr⟩

/-- Indivisible Units frame correspondence (general schema) over any `[Nonempty K]`. -/
theorem validOnFrame_sepIndivUnit_iff {K : Type u} [Nonempty K] {N : Type v} {M : Type w}
    (F : ResourceFrame M) :
    F.IsIndivisibleUnits ↔ ∀ α β : HyBBIFormula K N, (sepIndivUnit α β).ValidOnFrame F := by
  refine ⟨fun h α β v ρ r ↦ ?_, fun hval w w' hw ↦ ?_⟩
  · simp only [sepIndivUnit_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
      HyBBIFormula.forces_unitI, HyBBIFormula.forces_sepConj]
    rintro ⟨rfl, r₁, r₂, hrel, hα, _⟩
    rwa [← h r₁ r₂ hrel]
  · let k : K := Classical.arbitrary K
    have hf := hval (.var k) .top (fun _ ↦ {w}) (fun _ ↦ w) F.e
    simp only [sepIndivUnit_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
      HyBBIFormula.forces_unitI, HyBBIFormula.forces_sepConj, HyBBIFormula.forces_var,
      HyBBIFormula.forces_top] at hf
    exact (hf ⟨trivial, w, w', hw, Set.mem_singleton w, trivial⟩).symm

/-- Indivisible Units frame correspondence (nominal schema) under `[Nontrivial N]`. -/
theorem validOnFrame_sepIndivUnitNom_iff {K : Type u} {N : Type v} [Nontrivial N] {M : Type w}
    (F : ResourceFrame M) :
    F.IsIndivisibleUnits ↔ ∀ l₁ l₂ : N, (sepIndivUnitNom (K := K) l₁ l₂).ValidOnFrame F := by
  classical
  refine ⟨fun h l₁ l₂ v ρ r ↦ ?_, fun hval w w' hw ↦ ?_⟩
  · simp only [sepIndivUnitNom_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
      HyBBIFormula.forces_unitI, HyBBIFormula.forces_sepConj, HyBBIFormula.forces_nom]
    rintro ⟨rfl, r₁, r₂, hrel, rfl, rfl⟩
    exact h (ρ l₁) (ρ l₂) hrel
  · obtain ⟨l₁, l₂, hne⟩ := exists_pair_ne N
    let ρ : N → M := Function.update (fun _ ↦ w') l₁ w
    have hf := hval l₁ l₂ (fun _ ↦ ∅) ρ F.e
    simp only [sepIndivUnitNom_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
      HyBBIFormula.forces_unitI, HyBBIFormula.forces_sepConj, HyBBIFormula.forces_nom,
      ρ, Function.update_self, Function.update_of_ne hne.symm] at hf
    exact hf ⟨trivial, w, w', hw, rfl, rfl⟩

/-- Functionality frame correspondence under `[Infinite N]`. -/
theorem validOnFrame_sepFunc_iff {K : Type u} {N : Type v} [Infinite N] {M : Type w}
    (F : ResourceFrame M) :
    F.IsFunctional ↔ ∀ l l' j k : N, (sepFunc (K := K) l l' j k).ValidOnFrame F := by
  classical
  refine ⟨fun h l l' j k v ρ r ↦ ?_, fun hval w w' w₁ w₂ hw hw' ↦ ?_⟩
  · simp only [sepFunc_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
      HyBBIFormula.forces_at, HyBBIFormula.forces_sepConj, HyBBIFormula.forces_nom]
    rintro ⟨⟨_, _, h1, rfl, rfl⟩, ⟨_, _, h2, rfl, rfl⟩⟩
    exact (h (ρ l) (ρ l') (ρ j) (ρ k) h1 h2).symm
  · let f := Infinite.natEmbedding N
    let ρ : N → M := fun n ↦
      if n = f 0 then w else if n = f 1 then w' else if n = f 2 then w₁ else w₂
    have h0 : ρ (f 0) = w := by simp [ρ]
    have h1 : ρ (f 1) = w' := by simp [ρ, f.injective.ne (by decide : (1 : ℕ) ≠ 0)]
    have h2 : ρ (f 2) = w₁ := by
      simp [ρ, f.injective.ne (by decide : (2 : ℕ) ≠ 0),
        f.injective.ne (by decide : (2 : ℕ) ≠ 1)]
    have h3 : ρ (f 3) = w₂ := by
      simp [ρ, f.injective.ne (by decide : (3 : ℕ) ≠ 0),
        f.injective.ne (by decide : (3 : ℕ) ≠ 1),
        f.injective.ne (by decide : (3 : ℕ) ≠ 2)]
    have hf := hval (f 0) (f 1) (f 2) (f 3) (fun _ ↦ ∅) ρ w
    simp only [sepFunc_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
      HyBBIFormula.forces_at, HyBBIFormula.forces_sepConj, HyBBIFormula.forces_nom,
      h0, h1, h2, h3] at hf
    exact (hf ⟨⟨w₁, w₂, hw, rfl, rfl⟩, ⟨w₁, w₂, hw', rfl, rfl⟩⟩).symm

/-- Cancellativity frame correspondence under `[Infinite N]`. -/
theorem validOnFrame_sepCancel_iff {K : Type u} {N : Type v} [Infinite N] {M : Type w}
    (F : ResourceFrame M) :
    F.IsCancellative ↔ ∀ l j k : N, (sepCancel (K := K) l j k).ValidOnFrame F := by
  classical
  refine ⟨fun h l j k v ρ r ↦ ?_, fun hval w w₁ w₂ u h1 h2 ↦ ?_⟩
  · simp only [sepCancel_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
      HyBBIFormula.forces_sepConj, HyBBIFormula.forces_at, HyBBIFormula.forces_nom]
    rintro ⟨⟨_, _, hw1, rfl, rfl⟩, ⟨_, _, hw2, rfl, rfl⟩⟩
    exact (h (ρ l) (ρ j) (ρ k) r hw1 hw2).symm
  · let f := Infinite.natEmbedding N
    let ρ : N → M := fun n ↦ if n = f 0 then w else if n = f 1 then w₁ else w₂
    have h0 : ρ (f 0) = w := by simp [ρ]
    have h1' : ρ (f 1) = w₁ := by simp [ρ, f.injective.ne (by decide : (1 : ℕ) ≠ 0)]
    have h2' : ρ (f 2) = w₂ := by
      simp [ρ, f.injective.ne (by decide : (2 : ℕ) ≠ 0),
        f.injective.ne (by decide : (2 : ℕ) ≠ 1)]
    have hf := hval (f 0) (f 1) (f 2) (fun _ ↦ ∅) ρ u
    simp only [sepCancel_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
      HyBBIFormula.forces_sepConj, HyBBIFormula.forces_at, HyBBIFormula.forces_nom,
      h0, h1', h2'] at hf
    exact (hf ⟨⟨w, w₁, h1, rfl, rfl⟩, ⟨w, w₂, h2, rfl, rfl⟩⟩).symm

/-- Single Unit frame correspondence on multi-unit frames under `[Nontrivial N]`. -/
theorem validOnMultiUnitFrame_sepSingleUnit_iff {K : Type u} {N : Type v} [Nontrivial N]
    {M : Type w} (F : MultiUnitResourceFrame M) :
    F.IsSingleUnit ↔ ∀ l₁ l₂ : N, (sepSingleUnit (K := K) l₁ l₂).ValidOnMultiUnitFrame F := by
  classical
  refine ⟨?_, fun hval ↦ ?_⟩
  · rintro ⟨e, hE⟩ l₁ l₂ v ρ r
    simp only [sepSingleUnit_def, HyBBIFormula.forcesMultiUnit_imp,
      HyBBIFormula.forcesMultiUnit_and, HyBBIFormula.forcesMultiUnit_at,
      HyBBIFormula.forcesMultiUnit_unitI, HyBBIFormula.forcesMultiUnit_nom, hE,
      Set.mem_singleton_iff]
    rintro ⟨h1, h2⟩
    exact h2.trans h1.symm
  · obtain ⟨e, he⟩ := F.unit_nonempty
    obtain ⟨l₁, l₂, hne⟩ := exists_pair_ne N
    refine ⟨e, Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr he)⟩
    let ρ : N → M := Function.update (fun _ ↦ e) l₁ x
    have hf := hval l₁ l₂ (fun _ ↦ ∅) ρ e
    simp only [sepSingleUnit_def, HyBBIFormula.forcesMultiUnit_imp,
      HyBBIFormula.forcesMultiUnit_and, HyBBIFormula.forcesMultiUnit_at,
      HyBBIFormula.forcesMultiUnit_unitI, HyBBIFormula.forcesMultiUnit_nom,
      ρ, Function.update_self, Function.update_of_ne hne.symm] at hf
    exact Set.mem_singleton_iff.mpr (hf ⟨hx, he⟩).symm

/-- `twoUnitFrame` falsifies `sepSingleUnit 0 1`, so `¬ HyBBIDerives (sepSingleUnit 0 1)` in
multi-unit `HyBBI`. -/
theorem not_hyBBIDerives_sepSingleUnit :
    ¬ (sepSingleUnit (K := ℕ) (N := ℕ) 0 1).ValidOnMultiUnitFrame twoUnitFrame ∧
      ¬ HyBBIDerives (sepSingleUnit (K := ℕ) (N := ℕ) 0 1) := by
  have href : ¬ (sepSingleUnit (K := ℕ) (N := ℕ) 0 1).ValidOnMultiUnitFrame twoUnitFrame := by
    intro hval
    have hf := hval (fun _ ↦ ∅) (fun n ↦ if n = 0 then false else true) false
    simp only [sepSingleUnit_def, HyBBIFormula.forcesMultiUnit_imp,
      HyBBIFormula.forcesMultiUnit_and, HyBBIFormula.forcesMultiUnit_at,
      HyBBIFormula.forcesMultiUnit_unitI, HyBBIFormula.forcesMultiUnit_nom,
      twoUnitFrame_E] at hf
    exact Bool.noConfusion (hf ⟨trivial, trivial⟩)
  exact ⟨href, fun hd ↦ href (HyBBIExtDerives.validOnMultiUnitFrame twoUnitFrame hd)⟩

/-- Disjointness frame correspondence under `[Nonempty N]`. -/
theorem validOnFrame_sepDisjoint_iff {K : Type u} {N : Type v} [Nonempty N] {M : Type w}
    (F : ResourceFrame M) :
    F.IsDisjoint ↔ ∀ l : N, (sepDisjoint (K := K) l).ValidOnFrame F := by
  refine ⟨fun h l v ρ r ↦ ?_, fun hval w u hwu ↦ ?_⟩
  · simp only [sepDisjoint_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_sepConj,
      HyBBIFormula.forces_nom, HyBBIFormula.forces_and, HyBBIFormula.forces_unitI]
    rintro ⟨_, _, hrel, rfl, rfl⟩
    have hw := h (ρ l) r hrel
    rw [hw] at hrel ⊢
    exact ⟨((F.identity F.e r).mp hrel).symm, (F.identity F.e r).mp hrel⟩
  · let l : N := Classical.arbitrary N
    have hf := hval l (fun _ ↦ ∅) (fun _ ↦ w) u
    simp only [sepDisjoint_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_sepConj,
      HyBBIFormula.forces_nom, HyBBIFormula.forces_and, HyBBIFormula.forces_unitI] at hf
    exact (hf ⟨w, w, hwu, rfl, rfl⟩).2.trans (hf ⟨w, w, hwu, rfl, rfl⟩).1

/-- Cross-split frame correspondence over distinct binder/nominal tuples under `[Infinite N]`. -/
theorem validOnFrame_sepCrossSplit_iff {K : Type u} {N : Type v} [Infinite N] {M : Type w}
    (F : ResourceFrame M) :
    F.IsCrossSplit ↔
      ∀ a b c d ac ad bc bd : N, [a, b, c, d, ac, ad, bc, bd].Nodup →
        (sepCrossSplit (K := K) a b c d ac ad bc bd).ValidOnFrame F := by
  classical
  refine ⟨fun h a b c d ac ad bc bd hnodup v ρ r ↦ ?_, fun hval t u v w x htu hvw ↦ ?_⟩
  · simp only [sepCrossSplit_def, HyBindBBIFormula.forces_imp, HyBindBBIFormula.forces_and,
      HyBindBBIFormula.forces_sepConj, HyBindBBIFormula.forces_nom, HyBindBBIFormula.forces_at,
      HyBindBBIFormula.forces_top, HyBindBBIFormula.forces_bind]
    rintro ⟨⟨_, _, hab, rfl, rfl⟩, ⟨_, _, hcd, rfl, rfl⟩⟩
    obtain ⟨tv, tw, uv, uw, htvw, huvw, htvuv, htwuw⟩ := h (ρ a) (ρ b) (ρ c) (ρ d) r hab hcd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
      and_true, List.nodup_nil] at hnodup
    rcases hnodup with ⟨⟨_, _, _, ha_ac, ha_ad, ha_bc, ha_bd⟩,
      ⟨_, _, hb_ac, hb_ad, hb_bc, hb_bd⟩, ⟨_, hc_ac, hc_ad, hc_bc, hc_bd⟩,
      ⟨hd_ac, hd_ad, hd_bc, hd_bd⟩, ⟨hac_ad, hac_bc, hac_bd⟩,
      ⟨had_bc, had_bd⟩, hbc_bd⟩
    refine ⟨tw, tv, (F.commutativity tv tw (ρ a)).mp htvw, trivial, ?_⟩
    simp only [Function.update_of_ne ha_ac]
    refine ⟨tv, tw, htvw, trivial, ⟨⟨tv, tw, ?_, ?_, ?_⟩, ?_⟩⟩
    · simpa [Function.update_of_ne ha_ad, Function.update_of_ne ha_ac] using htvw
    · simp [Function.update_of_ne hac_ad]
    · simp
    · simp only [Function.update_of_ne hb_ad, Function.update_of_ne hb_ac]
      refine ⟨uw, uv, (F.commutativity uv uw (ρ b)).mp huvw, trivial, ?_⟩
      simp only [Function.update_of_ne hb_bc, Function.update_of_ne hb_ad,
        Function.update_of_ne hb_ac]
      refine ⟨uv, uw, huvw, trivial, ⟨⟨uv, uw, ?_, ?_, ?_⟩, ⟨tv, uv, ?_, ?_, ?_⟩⟩,
        ⟨tw, uw, ?_, ?_, ?_⟩⟩
      · simpa [Function.update_of_ne hb_bd, Function.update_of_ne hb_bc,
          Function.update_of_ne hb_ad, Function.update_of_ne hb_ac] using huvw
      · simp [Function.update_of_ne hbc_bd]
      · simp
      · simpa [Function.update_of_ne hc_bd, Function.update_of_ne hc_bc,
          Function.update_of_ne hc_ad, Function.update_of_ne hc_ac] using htvuv
      · simp [Function.update_of_ne hac_bd, Function.update_of_ne hac_bc,
          Function.update_of_ne hac_ad]
      · simp [Function.update_of_ne hbc_bd]
      · simpa [Function.update_of_ne hd_bd, Function.update_of_ne hd_bc,
          Function.update_of_ne hd_ad, Function.update_of_ne hd_ac] using htwuw
      · simp [Function.update_of_ne had_bd, Function.update_of_ne had_bc]
      · simp
  · let f := Infinite.natEmbedding N
    have hnodup : [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7].Nodup :=
      (by decide : ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ).Nodup).map f.injective
    let ρ : N → M := fun n ↦ if n = f 0 then t else if n = f 1 then u else if n = f 2 then v else w
    have ha : ρ (f 0) = t := by simp [ρ]
    have hb : ρ (f 1) = u := by simp [ρ, f.injective.ne (by decide : (1 : ℕ) ≠ 0)]
    have hc : ρ (f 2) = v := by
      simp [ρ, f.injective.ne (by decide : (2 : ℕ) ≠ 0),
        f.injective.ne (by decide : (2 : ℕ) ≠ 1)]
    have hd : ρ (f 3) = w := by
      simp [ρ, f.injective.ne (by decide : (3 : ℕ) ≠ 0),
        f.injective.ne (by decide : (3 : ℕ) ≠ 1),
        f.injective.ne (by decide : (3 : ℕ) ≠ 2)]
    have hf := hval (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) hnodup (fun _ ↦ ∅) ρ x
    simp only [sepCrossSplit_def, HyBindBBIFormula.forces_imp, HyBindBBIFormula.forces_and,
      HyBindBBIFormula.forces_sepConj, HyBindBBIFormula.forces_nom, HyBindBBIFormula.forces_at,
      HyBindBBIFormula.forces_top, HyBindBBIFormula.forces_bind, ha, hb, hc, hd] at hf
    obtain ⟨_, tv, _, _, _, tw, _, _,
        ⟨⟨_, _, htvw, rfl, rfl⟩,
          ⟨_, uv, _, _, _, uw, _, _,
            ⟨⟨_, _, huvw, rfl, rfl⟩, ⟨_, _, htvuv, rfl, rfl⟩⟩,
            ⟨_, _, htwuw, rfl, rfl⟩⟩⟩⟩ := hf ⟨⟨t, u, htu, rfl, rfl⟩, ⟨v, w, hvw, rfl, rfl⟩⟩
    have h45 : f 4 ≠ f 5 := f.injective.ne (by decide)
    have h46 : f 4 ≠ f 6 := f.injective.ne (by decide)
    have h47 : f 4 ≠ f 7 := f.injective.ne (by decide)
    have h56 : f 5 ≠ f 6 := f.injective.ne (by decide)
    have h57 : f 5 ≠ f 7 := f.injective.ne (by decide)
    have h67 : f 6 ≠ f 7 := f.injective.ne (by decide)
    have h04 : f 0 ≠ f 4 := f.injective.ne (by decide)
    have h05 : f 0 ≠ f 5 := f.injective.ne (by decide)
    have h14 : f 1 ≠ f 4 := f.injective.ne (by decide)
    have h15 : f 1 ≠ f 5 := f.injective.ne (by decide)
    have h16 : f 1 ≠ f 6 := f.injective.ne (by decide)
    have h17 : f 1 ≠ f 7 := f.injective.ne (by decide)
    have h24 : f 2 ≠ f 4 := f.injective.ne (by decide)
    have h25 : f 2 ≠ f 5 := f.injective.ne (by decide)
    have h26 : f 2 ≠ f 6 := f.injective.ne (by decide)
    have h27 : f 2 ≠ f 7 := f.injective.ne (by decide)
    have h34 : f 3 ≠ f 4 := f.injective.ne (by decide)
    have h35 : f 3 ≠ f 5 := f.injective.ne (by decide)
    have h36 : f 3 ≠ f 6 := f.injective.ne (by decide)
    have h37 : f 3 ≠ f 7 := f.injective.ne (by decide)
    simp only [Function.update_of_ne h04, Function.update_of_ne h05,
      Function.update_of_ne h14, Function.update_of_ne h15, Function.update_of_ne h16,
      Function.update_of_ne h17, Function.update_of_ne h24, Function.update_of_ne h25,
      Function.update_of_ne h26, Function.update_of_ne h27, Function.update_of_ne h34,
      Function.update_of_ne h35, Function.update_of_ne h36, Function.update_of_ne h37,
      Function.update_of_ne h45, Function.update_of_ne h46, Function.update_of_ne h47,
      Function.update_of_ne h56, Function.update_of_ne h57, Function.update_of_ne h67,
      Function.update_self, ha, hb, hc, hd] at htvw huvw htvuv htwuw
    exact ⟨tv, tw, uv, uw, htvw, huvw, htvuv, htwuw⟩

end Table2Correspondences

section Observation62AndBinderExtension

/-- Divisibility reverse translation `[sepDiv]'` is derivable in `HyS4Derives`. -/
theorem obs_6_2_sepDiv {K : Type u} {N : Type v} :
    HyS4Derives (hyToModal (sepDiv : HyBBIFormula K N)) :=
  HyS4ExtDerives.of_propTaut fun _ ↦ by
    simp [sepDiv_def, hyToModal_imp, hyToModal_neg, hyToModal_sepConj, hyToModal_unitI]

/-- Indivisible Units general schema reverse translation `[sepIndivUnit α β]'` is derivable in
`HyS4Derives`. -/
theorem obs_6_2_sepIndivUnit {K : Type u} {N : Type v} (α β : HyBBIFormula K N) :
    HyS4Derives (hyToModal (sepIndivUnit α β)) :=
  HyS4ExtDerives.of_propTaut fun v ↦ by
    simp only [sepIndivUnit_def, hyToModal_imp, hyToModal_and, hyToModal_unitI,
      hyToModal_sepConj, HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_and,
      HyS4ExtDerives.eval_toPropForm_top]
    cases (HyS4ExtDerives.toPropForm (hyToModal α)).eval v <;>
      cases (HyS4ExtDerives.toPropForm (hyToModal β)).eval v <;> rfl

/-- Indivisible Units nominal schema reverse translation `[sepIndivUnitNom l₁ l₂]'` is derivable
in `HyS4Derives`. -/
theorem obs_6_2_sepIndivUnitNom {K : Type u} {N : Type v} (l₁ l₂ : N) :
    HyS4Derives (hyToModal (sepIndivUnitNom (K := K) l₁ l₂)) :=
  HyS4ExtDerives.of_propTaut fun v ↦ by
    simp only [sepIndivUnitNom_def, hyToModal_imp, hyToModal_and, hyToModal_unitI,
      hyToModal_sepConj, hyToModal_nom, HyS4ExtDerives.eval_toPropForm_imp,
      HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_top,
      HyS4ExtDerives.eval_toPropForm_nom]
    cases v (HyModalFormula.nom l₁) <;> cases v (HyModalFormula.nom l₂) <;> rfl

/-- Functionality reverse translation `[sepFunc l l' j k]'` is derivable in `HyS4Derives`. -/
theorem obs_6_2_sepFunc {K : Type u} {N : Type v} (l l' j k : N) :
    HyS4Derives (hyToModal (sepFunc (K := K) l l' j k)) := by
  simp only [sepFunc_def, hyToModal_imp, hyToModal_and, hyToModal_at, hyToModal_sepConj,
    hyToModal_nom]
  have h1 : HyS4Derives
      ((((HyModalFormula.at (K := K) l ((HyModalFormula.nom j).and (.nom k))).and
          (.at l' ((HyModalFormula.nom j).and (.nom k))))).imp (.at l (.nom j))) :=
    HyS4ExtDerives.imp_trans (.cpc (.and_left _ _))
      (HyS4ExtDerives.at_imp l (.cpc (.and_left _ _)))
  have h2 : HyS4Derives
      ((((HyModalFormula.at (K := K) l ((HyModalFormula.nom j).and (.nom k))).and
          (.at l' ((HyModalFormula.nom j).and (.nom k))))).imp (.at j (.nom l'))) :=
    HyS4ExtDerives.imp_trans
      (HyS4ExtDerives.imp_trans (.cpc (.and_right _ _))
        (HyS4ExtDerives.at_imp l' (.cpc (.and_left _ _))))
      (HyS4ExtDerives.at_symm l' j)
  exact HyS4ExtDerives.imp_trans (HyS4ExtDerives.imp_and h1 h2)
    (HyS4ExtDerives.at_trans l j (.nom l'))

/-- Cancellativity reverse translation `[sepCancel l j k]'` is derivable in `HyS4Derives`. -/
theorem obs_6_2_sepCancel {K : Type u} {N : Type v} (l j k : N) :
    HyS4Derives (hyToModal (sepCancel (K := K) l j k)) := by
  simp only [sepCancel_def, hyToModal_imp, hyToModal_and, hyToModal_sepConj, hyToModal_at,
    hyToModal_nom]
  let P : HyModalFormula K N :=
    ((HyModalFormula.nom l).and (.nom j)).and ((HyModalFormula.nom l).and (.nom k))
  have hL : HyS4Derives (P.imp (.nom l)) :=
    HyS4ExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_left _ _))
  have hJ : HyS4Derives (P.imp (.nom j)) :=
    HyS4ExtDerives.imp_trans (.cpc (.and_left _ _)) (.cpc (.and_right _ _))
  have hK : HyS4Derives (P.imp (.nom k)) :=
    HyS4ExtDerives.imp_trans (.cpc (.and_right _ _)) (.cpc (.and_right _ _))
  have hLJ : HyS4Derives (P.imp (.at l (.nom j))) := by
    have h0 := HyS4ExtDerives.axNomAgree (Ax := (∅ : Set (HyModalFormula K N))) l (.nom j)
    have step : HyS4Derives
        (((HyModalFormula.nom (K := K) l).imp ((HyModalFormula.nom j).iff (.at l (.nom j)))).imp
          ((HyModalFormula.nom (K := K) l).imp ((HyModalFormula.nom j).imp (.at l (.nom j))))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
          HyS4ExtDerives.eval_toPropForm_nom, HyS4ExtDerives.eval_toPropForm_at]
        cases v (.nom l) <;> cases v (.nom j) <;> cases v (.at l (.nom j)) <;> rfl
    exact HyS4ExtDerives.imp_trans (HyS4ExtDerives.imp_and hL hJ)
      (HyS4ExtDerives.uncurry (.mp step h0))
  have hLK : HyS4Derives (P.imp (.at l (.nom k))) := by
    have h0 := HyS4ExtDerives.axNomAgree (Ax := (∅ : Set (HyModalFormula K N))) l (.nom k)
    have step : HyS4Derives
        (((HyModalFormula.nom (K := K) l).imp ((HyModalFormula.nom k).iff (.at l (.nom k)))).imp
          ((HyModalFormula.nom (K := K) l).imp ((HyModalFormula.nom k).imp (.at l (.nom k))))) :=
      HyS4ExtDerives.of_propTaut fun v ↦ by
        simp only [HyS4ExtDerives.eval_toPropForm_imp, HyS4ExtDerives.eval_toPropForm_iff,
          HyS4ExtDerives.eval_toPropForm_nom, HyS4ExtDerives.eval_toPropForm_at]
        cases v (.nom l) <;> cases v (.nom k) <;> cases v (.at l (.nom k)) <;> rfl
    exact HyS4ExtDerives.imp_trans (HyS4ExtDerives.imp_and hL hK)
      (HyS4ExtDerives.uncurry (.mp step h0))
  exact HyS4ExtDerives.imp_trans
    (HyS4ExtDerives.imp_and (HyS4ExtDerives.imp_trans hLJ (HyS4ExtDerives.at_symm l j)) hLK)
    (HyS4ExtDerives.at_trans j l (.nom k))

/-- Disjointness reverse translation `[sepDisjoint l]'` is derivable in `HyS4Derives`. -/
theorem obs_6_2_sepDisjoint {K : Type u} {N : Type v} (l : N) :
    HyS4Derives (hyToModal (sepDisjoint (K := K) l)) :=
  HyS4ExtDerives.of_propTaut fun v ↦ by
    simp only [sepDisjoint_def, hyToModal_imp, hyToModal_sepConj, hyToModal_nom,
      hyToModal_and, hyToModal_unitI, HyS4ExtDerives.eval_toPropForm_imp,
      HyS4ExtDerives.eval_toPropForm_and, HyS4ExtDerives.eval_toPropForm_top,
      HyS4ExtDerives.eval_toPropForm_nom]
    cases v (HyModalFormula.nom l) <;> rfl

/-- Refutation showing `[sepSingleUnit 0 1]' = (@_0 ⊤ ∧ @_1 ⊤) → @_0 1` is not derivable in
`HyS4Derives`. -/
theorem not_hyS4_toModal_sepSingleUnit :
    ¬ HyS4Derives (hyToModal (sepSingleUnit (K := ℕ) (N := ℕ) 0 1)) := by
  intro h
  let R : SetRel Bool Bool := Set.univ
  have : R.IsRefl := ⟨fun _ ↦ trivial⟩
  have : R.IsTrans := ⟨fun _ _ _ _ _ ↦ trivial⟩
  have hval := HyS4ExtDerives.validOnFrame R h (fun _ ↦ ∅)
    (fun n ↦ if n = 0 then false else true) false
  simp only [sepSingleUnit_def, hyToModal_imp, hyToModal_and, hyToModal_at, hyToModal_unitI,
    hyToModal_nom, HyModalFormula.satisfies_imp, HyModalFormula.satisfies_and,
    HyModalFormula.satisfies_at, HyModalFormula.satisfies_top, HyModalFormula.satisfies_nom]
    at hval
  exact Bool.noConfusion (hval ⟨trivial, trivial⟩)

/-- Counterexample on `Single Unit`: with $\beta = \mathrm{sepSingleUnit}\ 0\ 1$ and
$\alpha = @_0 1$, both $\vdash_{\mathbf{S4}_{\mathcal{H}(@)} + \alpha} [\beta]'$ and
$\vdash_{\mathbf{S4}_{\mathcal{H}(@)} + [\beta]'} \alpha$ hold, while
$\nvdash_{\mathbf{HyBBI} + \beta} t(\alpha)$ is refuted on `twoElemXorFrame`. -/
theorem not_hy_embedding_sepSingleUnit :
    HyS4ExtDerives ({HyModalFormula.at 0 (.nom 1)} : Set (HyModalFormula ℕ ℕ))
        (hyToModal (sepSingleUnit (K := ℕ) (N := ℕ) 0 1)) ∧
      HyS4ExtDerives ({hyToModal (sepSingleUnit (K := ℕ) (N := ℕ) 0 1)} :
          Set (HyModalFormula ℕ ℕ))
        (HyModalFormula.at 0 (.nom 1)) ∧
      ¬ HyBBIExtDerives ({sepSingleUnit (K := ℕ) (N := ℕ) 0 1} : Set (HyBBIFormula ℕ ℕ))
        (hyToBBI (HyModalFormula.at 0 (.nom 1))) := by
  let α : HyModalFormula ℕ ℕ := HyModalFormula.at 0 (.nom 1)
  let β : HyBBIFormula ℕ ℕ := sepSingleUnit 0 1
  have hpre : HyS4ExtDerives ({α} : Set (HyModalFormula ℕ ℕ)) (hyToModal β) := by
    simp only [β, sepSingleUnit_def, hyToModal_imp, hyToModal_and, hyToModal_at,
      hyToModal_unitI, hyToModal_nom]
    exact .mp (.cpc (.k _ _)) (.ax_mem rfl)
  have hs4 : HyS4ExtDerives ({hyToModal β} : Set (HyModalFormula ℕ ℕ)) α := by
    have hmem : HyS4ExtDerives ({hyToModal β} : Set (HyModalFormula ℕ ℕ))
        (((HyModalFormula.at 0 .top).and (.at 1 .top)).imp (.at 0 (.nom 1))) := by
      simpa only [β, sepSingleUnit_def, hyToModal_imp, hyToModal_and, hyToModal_at,
        hyToModal_unitI, hyToModal_nom] using
        (HyS4ExtDerives.ax_mem (Ax := {hyToModal β}) rfl)
    have hTops : HyS4ExtDerives ({hyToModal β} : Set (HyModalFormula ℕ ℕ))
        ((HyModalFormula.at 0 .top).and (.at 1 .top)) :=
      .mp (.mp (.cpc (.and_intro _ _)) (.genAt 0 .top_intro)) (.genAt 1 .top_intro)
    exact .mp hmem hTops
  have hnot : ¬ HyBBIExtDerives ({β} : Set (HyBBIFormula ℕ ℕ)) (hyToBBI α) := by
    intro hder
    have hAx : ∀ γ ∈ ({β} : Set (HyBBIFormula ℕ ℕ)),
        ∀ ρ : ℕ → Bool, γ.ValidInModel twoElemXorFrame (fun _ ↦ ∅) ρ := by
      rintro γ rfl ρ r
      simp only [β, sepSingleUnit_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
        HyBBIFormula.forces_at, HyBBIFormula.forces_unitI, HyBBIFormula.forces_nom,
        twoElemXorFrame_e]
      rintro ⟨h0, h1⟩
      exact h1.trans h0.symm
    have hval := HyBBIExtDerives.validInModel twoElemXorFrame (fun _ ↦ ∅) hAx hder
      (fun n ↦ if n = 0 then false else true) false
    simp only [α, hyToBBI_at, hyToBBI_nom, HyBBIFormula.forces_at, HyBBIFormula.forces_nom]
      at hval
    exact Bool.noConfusion hval
  exact ⟨hpre, hs4, hnot⟩

/-- `sepDiv` is valid on `ResourceFrame.ofStrictRootedPreorder R` for every reflexive-transitive
frame `(W, R)`. -/
theorem validOnFrame_sepDiv_ofStrictRootedPreorder {K : Type u} {N : Type v} {W : Type w}
    (R : SetRel W W) [R.IsRefl] [R.IsTrans] :
    (sepDiv : HyBBIFormula K N).ValidOnFrame (ResourceFrame.ofStrictRootedPreorder R) := by
  intro v ρ r
  simp only [sepDiv_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_neg,
    HyBBIFormula.forces_unitI, HyBBIFormula.forces_sepConj,
    ResourceFrame.ofStrictRootedPreorder_e, ResourceFrame.ofStrictRootedPreorder_rel]
  intro hne
  cases r with
  | none => exact False.elim (hne rfl)
  | some w =>
    exact ⟨some w, some w, Or.inr (Or.inr ⟨Option.some_ne_none w, Option.some_ne_none w,
      R.refl w, R.refl w⟩), hne, hne⟩

/-- Every instance of `sepIndivUnit` is valid on `ResourceFrame.ofStrictRootedPreorder R`. -/
theorem validOnFrame_sepIndivUnit_ofStrictRootedPreorder {K : Type u} {N : Type v} {W : Type w}
    (R : SetRel W W) [R.IsRefl] [R.IsTrans] (α β : HyBBIFormula K N) :
    (sepIndivUnit α β).ValidOnFrame (ResourceFrame.ofStrictRootedPreorder R) := by
  intro v ρ r
  simp only [sepIndivUnit_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
    HyBBIFormula.forces_unitI, HyBBIFormula.forces_sepConj,
    ResourceFrame.ofStrictRootedPreorder_e, ResourceFrame.ofStrictRootedPreorder_rel]
  rintro ⟨rfl, r₁, r₂, hrel, hα, _⟩
  rcases hrel with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨hne₁, _, h₁, _⟩
  · exact hα
  · exact hα
  · cases r₁ with
    | none => exact False.elim (hne₁ rfl)
    | some _ => exact False.elim h₁

/-- Every instance of `sepIndivUnitNom` is valid on `ResourceFrame.ofStrictRootedPreorder R`. -/
theorem validOnFrame_sepIndivUnitNom_ofStrictRootedPreorder {K : Type u} {N : Type v} {W : Type w}
    (R : SetRel W W) [R.IsRefl] [R.IsTrans] (l₁ l₂ : N) :
    (sepIndivUnitNom (K := K) l₁ l₂).ValidOnFrame (ResourceFrame.ofStrictRootedPreorder R) := by
  intro v ρ r
  simp only [sepIndivUnitNom_def, HyBBIFormula.forces_imp, HyBBIFormula.forces_and,
    HyBBIFormula.forces_unitI, HyBBIFormula.forces_sepConj, HyBBIFormula.forces_nom,
    ResourceFrame.ofStrictRootedPreorder_e, ResourceFrame.ofStrictRootedPreorder_rel]
  rintro ⟨rfl, r₁, r₂, hrel, rfl, rfl⟩
  rcases hrel with ⟨h, _⟩ | ⟨_, h⟩ | ⟨hne, _, h₁, _⟩
  · exact h
  · exact h
  · cases hρ : ρ l₁ with
    | none => exact False.elim (hne hρ)
    | some _ =>
      rw [hρ] at h₁
      exact False.elim h₁

/-- Unconditional hybrid embedding equivalence for `sepDiv` (`Divisibility`) under
`[Infinite N]`. -/
theorem hybrid_embedding_iff_sepDiv {K : Type u} {N : Type v} [Infinite N]
    (α : HyModalFormula K N) :
    HyS4ExtDerives ({hyToModal (sepDiv : HyBBIFormula K N)} : Set (HyModalFormula K N)) α ↔
      HyBBIExtDerives ({sepDiv} : Set (HyBBIFormula K N)) (hyToBBI α) :=
  hy_embedding_iff_of_validOnStrictRootedPreorder obs_6_2_sepDiv
    (fun _W R _ _ ↦ validOnFrame_sepDiv_ofStrictRootedPreorder R) α

/-- Unconditional hybrid embedding equivalence for `sepIndivUnit` (`Indivisible Units`) under
`[Infinite N]`. -/
theorem hybrid_embedding_iff_sepIndivUnit {K : Type u} {N : Type v} [Infinite N]
    (β₁ β₂ : HyBBIFormula K N) (α : HyModalFormula K N) :
    HyS4ExtDerives ({hyToModal (sepIndivUnit β₁ β₂)} : Set (HyModalFormula K N)) α ↔
      HyBBIExtDerives ({sepIndivUnit β₁ β₂} : Set (HyBBIFormula K N)) (hyToBBI α) :=
  hy_embedding_iff_of_validOnStrictRootedPreorder (obs_6_2_sepIndivUnit β₁ β₂)
    (fun _W R _ _ ↦ validOnFrame_sepIndivUnit_ofStrictRootedPreorder R β₁ β₂) α

/-- Unconditional hybrid embedding equivalence for `sepIndivUnitNom` (`Indivisible Units`,
nominal schema) under `[Infinite N]`. -/
theorem hybrid_embedding_iff_sepIndivUnitNom {K : Type u} {N : Type v} [Infinite N]
    (l₁ l₂ : N) (α : HyModalFormula K N) :
    HyS4ExtDerives ({hyToModal (sepIndivUnitNom (K := K) l₁ l₂)} : Set (HyModalFormula K N)) α ↔
      HyBBIExtDerives ({sepIndivUnitNom l₁ l₂} : Set (HyBBIFormula K N)) (hyToBBI α) :=
  hy_embedding_iff_of_validOnStrictRootedPreorder (obs_6_2_sepIndivUnitNom l₁ l₂)
    (fun _W R _ _ ↦ validOnFrame_sepIndivUnitNom_ofStrictRootedPreorder R l₁ l₂) α

/-- Extended embedding translation $t(-) : \mathcal{L}_{\mathcal{H}(@, \downarrow)} \to
\mathcal{L}_{\mathbf{HyBBI}(\downarrow)}$. -/
@[expose, nolint defsWithUnderscore]
def hyBindToBBI {K : Type u} {N : Type v} :
    HyBindModalFormula K N → HyBindBBIFormula K N
  | .var k => .var k
  | .nom i => .nom i
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (hyBindToBBI φ).and (hyBindToBBI ψ)
  | .or φ ψ => (hyBindToBBI φ).or (hyBindToBBI ψ)
  | .neg φ => (hyBindToBBI φ).neg
  | .box φ => HyBindBBIFormula.magicWand .top (hyBindToBBI φ)
  | .dia φ => HyBindBBIFormula.septraction .top (hyBindToBBI φ)
  | .at i φ => HyBindBBIFormula.at i (hyBindToBBI φ)
  | .bind i φ => HyBindBBIFormula.bind i (hyBindToBBI φ)

@[simp] lemma hyBindToBBI_var {K : Type u} {N : Type v} (k : K) :
    hyBindToBBI (HyBindModalFormula.var k : HyBindModalFormula K N) = .var k := rfl
@[simp] lemma hyBindToBBI_nom {K : Type u} {N : Type v} (i : N) :
    hyBindToBBI (HyBindModalFormula.nom i : HyBindModalFormula K N) = .nom i := rfl
@[simp] lemma hyBindToBBI_top {K : Type u} {N : Type v} :
    hyBindToBBI (.top : HyBindModalFormula K N) = .top := rfl
@[simp] lemma hyBindToBBI_bot {K : Type u} {N : Type v} :
    hyBindToBBI (.bot : HyBindModalFormula K N) = .bot := rfl
@[simp] lemma hyBindToBBI_and {K : Type u} {N : Type v} (φ ψ : HyBindModalFormula K N) :
    hyBindToBBI (φ.and ψ) = (hyBindToBBI φ).and (hyBindToBBI ψ) := rfl
@[simp] lemma hyBindToBBI_or {K : Type u} {N : Type v} (φ ψ : HyBindModalFormula K N) :
    hyBindToBBI (φ.or ψ) = (hyBindToBBI φ).or (hyBindToBBI ψ) := rfl
@[simp] lemma hyBindToBBI_neg {K : Type u} {N : Type v} (φ : HyBindModalFormula K N) :
    hyBindToBBI φ.neg = (hyBindToBBI φ).neg := rfl
@[simp] lemma hyBindToBBI_box {K : Type u} {N : Type v} (φ : HyBindModalFormula K N) :
    hyBindToBBI φ.box = HyBindBBIFormula.magicWand .top (hyBindToBBI φ) := rfl
@[simp] lemma hyBindToBBI_dia {K : Type u} {N : Type v} (φ : HyBindModalFormula K N) :
    hyBindToBBI φ.dia = HyBindBBIFormula.septraction .top (hyBindToBBI φ) := rfl
@[simp] lemma hyBindToBBI_at {K : Type u} {N : Type v} (i : N) (φ : HyBindModalFormula K N) :
    hyBindToBBI (.at i φ) = .at i (hyBindToBBI φ) := rfl
@[simp] lemma hyBindToBBI_bind {K : Type u} {N : Type v} (i : N) (φ : HyBindModalFormula K N) :
    hyBindToBBI (.bind i φ) = .bind i (hyBindToBBI φ) := rfl
@[simp] lemma hyBindToBBI_imp {K : Type u} {N : Type v} (φ ψ : HyBindModalFormula K N) :
    hyBindToBBI (φ.imp ψ) = (hyBindToBBI φ).imp (hyBindToBBI ψ) := rfl

/-- Extended reverse translation $[-]' : \mathcal{L}_{\mathbf{HyBBI}(\downarrow)} \to
\mathcal{L}_{\mathcal{H}(@, \downarrow)}$. -/
@[expose, nolint defsWithUnderscore]
def hyBindToModal {K : Type u} {N : Type v} :
    HyBindBBIFormula K N → HyBindModalFormula K N
  | .var k => .var k
  | .nom i => .nom i
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (hyBindToModal φ).and (hyBindToModal ψ)
  | .or φ ψ => (hyBindToModal φ).or (hyBindToModal ψ)
  | .neg φ => (hyBindToModal φ).neg
  | .unitI => .top
  | .sepConj φ ψ => (hyBindToModal φ).and (hyBindToModal ψ)
  | .magicWand φ ψ => (hyBindToModal φ).imp (((hyBindToModal ψ).box).or (hyBindToModal ψ))
  | .at i φ => HyBindModalFormula.at i (hyBindToModal φ)
  | .bind i φ => HyBindModalFormula.bind i (hyBindToModal φ)

@[simp] lemma hyBindToModal_var {K : Type u} {N : Type v} (k : K) :
    hyBindToModal (HyBindBBIFormula.var k : HyBindBBIFormula K N) = .var k := rfl
@[simp] lemma hyBindToModal_nom {K : Type u} {N : Type v} (i : N) :
    hyBindToModal (HyBindBBIFormula.nom i : HyBindBBIFormula K N) = .nom i := rfl
@[simp] lemma hyBindToModal_top {K : Type u} {N : Type v} :
    hyBindToModal (.top : HyBindBBIFormula K N) = .top := rfl
@[simp] lemma hyBindToModal_bot {K : Type u} {N : Type v} :
    hyBindToModal (.bot : HyBindBBIFormula K N) = .bot := rfl
@[simp] lemma hyBindToModal_unitI {K : Type u} {N : Type v} :
    hyBindToModal (.unitI : HyBindBBIFormula K N) = .top := rfl
@[simp] lemma hyBindToModal_and {K : Type u} {N : Type v} (φ ψ : HyBindBBIFormula K N) :
    hyBindToModal (φ.and ψ) = (hyBindToModal φ).and (hyBindToModal ψ) := rfl
@[simp] lemma hyBindToModal_or {K : Type u} {N : Type v} (φ ψ : HyBindBBIFormula K N) :
    hyBindToModal (φ.or ψ) = (hyBindToModal φ).or (hyBindToModal ψ) := rfl
@[simp] lemma hyBindToModal_neg {K : Type u} {N : Type v} (φ : HyBindBBIFormula K N) :
    hyBindToModal φ.neg = (hyBindToModal φ).neg := rfl
@[simp] lemma hyBindToModal_sepConj {K : Type u} {N : Type v} (φ ψ : HyBindBBIFormula K N) :
    hyBindToModal (φ.sepConj ψ) = (hyBindToModal φ).and (hyBindToModal ψ) := rfl
@[simp] lemma hyBindToModal_magicWand {K : Type u} {N : Type v} (φ ψ : HyBindBBIFormula K N) :
    hyBindToModal (φ.magicWand ψ) =
      (hyBindToModal φ).imp (((hyBindToModal ψ).box).or (hyBindToModal ψ)) := rfl
@[simp] lemma hyBindToModal_at {K : Type u} {N : Type v} (i : N) (φ : HyBindBBIFormula K N) :
    hyBindToModal (.at i φ) = .at i (hyBindToModal φ) := rfl
@[simp] lemma hyBindToModal_bind {K : Type u} {N : Type v} (i : N) (φ : HyBindBBIFormula K N) :
    hyBindToModal (.bind i φ) = .bind i (hyBindToModal φ) := rfl
@[simp] lemma hyBindToModal_imp {K : Type u} {N : Type v} (φ ψ : HyBindBBIFormula K N) :
    hyBindToModal (φ.imp ψ) = (hyBindToModal φ).imp (hyBindToModal ψ) := rfl

/-- Exact semantic bridge for `hyBindToBBI` over $\mathcal{H}(@, \downarrow)$ on any
`ResourceFrame M`. -/
theorem forces_hyBindToBBI_iff_satisfies_inducedS4Rel {K : Type u} {N : Type v} {M : Type w}
    (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ : HyBindModalFormula K N) :
    (hyBindToBBI φ).Forces F v ρ r ↔ φ.Satisfies F.inducedS4Rel v ρ r := by
  classical
  induction φ generalizing ρ r with
  | var _ | nom _ | top | bot => rfl
  | and _ _ ih1 ih2 => simp [ih1 ρ r, ih2 ρ r]
  | or _ _ ih1 ih2 => simp [ih1 ρ r, ih2 ρ r]
  | neg _ ih => simp [ih ρ r]
  | box φ ih =>
    simp only [hyBindToBBI_box, HyBindBBIFormula.forces_magicWand, HyBindBBIFormula.forces_top,
      HyBindModalFormula.satisfies_box, ResourceFrame.mem_inducedS4Rel_iff]
    exact ⟨fun h v ⟨r', hr'⟩ ↦ (ih ρ v).mp (h r' v ((F.commutativity r' r v).mp hr') trivial),
      fun h r₁ r₂ hr₁ _ ↦ (ih ρ r₂).mpr (h r₂ ⟨r₁, (F.commutativity r r₁ r₂).mp hr₁⟩)⟩
  | dia φ ih =>
    simp only [hyBindToBBI_dia, HyBindBBIFormula.forces_septraction, HyBindBBIFormula.forces_top,
      HyBindModalFormula.satisfies_dia, ResourceFrame.mem_inducedS4Rel_iff]
    exact ⟨fun ⟨r₁, r₂, hr, _, hφ⟩ ↦ ⟨r₂, ⟨r₁, (F.commutativity r r₁ r₂).mp hr⟩,
        (ih ρ r₂).mp hφ⟩,
      fun ⟨v, ⟨r₁, hr₁⟩, hφ⟩ ↦ ⟨r₁, v, (F.commutativity r₁ r v).mp hr₁, trivial, (ih ρ v).mpr hφ⟩⟩
  | «at» i _ ih =>
    simp only [hyBindToBBI_at, HyBindBBIFormula.forces_at, HyBindModalFormula.satisfies_at]
    exact ih ρ (ρ i)
  | bind i _ ih =>
    simp only [hyBindToBBI_bind, HyBindBBIFormula.forces_bind, HyBindModalFormula.satisfies_bind]
    exact ih (Function.update ρ i r) r

/-- The reverse translation `[sepCrossSplit a b c d ac ad bc bd]'` of the `Cross-split`
binder axiom is valid on every hybrid Kripke frame `(W, R)`. -/
theorem obs_6_2_crossSplit_validOnFrame {K : Type u} {N : Type v} {W : Type w}
    (R : SetRel W W) (a b c d ac ad bc bd : N) :
    (hyBindToModal (sepCrossSplit (K := K) a b c d ac ad bc bd)).ValidOnFrame R := by
  classical
  intro V ρ w
  simp only [sepCrossSplit_def, hyBindToModal_imp, hyBindToModal_and, hyBindToModal_sepConj,
    hyBindToModal_nom, hyBindToModal_at, hyBindToModal_top, hyBindToModal_bind,
    HyBindModalFormula.satisfies_imp, HyBindModalFormula.satisfies_and,
    HyBindModalFormula.satisfies_nom, HyBindModalFormula.satisfies_at,
    HyBindModalFormula.satisfies_top, HyBindModalFormula.satisfies_bind]
  rintro ⟨⟨rfl, hba⟩, ⟨hca, hda⟩⟩
  simp [Function.update_apply, hba, hca, hda]

end Observation62AndBinderExtension

end Papers.arxiv_2608_07203
