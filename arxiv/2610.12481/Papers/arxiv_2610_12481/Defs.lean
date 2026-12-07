module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Abror Khudoyberdiyev, Zarina
Shermatova,
"Quasi-derivations of Block Lie algebras $\mathcal{B}(q)$",
arXiv:2610.12481 (v2), https://arxiv.org/abs/2610.12481.
Original paper copyright (c) 2026 the author(s), licensed under CC0 1.0
(https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
(see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Lie.QuasiDerivation
public import PaperLib.Algebra.TransposedPoisson.DeltaPoisson

/-!
# Derivations, Quasi-Derivations, and Transposed $\delta$-Poisson Structures on Lie Algebras

Thin spine recalling the general Lie-algebraic and transposed $\delta$-Poisson notions from
Section 1.1 and Section 2.4 of `arXiv:2610.12481v2` (`QdBq.tex`)
out of `PaperLib.Algebra.Lie.QuasiDerivation` and
`PaperLib.Algebra.TransposedPoisson.DeltaPoisson`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12481

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section GeneralLie

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable (R L) in
/-- The Lie subalgebra of inner derivations `Inn(L)` of `L`. -/
abbrev innLieSubalgebra : LieSubalgebra R (Module.End R L) := LieAlgebra.innLieSubalgebra R L
theorem mem_innLieSubalgebra_iff {f : Module.End R L} :
    f ∈ innLieSubalgebra R L ↔ ∃ x : L, ad R L x = f := LieAlgebra.mem_innLieSubalgebra_iff
theorem ad_mem_innLieSubalgebra (x : L) : ad R L x ∈ innLieSubalgebra R L :=
  LieAlgebra.ad_mem_innLieSubalgebra x

variable (R L) in
/-- The Lie subalgebra of derivations `Der(L)` of `L`. -/
abbrev derLieSubalgebra : LieSubalgebra R (Module.End R L) := LieAlgebra.derLieSubalgebra R L
theorem mem_derLieSubalgebra_iff {D : Module.End R L} :
    D ∈ derLieSubalgebra R L ↔ ∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ :=
  LieAlgebra.mem_derLieSubalgebra_iff
theorem derLieSubalgebra_toSubmodule_eq_deltaDerivationSubmodule_one :
    (derLieSubalgebra R L).toSubmodule = deltaDerivationSubmodule R L (1 : R) :=
  LieAlgebra.derLieSubalgebra_toSubmodule_eq_deltaDerivationSubmodule_one
variable (R L) in
/-- Canonical Lie algebra isomorphism between `derLieSubalgebra R L` and `LieDerivation R L L`. -/
abbrev derLieSubalgebraEquivLieDerivation : derLieSubalgebra R L ≃ₗ⁅R⁆ LieDerivation R L L :=
  LieAlgebra.derLieSubalgebraEquivLieDerivation R L
@[simp] theorem derLieSubalgebraEquivLieDerivation_apply (D : derLieSubalgebra R L) (x : L) :
    derLieSubalgebraEquivLieDerivation R L D x = D.1 x :=
  LieAlgebra.derLieSubalgebraEquivLieDerivation_apply D x
@[simp] theorem derLieSubalgebraEquivLieDerivation_symm_apply (D : LieDerivation R L L) (x : L) :
    ((derLieSubalgebraEquivLieDerivation R L).symm D : Module.End R L) x = D x :=
  LieAlgebra.derLieSubalgebraEquivLieDerivation_symm_apply D x
theorem innLieSubalgebra_le_derLieSubalgebra : innLieSubalgebra R L ≤ derLieSubalgebra R L :=
  LieAlgebra.innLieSubalgebra_le_derLieSubalgebra

/-- `f` is a generalized derivation of `L` with companion maps `f'` and `f''`. -/
abbrev IsGeneralizedDerivationWith (f f' f'' : Module.End R L) : Prop :=
  LieAlgebra.IsGeneralizedDerivationWith f f' f''
theorem isGeneralizedDerivationWith_def (f f' f'' : Module.End R L) :
    IsGeneralizedDerivationWith f f' f'' = ∀ x y : L, ⁅f x, y⁆ + ⁅x, f' y⁆ = f'' ⁅x, y⁆ :=
  LieAlgebra.isGeneralizedDerivationWith_def f f' f''
theorem isGeneralizedDerivationWith_iff {f f' f'' : Module.End R L} :
    IsGeneralizedDerivationWith f f' f'' ↔ ∀ x y : L, ⁅f x, y⁆ + ⁅x, f' y⁆ = f'' ⁅x, y⁆ :=
  LieAlgebra.isGeneralizedDerivationWith_iff

/-- `f` is a generalized derivation of `L`. -/
abbrev IsGeneralizedDerivation (f : Module.End R L) : Prop := LieAlgebra.IsGeneralizedDerivation R f
theorem isGeneralizedDerivation_def (f : Module.End R L) :
    IsGeneralizedDerivation f = ∃ f' f'' : Module.End R L, IsGeneralizedDerivationWith f f' f'' :=
  propext LieAlgebra.isGeneralizedDerivation_iff
theorem isGeneralizedDerivation_iff {f : Module.End R L} :
    IsGeneralizedDerivation f ↔ ∃ f' f'' : Module.End R L, IsGeneralizedDerivationWith f f' f'' :=
  LieAlgebra.isGeneralizedDerivation_iff

/-- `f` is a quasi-derivation of `L` with related map `f'`. -/
abbrev IsQuasiDerivationWith (f f' : Module.End R L) : Prop := LieAlgebra.IsQuasiDerivationWith f f'
theorem isQuasiDerivationWith_def (f f' : Module.End R L) :
    IsQuasiDerivationWith f f' = ∀ x y : L, ⁅f x, y⁆ + ⁅x, f y⁆ = f' ⁅x, y⁆ :=
  LieAlgebra.isQuasiDerivationWith_def f f'
theorem isQuasiDerivationWith_iff {f f' : Module.End R L} :
    IsQuasiDerivationWith f f' ↔ ∀ x y : L, ⁅f x, y⁆ + ⁅x, f y⁆ = f' ⁅x, y⁆ :=
  LieAlgebra.isQuasiDerivationWith_iff

/-- `f` is a quasi-derivation of `L`. -/
abbrev IsQuasiDerivation (f : Module.End R L) : Prop := LieAlgebra.IsQuasiDerivation f
theorem isQuasiDerivation_def (f : Module.End R L) :
    IsQuasiDerivation f = ∃ f' : Module.End R L, IsQuasiDerivationWith f f' :=
  LieAlgebra.isQuasiDerivation_def f
theorem isQuasiDerivation_iff {f : Module.End R L} :
    IsQuasiDerivation f ↔ ∃ f' : Module.End R L, IsQuasiDerivationWith f f' :=
  LieAlgebra.isQuasiDerivation_iff

theorem isGeneralizedDerivationWith_smul_iff (δ : R) (φ : Module.End R L) :
    IsGeneralizedDerivationWith (δ • φ) (δ • φ) φ ↔ IsDeltaDerivation δ φ :=
  LieAlgebra.isGeneralizedDerivationWith_smul_iff δ φ
theorem IsQuasiDerivationWith.isGeneralizedDerivationWith {f f' : Module.End R L}
    (hf : IsQuasiDerivationWith f f') : IsGeneralizedDerivationWith f f f' := hf
theorem IsQuasiDerivation.isGeneralizedDerivation {f : Module.End R L} (hf : IsQuasiDerivation f) :
    IsGeneralizedDerivation f := LieAlgebra.IsQuasiDerivation.isGeneralizedDerivation hf
theorem isQuasiDerivationWith_id :
    IsQuasiDerivationWith (LinearMap.id : Module.End R L) ((2 : R) • LinearMap.id) :=
  LieAlgebra.isQuasiDerivationWith_id
theorem isQuasiDerivation_id : IsQuasiDerivation (LinearMap.id : Module.End R L) :=
  LieAlgebra.isQuasiDerivation_id
theorem IsQuasiDerivationWith.add {f₁ f₁' f₂ f₂' : Module.End R L}
    (h₁ : IsQuasiDerivationWith f₁ f₁') (h₂ : IsQuasiDerivationWith f₂ f₂') :
    IsQuasiDerivationWith (f₁ + f₂) (f₁' + f₂') := LieAlgebra.IsQuasiDerivationWith.add h₁ h₂
theorem IsQuasiDerivationWith.smul (r : R) {f f' : Module.End R L}
    (hf : IsQuasiDerivationWith f f') : IsQuasiDerivationWith (r • f) (r • f') :=
  LieAlgebra.IsQuasiDerivationWith.smul r hf
theorem IsQuasiDerivationWith.neg {f f' : Module.End R L} (hf : IsQuasiDerivationWith f f') :
    IsQuasiDerivationWith (-f) (-f') := LieAlgebra.IsQuasiDerivationWith.neg hf
theorem IsQuasiDerivationWith.sub {f₁ f₁' f₂ f₂' : Module.End R L}
    (h₁ : IsQuasiDerivationWith f₁ f₁') (h₂ : IsQuasiDerivationWith f₂ f₂') :
    IsQuasiDerivationWith (f₁ - f₂) (f₁' - f₂') := LieAlgebra.IsQuasiDerivationWith.sub h₁ h₂
theorem IsGeneralizedDerivationWith.commutator {f₁ f₁' f₁'' f₂ f₂' f₂'' : Module.End R L}
    (h₁ : IsGeneralizedDerivationWith f₁ f₁' f₁'') (h₂ : IsGeneralizedDerivationWith f₂ f₂' f₂'') :
    IsGeneralizedDerivationWith ⁅f₁, f₂⁆ ⁅f₁', f₂'⁆ ⁅f₁'', f₂''⁆ :=
  LieAlgebra.IsGeneralizedDerivationWith.commutator h₁ h₂
theorem IsQuasiDerivationWith.commutator {f₁ f₁' f₂ f₂' : Module.End R L}
    (h₁ : IsQuasiDerivationWith f₁ f₁') (h₂ : IsQuasiDerivationWith f₂ f₂') :
    IsQuasiDerivationWith ⁅f₁, f₂⁆ ⁅f₁', f₂'⁆ := LieAlgebra.IsQuasiDerivationWith.commutator h₁ h₂

variable (R L) in
/-- The Lie subalgebra of generalized derivations `GDer(L)` of `L`. -/
abbrev gderLieSubalgebra : LieSubalgebra R (Module.End R L) := LieAlgebra.gderLieSubalgebra R L
theorem mem_gderLieSubalgebra_iff {f : Module.End R L} :
    f ∈ gderLieSubalgebra R L ↔ IsGeneralizedDerivation f := LieAlgebra.mem_gderLieSubalgebra_iff
variable (R L) in
/-- The Lie subalgebra of quasi-derivations `QDer(L)` of `L`. -/
abbrev qderLieSubalgebra : LieSubalgebra R (Module.End R L) := LieAlgebra.qderLieSubalgebra R L
theorem mem_qderLieSubalgebra_iff {f : Module.End R L} :
    f ∈ qderLieSubalgebra R L ↔ IsQuasiDerivation f := LieAlgebra.mem_qderLieSubalgebra_iff
theorem qderLieSubalgebra_le_gderLieSubalgebra : qderLieSubalgebra R L ≤ gderLieSubalgebra R L :=
  LieAlgebra.qderLieSubalgebra_le_gderLieSubalgebra
theorem derLieSubalgebra_le_qderLieSubalgebra : derLieSubalgebra R L ≤ qderLieSubalgebra R L :=
  LieAlgebra.derLieSubalgebra_le_qderLieSubalgebra

variable (R L) in
/-- The linear span `Der_{[δ]}(L)` of all `δ`-derivations of `L` with `δ ≠ 0`. -/
abbrev deltaDerivationSpanSubmodule : Submodule R (Module.End R L) :=
  LieAlgebra.deltaDerivationSpanSubmodule R L
theorem deltaDerivationSpanSubmodule_def : deltaDerivationSpanSubmodule R L =
    ⨆ (δ : R) (_ : δ ≠ 0), deltaDerivationSubmodule R L δ :=
      LieAlgebra.deltaDerivationSpanSubmodule_def
theorem deltaDerivationSpanSubmodule_eq_span : deltaDerivationSpanSubmodule R L =
    Submodule.span R {φ : Module.End R L | ∃ δ : R, δ ≠ 0 ∧ IsDeltaDerivation δ φ} :=
  LieAlgebra.deltaDerivationSpanSubmodule_eq_span
theorem mem_deltaDerivationSpanSubmodule_of_ne_zero {δ : R} (hδ : δ ≠ 0) {φ : Module.End R L}
    (hφ : IsDeltaDerivation δ φ) : φ ∈ deltaDerivationSpanSubmodule R L :=
  LieAlgebra.mem_deltaDerivationSpanSubmodule_of_ne_zero hδ hφ
theorem der_le_deltaDerivationSpan [Nontrivial R] :
    (derLieSubalgebra R L).toSubmodule ≤ deltaDerivationSpanSubmodule R L :=
  LieAlgebra.der_le_deltaDerivationSpan

variable (R L) in
/-- The centroid `Γ(L)` of `L`. -/
abbrev centroidSubmodule : Submodule R (Module.End R L) := LieAlgebra.centroidSubmodule R L
theorem mem_centroidSubmodule_iff {f : Module.End R L} :
    f ∈ centroidSubmodule R L ↔ ∀ x y : L, f ⁅x, y⁆ = ⁅f x, y⁆ ∧ f ⁅x, y⁆ = ⁅x, f y⁆ :=
  LieAlgebra.mem_centroidSubmodule_iff
variable (R L) in
/-- The quasicentroid `QC(L)` of `L`. -/
abbrev quasiCentroidSubmodule : Submodule R (Module.End R L) :=
  LieAlgebra.quasiCentroidSubmodule R L
theorem mem_quasiCentroidSubmodule_iff {f : Module.End R L} :
    f ∈ quasiCentroidSubmodule R L ↔ ∀ x y : L, ⁅f x, y⁆ = ⁅x, f y⁆ :=
  LieAlgebra.mem_quasiCentroidSubmodule_iff
theorem centroidSubmodule_le_quasiCentroidSubmodule :
    centroidSubmodule R L ≤ quasiCentroidSubmodule R L :=
  LieAlgebra.centroidSubmodule_le_quasiCentroidSubmodule
theorem centroidSubmodule_le_qder : centroidSubmodule R L ≤ (qderLieSubalgebra R L).toSubmodule :=
  LieAlgebra.centroidSubmodule_le_qder

variable (R L) in
/-- The submodule `Ann^Q(L)` of endomorphisms taking values in the center of `L`. -/
abbrev annQSubmodule : Submodule R (Module.End R L) := LieAlgebra.annQSubmodule R L
theorem mem_annQSubmodule_iff {g : Module.End R L} :
    g ∈ annQSubmodule R L ↔ ∀ x : L, g x ∈ center R L := LieAlgebra.mem_annQSubmodule_iff
theorem isQuasiDerivationWith_zero_of_mem_annQSubmodule {g : Module.End R L}
    (hg : g ∈ annQSubmodule R L) : IsQuasiDerivationWith g 0 :=
  LieAlgebra.isQuasiDerivationWith_zero_of_mem_annQSubmodule hg
theorem annQSubmodule_le_quasiCentroidSubmodule : annQSubmodule R L ≤ quasiCentroidSubmodule R L :=
  LieAlgebra.annQSubmodule_le_quasiCentroidSubmodule
theorem annQSubmodule_le_qder : annQSubmodule R L ≤ (qderLieSubalgebra R L).toSubmodule :=
  LieAlgebra.annQSubmodule_le_qder

/-- `φ` is a nontrivial `δ`-derivation of `L` (`φ ≠ 0`, `δ ∉ {0, 1}`, `φ ∉ ⟨id⟩`). -/
abbrev IsNontrivialDeltaDerivation (δ : R) (φ : Module.End R L) : Prop :=
  LieAlgebra.IsNontrivialDeltaDerivation δ φ
theorem isNontrivialDeltaDerivation_def (δ : R) (φ : Module.End R L) :
    IsNontrivialDeltaDerivation δ φ = (IsDeltaDerivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧
      φ ∉ Submodule.span R {(LinearMap.id : Module.End R L)}) :=
  LieAlgebra.isNontrivialDeltaDerivation_def δ φ
theorem isNontrivialDeltaDerivation_iff {δ : R} {φ : Module.End R L} :
    IsNontrivialDeltaDerivation δ φ ↔ IsDeltaDerivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧
      φ ∉ Submodule.span R {(LinearMap.id : Module.End R L)} :=
  LieAlgebra.isNontrivialDeltaDerivation_iff

/-- `φ` is a `δ`-biderivation of `L`. -/
abbrev IsDeltaBiderivation (δ : R) (φ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  LieAlgebra.IsDeltaBiderivation δ φ
theorem isDeltaBiderivation_def (δ : R) (φ : L →ₗ[R] L →ₗ[R] L) :
    IsDeltaBiderivation δ φ = ((∀ x y z : L, φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆)) ∧
      (∀ x y z : L, φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆))) :=
  LieAlgebra.isDeltaBiderivation_def δ φ
theorem isDeltaBiderivation_iff {δ : R} {φ : L →ₗ[R] L →ₗ[R] L} :
    IsDeltaBiderivation δ φ ↔ (∀ x y z : L, φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆)) ∧
      (∀ x y z : L, φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆)) :=
        LieAlgebra.isDeltaBiderivation_iff
theorem IsDeltaBiderivation.isDeltaDerivation_left {δ : R} {φ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsDeltaBiderivation δ φ) (x : L) : IsDeltaDerivation δ (φ x) :=
  LieAlgebra.IsDeltaBiderivation.isDeltaDerivation_left hφ x
theorem IsDeltaBiderivation.isDeltaDerivation_right {δ : R} {φ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsDeltaBiderivation δ φ) (z : L) : IsDeltaDerivation δ (φ.flip z) :=
  LieAlgebra.IsDeltaBiderivation.isDeltaDerivation_right hφ z
theorem isDeltaBiderivation_iff_forall_left_right {δ : R} {φ : L →ₗ[R] L →ₗ[R] L} :
    IsDeltaBiderivation δ φ ↔ (∀ x : L, IsDeltaDerivation δ (φ x)) ∧
      (∀ z : L, IsDeltaDerivation δ (φ.flip z)) :=
        LieAlgebra.isDeltaBiderivation_iff_forall_left_right
variable (R L) in
/-- The Lie bracket of `L` viewed as an `R`-bilinear map `L →ₗ[R] L →ₗ[R] L`. -/
abbrev lieBracketBilin : L →ₗ[R] L →ₗ[R] L := lieBracketBilinearMap R L
@[simp] theorem lieBracketBilin_apply (x y : L) : lieBracketBilin R L x y = ⁅x, y⁆ :=
  lieBracketBilinearMap_apply x y
/-- `φ` is a nontrivial `δ`-biderivation of `L` (`φ ≠ 0`, `δ ∉ {0, 1}`, not a bracket multiple). -/
abbrev IsNontrivialDeltaBiderivation (δ : R) (φ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  LieAlgebra.IsNontrivialDeltaBiderivation δ φ
theorem isNontrivialDeltaBiderivation_def (δ : R) (φ : L →ₗ[R] L →ₗ[R] L) :
    IsNontrivialDeltaBiderivation δ φ = (IsDeltaBiderivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧
      ∀ c : R, φ ≠ c • lieBracketBilin R L) := LieAlgebra.isNontrivialDeltaBiderivation_def δ φ
theorem isNontrivialDeltaBiderivation_iff {δ : R} {φ : L →ₗ[R] L →ₗ[R] L} :
    IsNontrivialDeltaBiderivation δ φ ↔ IsDeltaBiderivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧
      ∀ c : R, φ ≠ c • lieBracketBilin R L := LieAlgebra.isNontrivialDeltaBiderivation_iff

/-- `mul` defines a transposed `δ`-Poisson structure on the Lie algebra `L`. -/
abbrev IsTransposedDeltaPoissonMul (δ : R) (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  LieAlgebra.IsTransposedDeltaPoissonMul δ mul
theorem isTransposedDeltaPoissonMul_def (δ : R) (mul : L →ₗ[R] L →ₗ[R] L) :
    IsTransposedDeltaPoissonMul δ mul = ((∀ x y : L, mul x y = mul y x) ∧
      (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x y z : L, mul x ⁅y, z⁆ = δ • (⁅mul x y, z⁆ + ⁅y, mul x z⁆))) :=
  LieAlgebra.isTransposedDeltaPoissonMul_def δ mul
theorem isTransposedDeltaPoissonMul_iff {δ : R} {mul : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedDeltaPoissonMul δ mul ↔ (∀ x y : L, mul x y = mul y x) ∧
      (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x y z : L, mul x ⁅y, z⁆ = δ • (⁅mul x y, z⁆ + ⁅y, mul x z⁆)) :=
  LieAlgebra.isTransposedDeltaPoissonMul_iff
/-- `mul` defines a nontrivial transposed `δ`-Poisson structure on `L` (both products nonzero). -/
abbrev IsNontrivialTransposedDeltaPoissonMul (δ : R) (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  LieAlgebra.IsNontrivialTransposedDeltaPoissonMul δ mul
theorem isNontrivialTransposedDeltaPoissonMul_def (δ : R) (mul : L →ₗ[R] L →ₗ[R] L) :
    IsNontrivialTransposedDeltaPoissonMul δ mul =
      (IsTransposedDeltaPoissonMul δ mul ∧ mul ≠ 0 ∧ ∃ x y : L, ⁅x, y⁆ ≠ 0) :=
  LieAlgebra.isNontrivialTransposedDeltaPoissonMul_def δ mul
theorem isNontrivialTransposedDeltaPoissonMul_iff {δ : R} {mul : L →ₗ[R] L →ₗ[R] L} :
    IsNontrivialTransposedDeltaPoissonMul δ mul ↔
      IsTransposedDeltaPoissonMul δ mul ∧ mul ≠ 0 ∧ ∃ x y : L, ⁅x, y⁆ ≠ 0 :=
  LieAlgebra.isNontrivialTransposedDeltaPoissonMul_iff
theorem IsTransposedDeltaPoissonMul.isDeltaDerivation_mulRight {δ : R}
    {mul : L →ₗ[R] L →ₗ[R] L} (h : IsTransposedDeltaPoissonMul δ mul) (z : L) :
    IsDeltaDerivation δ (mul.flip z) :=
  LieAlgebra.IsTransposedDeltaPoissonMul.isDeltaDerivation_mulRight h z
theorem isTransposedDeltaPoissonMul_iff_of_equiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {δ : R} {mul₁ : L →ₗ[R] L →ₗ[R] L} {mul₂ : L' →ₗ[R] L' →ₗ[R] L'}
    (e : TransposedPoissonEquiv mul₁ mul₂) :
    IsTransposedDeltaPoissonMul δ mul₁ ↔ IsTransposedDeltaPoissonMul δ mul₂ :=
  LieAlgebra.isTransposedDeltaPoissonMul_iff_of_equiv e

end GeneralLie

section FieldChain

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

theorem isQuasiDerivationWith_inv_smul_of_isDeltaDerivation {δ : K} (hδ : δ ≠ 0)
    {φ : Module.End K L} (hφ : IsDeltaDerivation δ φ) : IsQuasiDerivationWith φ (δ⁻¹ • φ) :=
  LieAlgebra.isQuasiDerivationWith_inv_smul_of_isDeltaDerivation hδ hφ
theorem deltaDerivationSpan_le_qder :
    deltaDerivationSpanSubmodule K L ≤ (qderLieSubalgebra K L).toSubmodule :=
  LieAlgebra.deltaDerivationSpan_le_qder
theorem not_isNontrivialTransposedDeltaPoissonMul_of_deltaDerivation_le_span_id {δ : K}
    (hder : deltaDerivationSubmodule K L δ ≤ Submodule.span K {(LinearMap.id : Module.End K L)})
    (mul : L →ₗ[K] L →ₗ[K] L) : ¬ IsNontrivialTransposedDeltaPoissonMul δ mul :=
  LieAlgebra.not_isNontrivialTransposedDeltaPoissonMul_of_deltaDerivation_le_span_id hder mul

end FieldChain

end Papers.arxiv_2610_12481
