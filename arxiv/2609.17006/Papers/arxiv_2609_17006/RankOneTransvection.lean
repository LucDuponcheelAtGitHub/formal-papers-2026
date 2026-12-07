module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ihechukwu Chinyere, "Unipotence of a double
   commutator with transvections", arXiv:2609.17006, https://arxiv.org/abs/2609.17006. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.GeneralLinearGroup.ScalarCenter
public import Mathlib.LinearAlgebra.Unimodular

import PaperLib.LinearAlgebra.End.RankOne
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent
import TauCeti.LinearAlgebra.Unimodular

/-!
# Rank-One Operators, Transvections, and Unipotence (`arXiv:2609.17006v2`)

This module formalizes the rank-one operator calculus, rank-one transvections, unimodular direction
vectors, standard-basis nonvanishing, and matrix unipotence from the opening sections of Ihechukwu
Chinyere, *Unipotence of a double commutator with transvections* (`arXiv:2609.17006v2`).

Rank-one operators $x \mapsto f(x) \cdot u$ are represented directly by Mathlib's
`LinearMap.smulRight f u` in `Module.End R V` and by `LinearMap.toMatrix' (f.smulRight u)` in
`Matrix m m R`. Both coordinate-free (`LinearMap.GeneralLinearGroup R V`) and matrix (`GL m R`)
formulations are provided and connected via `Matrix.GeneralLinearGroup.toLin`.

## Main declarations

- `Module.End.inv_mul_smulRight_mul`, `Module.End.mul_smulRight_mul_inv`: conjugation of a
  rank-one endomorphism $f \otimes u$ by an element $\sigma \in \mathrm{GL}_R(V)$ and its inverse.
- `Matrix.toMatrix'_smulRight_sq`, `Matrix.toMatrix'_smulRight_mul_toMatrix'_smulRight`,
  `Matrix.GeneralLinearGroup.inv_mul_toMatrix'_smulRight_mul`,
  `Matrix.GeneralLinearGroup.mul_toMatrix'_smulRight_mul_inv`: matrix counterparts of the
  quadratic, product, and general-linear conjugation identities for rank-one matrices.
- `LinearMap.GeneralLinearGroup.IsRankOneTransvection`,
  `Matrix.GeneralLinearGroup.IsRankOneTransvection`: rank-one transvections $\tau = 1 + f \otimes u$
  with $f(u) = 0$ and $f \otimes u \neq 0$, their characterization as nonidentity elements of
  `LinearEquiv.transvections`, and closure under inversion and conjugation.
- `Module.IsUnimodular.smulRight_ne_zero`, `LinearMap.GeneralLinearGroup.isUnimodular_apply`,
  `Matrix.GeneralLinearGroup.isUnimodular_mulVec_single`,
  `LinearMap.smulRight_single_one_ne_zero`, `LinearMap.smulRight_fin_single_one_ne_zero`:
  nonvanishing of rank-one operators along unimodular and standard-basis direction vectors, and
  preservation of unimodularity under general-linear automorphisms.
- `Matrix.GeneralLinearGroup.IsUnipotent`,
  `Matrix.GeneralLinearGroup.IsRankOneTransvection.isUnipotent`,
  `Matrix.GeneralLinearGroup.intFin3Shear01`,
  `Matrix.GeneralLinearGroup.not_isUnipotent_neg_one_int_fin3`: unipotent matrices in `GL m R`,
  unipotence of rank-one transvections, and concrete positive and negative witnesses in
  $\mathrm{GL}_3(\mathbb{Z})$.

## Source correspondence

- Definition `\label{def:rankone}` (`TrivTrans.tex`, line 104):
  modeled directly on `LinearMap.smulRight` in `Module.End R V` and `LinearMap.toMatrix'` in
  `Matrix m m R`.
- Lemma `\label{lem:rankone}` (`TrivTrans.tex`, lines 110–118):
  - parts (i) and (ii) on `Module.End`: `Module.End.smulRight_sq` and
    `Module.End.smulRight_mul_smulRight_eq_smul` (from `PaperLib.LinearAlgebra.End.RankOne`);
  - parts (iii) and (iv) on `Module.End`: `Module.End.inv_mul_smulRight_mul`,
    `Module.End.mul_smulRight_mul_inv`;
  - parts (i)–(iv) on `Matrix`: `Matrix.toMatrix'_smulRight_sq`,
    `Matrix.toMatrix'_smulRight_mul_toMatrix'_smulRight`,
    `Matrix.GeneralLinearGroup.inv_mul_toMatrix'_smulRight_mul`,
    `Matrix.GeneralLinearGroup.mul_toMatrix'_smulRight_mul_inv`.
- Definition `\label{def:transvection}` (`TrivTrans.tex`, line 126):
  `LinearMap.GeneralLinearGroup.IsRankOneTransvection`,
  `LinearMap.GeneralLinearGroup.isRankOneTransvection_def`,
  `LinearMap.GeneralLinearGroup.IsRankOneTransvection.ne_one`,
  `LinearMap.GeneralLinearGroup.not_isRankOneTransvection_one`,
  `LinearMap.GeneralLinearGroup.val_transvection_eq_one_add_smulRight`,
  `LinearMap.GeneralLinearGroup.val_transvection_inv_eq_one_sub_smulRight`,
  `LinearMap.GeneralLinearGroup.isRankOneTransvection_transvection`,
  `LinearMap.GeneralLinearGroup.isRankOneTransvection_iff_mem_transvections_and_ne_one`,
  `LinearMap.GeneralLinearGroup.IsRankOneTransvection.inv`,
  `LinearMap.GeneralLinearGroup.isRankOneTransvection_congrLinearEquiv_iff`,
  `LinearMap.GeneralLinearGroup.IsRankOneTransvection.conj`,
  `Matrix.GeneralLinearGroup.coe_toLin_symm`,
  `Matrix.GeneralLinearGroup.coe_toLin_symm_transvection`,
  `Matrix.GeneralLinearGroup.coe_toLin_symm_transvection_inv`,
  `Matrix.GeneralLinearGroup.IsRankOneTransvection`,
  `Matrix.GeneralLinearGroup.isRankOneTransvection_def`,
  `Matrix.GeneralLinearGroup.isRankOneTransvection_toLin_iff`,
  `Matrix.GeneralLinearGroup.isRankOneTransvection_toLin_symm_iff`,
  `Matrix.GeneralLinearGroup.isRankOneTransvection_toLin_symm_transvection`,
  `Matrix.GeneralLinearGroup.IsRankOneTransvection.ne_one`,
  `Matrix.GeneralLinearGroup.not_isRankOneTransvection_one`,
  `Matrix.GeneralLinearGroup.isRankOneTransvection_iff_mem_transvections_and_ne_one`,
  `Matrix.GeneralLinearGroup.IsRankOneTransvection.inv`,
  `Matrix.GeneralLinearGroup.IsRankOneTransvection.conj`.
- Remark `\label{rem:unimodular}` (`TrivTrans.tex`, line 129):
  `Module.IsUnimodular.smulRight_ne_zero`,
  `LinearMap.GeneralLinearGroup.isUnimodular_apply`,
  `Matrix.GeneralLinearGroup.isUnimodular_mulVec_single`.
- Lemma `\label{lem:standardbasis}` (`TrivTrans.tex`, line 135):
  `LinearMap.smulRight_single_one_ne_zero`,
  `LinearMap.smulRight_fin_single_one_ne_zero`.
- Definition `\label{def:unipotent}` (`TrivTrans.tex`, line 143):
  `LinearMap.GeneralLinearGroup.IsRankOneTransvection.isUnipotent`,
  `Matrix.GeneralLinearGroup.IsUnipotent`,
  `Matrix.GeneralLinearGroup.isUnipotent_def`,
  `Matrix.GeneralLinearGroup.isUnipotent_iff_toLin`,
  `Matrix.GeneralLinearGroup.isUnipotent_one`,
  `Matrix.GeneralLinearGroup.IsUnipotent.inv`,
  `Matrix.GeneralLinearGroup.IsUnipotent.conj`,
  `Matrix.GeneralLinearGroup.IsRankOneTransvection.isUnipotent`,
  `Matrix.GeneralLinearGroup.intFin3Shear01`,
  `Matrix.GeneralLinearGroup.intFin3Shear01_def`,
  `Matrix.GeneralLinearGroup.isRankOneTransvection_intFin3Shear01`,
  `Matrix.GeneralLinearGroup.isUnipotent_intFin3Shear01`,
  `Matrix.GeneralLinearGroup.not_isUnipotent_neg_one_int_fin3`.

-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_17006

/-! ### Conjugation and Multiplication of Rank-One Operators -/

namespace Module.End

section Semiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Conjugating a rank-one endomorphism $x \mapsto f(x) \cdot u$ on the left by $\sigma^{-1}$ and
on the right by $\sigma$ for $\sigma \in \mathrm{GL}_R(V)$ yields the rank-one endomorphism
associated to $f \circ \sigma$ and $\sigma^{-1}(u)$. -/
theorem inv_mul_smulRight_mul (u : V) (f : Module.Dual R V)
    (σ : LinearMap.GeneralLinearGroup R V) :
    (↑σ⁻¹ : Module.End R V) * f.smulRight u * (σ : Module.End R V) =
      (f ∘ₗ (σ : Module.End R V)).smulRight ((↑σ⁻¹ : Module.End R V) u) := by
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_smulRight,
    LinearMap.smulRight_comp]

/-- Conjugating a rank-one endomorphism $x \mapsto f(x) \cdot u$ on the left by $\sigma$ and on the
right by $\sigma^{-1}$ for $\sigma \in \mathrm{GL}_R(V)$ yields the rank-one endomorphism
associated to $f \circ \sigma^{-1}$ and $\sigma(u)$. -/
theorem mul_smulRight_mul_inv (u : V) (f : Module.Dual R V)
    (σ : LinearMap.GeneralLinearGroup R V) :
    (σ : Module.End R V) * f.smulRight u * (↑σ⁻¹ : Module.End R V) =
      (f ∘ₗ (↑σ⁻¹ : Module.End R V)).smulRight ((σ : Module.End R V) u) := by
  simpa using inv_mul_smulRight_mul u f σ⁻¹

end Semiring

end Module.End

namespace Matrix

section RankOneMatrix

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- Over a commutative ring $R$, the matrix of a rank-one operator $x \mapsto f(x) \cdot u$ on
$R^m$ satisfies $\mathrm{toMatrix}'(f \otimes u)^2 = f(u) \cdot \mathrm{toMatrix}'(f \otimes u)$. -/
theorem toMatrix'_smulRight_sq (u : m → R) (f : Module.Dual R (m → R)) :
    (LinearMap.toMatrix' (f.smulRight u)) ^ 2 = f u • LinearMap.toMatrix' (f.smulRight u) := by
  rw [sq, ← LinearMap.toMatrix'_mul, ← sq, Module.End.smulRight_sq, map_smul]

/-- Over a commutative ring $R$, the product of two rank-one matrices on $R^m$ satisfies
$\mathrm{toMatrix}'(f \otimes u) \cdot \mathrm{toMatrix}'(g \otimes v) =
f(v) \cdot \mathrm{toMatrix}'(g \otimes u)$. -/
theorem toMatrix'_smulRight_mul_toMatrix'_smulRight
    (u v : m → R) (f g : Module.Dual R (m → R)) :
    LinearMap.toMatrix' (f.smulRight u) * LinearMap.toMatrix' (g.smulRight v) =
      f v • LinearMap.toMatrix' (g.smulRight u) := by
  rw [← LinearMap.toMatrix'_mul, Module.End.smulRight_mul_smulRight_eq_smul, map_smul]

end RankOneMatrix

namespace GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup (toLin coe_toLin)

section RankOneConjugation

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- Conjugating a rank-one matrix $\mathrm{toMatrix}'(f \otimes u)$ on the left by $\sigma^{-1}$ and
on the right by $\sigma$ for $\sigma \in \mathrm{GL}_m(R)$ yields the matrix of
$(f \circ \sigma) \otimes (\sigma^{-1} u)$. -/
theorem inv_mul_toMatrix'_smulRight_mul (u : m → R) (f : Module.Dual R (m → R)) (σ : GL m R) :
    (↑σ⁻¹ : Matrix m m R) * LinearMap.toMatrix' (f.smulRight u) * (σ : Matrix m m R) =
      LinearMap.toMatrix'
        ((f ∘ₗ Matrix.mulVecLin (σ : Matrix m m R)).smulRight ((↑σ⁻¹ : Matrix m m R) *ᵥ u)) := by
  apply Matrix.toLin'.injective
  have hinv : Matrix.toLin' (↑σ⁻¹ : Matrix m m R) =
      (↑(toLin σ)⁻¹ : Module.End R (m → R)) := by
    rw [← map_inv, coe_toLin, Matrix.toLin'_apply']
  have hval : Matrix.toLin' (σ : Matrix m m R) =
      (toLin σ : Module.End R (m → R)) := by
    rw [coe_toLin, Matrix.toLin'_apply']
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix', ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    hinv, hval, Module.End.inv_mul_smulRight_mul]
  rfl

/-- Conjugating a rank-one matrix $\mathrm{toMatrix}'(f \otimes u)$ on the left by $\sigma$ and on
the right by $\sigma^{-1}$ for $\sigma \in \mathrm{GL}_m(R)$ yields the matrix of
$(f \circ \sigma^{-1}) \otimes (\sigma u)$. -/
theorem mul_toMatrix'_smulRight_mul_inv (u : m → R) (f : Module.Dual R (m → R)) (σ : GL m R) :
    (σ : Matrix m m R) * LinearMap.toMatrix' (f.smulRight u) * (↑σ⁻¹ : Matrix m m R) =
      LinearMap.toMatrix'
        ((f ∘ₗ Matrix.mulVecLin (↑σ⁻¹ : Matrix m m R)).smulRight ((σ : Matrix m m R) *ᵥ u)) := by
  simpa using inv_mul_toMatrix'_smulRight_mul u f σ⁻¹

end RankOneConjugation

end GeneralLinearGroup

end Matrix

/-! ### Rank-One Transvections in `LinearMap.GeneralLinearGroup` -/

namespace LinearMap.GeneralLinearGroup

open _root_.LinearMap (GeneralLinearGroup)
open _root_.LinearMap.GeneralLinearGroup

section Ring

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- An automorphism $\tau \in \mathrm{GL}_R(V)$ is a rank-one transvection if
$\tau = \mathrm{id}_V + f \otimes u$ for some vector $u \in V$ and linear functional $f \in V^*$
satisfying $f(u) = 0$ and $f \otimes u \neq 0$. -/
def IsRankOneTransvection (τ : GeneralLinearGroup R V) : Prop :=
  ∃ (u : V) (f : Module.Dual R V),
    f u = 0 ∧ f.smulRight u ≠ 0 ∧ (τ : Module.End R V) = 1 + f.smulRight u

/-- Explicit existential characterization of
`LinearMap.GeneralLinearGroup.IsRankOneTransvection`. -/
theorem isRankOneTransvection_def (τ : GeneralLinearGroup R V) :
    IsRankOneTransvection τ ↔
      ∃ (u : V) (f : Module.Dual R V),
        f u = 0 ∧ f.smulRight u ≠ 0 ∧ (τ : Module.End R V) = 1 + f.smulRight u := by
  rfl

/-- Every rank-one transvection in $\mathrm{GL}_R(V)$ is distinct from the identity. -/
theorem IsRankOneTransvection.ne_one {τ : GeneralLinearGroup R V}
    (hτ : IsRankOneTransvection τ) : τ ≠ 1 := by
  rcases hτ with ⟨u, f, -, hne, hval⟩
  intro h1
  rw [h1, Units.val_one, left_eq_add] at hval
  exact hne hval

theorem not_isRankOneTransvection_one : ¬ IsRankOneTransvection (1 : GeneralLinearGroup R V) :=
  fun h ↦ h.ne_one rfl

/-- The underlying endomorphism of an elementary transvection `transvection hfv` is
$1 + f \otimes v$. -/
theorem val_transvection_eq_one_add_smulRight {f : Module.Dual R V} {v : V} (hfv : f v = 0) :
    (transvection hfv : Module.End R V) = 1 + f.smulRight v := by
  ext x
  rw [val_transvection, LinearMap.transvection.apply, LinearMap.add_apply,
    _root_.one_apply_eq_self, LinearMap.smulRight_apply]

/-- The underlying endomorphism of the inverse `(transvection hfv)⁻¹` is $1 - f \otimes v$. -/
theorem val_transvection_inv_eq_one_sub_smulRight {f : Module.Dual R V} {v : V} (hfv : f v = 0) :
    (((transvection hfv)⁻¹ : GeneralLinearGroup R V) : Module.End R V) = 1 - f.smulRight v := by
  have hfv' : (-f) v = 0 := by rw [LinearMap.neg_apply, hfv, neg_zero]
  rw [transvection_inv_neg_left hfv hfv', val_transvection_eq_one_add_smulRight]
  ext x
  simp [sub_eq_add_neg]

/-- An elementary transvection `transvection hfv` whose rank-one part `f.smulRight v` is nonzero
satisfies `IsRankOneTransvection`. -/
theorem isRankOneTransvection_transvection {f : Module.Dual R V} {v : V}
    (hfv : f v = 0) (hne : f.smulRight v ≠ 0) :
    IsRankOneTransvection (transvection hfv) :=
  ⟨v, f, hfv, hne, val_transvection_eq_one_add_smulRight hfv⟩

/-- An automorphism $\tau \in \mathrm{GL}_R(V)$ is a rank-one transvection if and only if its
underlying linear equivalence lies in `LinearEquiv.transvections R V` and $\tau \neq 1$. -/
theorem isRankOneTransvection_iff_mem_transvections_and_ne_one (τ : GeneralLinearGroup R V) :
    IsRankOneTransvection τ ↔ τ.toLinearEquiv ∈ LinearEquiv.transvections R V ∧ τ ≠ 1 := by
  constructor
  · intro hτ
    refine ⟨?_, hτ.ne_one⟩
    rcases hτ with ⟨u, f, hfu, -, hval⟩
    have hτ_eq : τ = transvection hfu :=
      Units.ext (hval.trans (val_transvection_eq_one_add_smulRight hfu).symm)
    rw [hτ_eq, toLinearEquiv_transvection]
    exact LinearEquiv.mem_transvections hfu
  · rintro ⟨⟨f, u, hfu, heq⟩, hne1⟩
    have hτ_eq : τ = transvection hfu :=
      (generalLinearEquiv R V).injective (heq.trans (toLinearEquiv_transvection hfu).symm)
    have hne : f.smulRight u ≠ 0 := by
      intro h0
      apply hne1
      apply Units.ext
      rw [hτ_eq, val_transvection_eq_one_add_smulRight, h0, add_zero, Units.val_one]
    exact hτ_eq.symm ▸ isRankOneTransvection_transvection hfu hne

/-- The inverse of a rank-one transvection in $\mathrm{GL}_R(V)$ is a rank-one transvection. -/
theorem IsRankOneTransvection.inv {τ : GeneralLinearGroup R V}
    (hτ : IsRankOneTransvection τ) : IsRankOneTransvection τ⁻¹ := by
  rw [isRankOneTransvection_iff_mem_transvections_and_ne_one] at hτ ⊢
  rw [toLinearEquiv_inv, LinearEquiv.inv_mem_transvections_iff, inv_ne_one]
  exact hτ

/-- Every rank-one transvection in $\mathrm{GL}_R(V)$ is unipotent. -/
theorem IsRankOneTransvection.isUnipotent {τ : GeneralLinearGroup R V}
    (hτ : IsRankOneTransvection τ) : IsUnipotent τ := by
  rcases hτ with ⟨u, f, hfu, -, hval⟩
  have hτ_eq : τ = transvection hfu :=
    Units.ext (hval.trans (val_transvection_eq_one_add_smulRight hfu).symm)
  exact hτ_eq ▸ isUnipotent_transvection hfu

private theorem IsRankOneTransvection.congrLinearEquiv
    {W : Type*} [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W)
    {τ : GeneralLinearGroup R V} (hτ : IsRankOneTransvection τ) :
    IsRankOneTransvection (congrLinearEquiv e τ) := by
  rcases hτ with ⟨u, f, hfu, hne, hval⟩
  refine ⟨e u, f ∘ₗ e.symm.toLinearMap, ?_, ?_, ?_⟩
  · simp [hfu]
  · intro h0
    apply hne
    ext x
    apply e.injective
    have hx := DFunLike.congr_fun h0 (e x)
    simpa using hx
  · ext w
    have hw := congrArg e (DFunLike.congr_fun hval (e.symm w))
    simpa [congrLinearEquiv_apply] using hw

/-- Transport by an $R$-linear equivalence $e : V \simeq_R W$ preserves and reflects rank-one
transvections. -/
theorem isRankOneTransvection_congrLinearEquiv_iff
    {W : Type*} [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W)
    (τ : GeneralLinearGroup R V) :
    IsRankOneTransvection (congrLinearEquiv e τ) ↔ IsRankOneTransvection τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congrLinearEquiv e⟩
  have hsymm := h.congrLinearEquiv e.symm
  rwa [← congrLinearEquiv_symm, MulEquiv.symm_apply_apply] at hsymm

/-- Conjugating a rank-one transvection in $\mathrm{GL}_R(V)$ by any $\sigma \in \mathrm{GL}_R(V)$
yields a rank-one transvection. -/
theorem IsRankOneTransvection.conj {τ : GeneralLinearGroup R V}
    (hτ : IsRankOneTransvection τ) (σ : GeneralLinearGroup R V) :
    IsRankOneTransvection (σ * τ * σ⁻¹) := by
  have hcongr : σ * τ * σ⁻¹ = LinearMap.GeneralLinearGroup.congrLinearEquiv σ.toLinearEquiv τ := by
    ext x
    rfl
  rw [hcongr, isRankOneTransvection_congrLinearEquiv_iff]
  exact hτ

end Ring

end LinearMap.GeneralLinearGroup

/-! ### Rank-One Transvections in `Matrix.GeneralLinearGroup` -/

namespace Matrix.GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup (toLin coe_toLin)

section RankOneTransvection

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

theorem coe_toLin_symm (g : LinearMap.GeneralLinearGroup R (m → R)) :
    ((toLin.symm g : GL m R) : Matrix m m R) = LinearMap.toMatrix' (g : Module.End R (m → R)) :=
  rfl

/-- Transporting `LinearMap.GeneralLinearGroup.transvection hfu` to `GL m R` via `toLin.symm`
has underlying matrix $1 + \mathrm{toMatrix}'(f \otimes u)$. -/
theorem coe_toLin_symm_transvection {f : Module.Dual R (m → R)} {u : m → R} (hfu : f u = 0) :
    ((toLin.symm (LinearMap.GeneralLinearGroup.transvection hfu) : GL m R) : Matrix m m R) =
      1 + LinearMap.toMatrix' (f.smulRight u) := by
  rw [coe_toLin_symm, LinearMap.GeneralLinearGroup.val_transvection_eq_one_add_smulRight,
    map_add, LinearMap.toMatrix'_one]

/-- The inverse of `toLin.symm (LinearMap.GeneralLinearGroup.transvection hfu)` in `GL m R` has
underlying matrix $1 - \mathrm{toMatrix}'(f \otimes u)$. -/
theorem coe_toLin_symm_transvection_inv {f : Module.Dual R (m → R)} {u : m → R} (hfu : f u = 0) :
    (((toLin.symm (LinearMap.GeneralLinearGroup.transvection hfu))⁻¹ : GL m R) : Matrix m m R) =
      1 - LinearMap.toMatrix' (f.smulRight u) := by
  rw [← map_inv, coe_toLin_symm,
    LinearMap.GeneralLinearGroup.val_transvection_inv_eq_one_sub_smulRight,
    map_sub, LinearMap.toMatrix'_one]

/-- A matrix $\tau \in \mathrm{GL}_m(R)$ is a rank-one transvection if
$\tau = I_m + \mathrm{toMatrix}'(f \otimes u)$ for some vector $u \in R^m$ and linear functional
$f \in (R^m)^*$ satisfying $f(u) = 0$ and $f \otimes u \neq 0$. -/
def IsRankOneTransvection (τ : GL m R) : Prop :=
  ∃ (u : m → R) (f : Module.Dual R (m → R)),
    f u = 0 ∧ f.smulRight u ≠ 0 ∧
      (τ : Matrix m m R) = 1 + LinearMap.toMatrix' (f.smulRight u)

/-- Explicit existential characterization of `Matrix.GeneralLinearGroup.IsRankOneTransvection`. -/
theorem isRankOneTransvection_def (τ : GL m R) :
    IsRankOneTransvection τ ↔
      ∃ (u : m → R) (f : Module.Dual R (m → R)),
        f u = 0 ∧ f.smulRight u ≠ 0 ∧
          (τ : Matrix m m R) = 1 + LinearMap.toMatrix' (f.smulRight u) := by
  rfl

theorem isRankOneTransvection_toLin_iff (τ : GL m R) :
    LinearMap.GeneralLinearGroup.IsRankOneTransvection (toLin τ) ↔ IsRankOneTransvection τ := by
  rw [LinearMap.GeneralLinearGroup.isRankOneTransvection_def, isRankOneTransvection_def]
  refine exists_congr fun u ↦ exists_congr fun f ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have hm := congrArg LinearMap.toMatrix' h
    simpa [coe_toLin, ← Matrix.toLin'_apply'] using hm
  · intro h
    have hl := congrArg Matrix.toLin' h
    simpa [coe_toLin, ← Matrix.toLin'_apply', Module.End.one_eq_id] using hl

theorem isRankOneTransvection_toLin_symm_iff
    (g : LinearMap.GeneralLinearGroup R (m → R)) :
    IsRankOneTransvection (toLin.symm g) ↔
      LinearMap.GeneralLinearGroup.IsRankOneTransvection g := by
  rw [← isRankOneTransvection_toLin_iff, MulEquiv.apply_symm_apply]

/-- Transporting a nonzero elementary transvection to `GL m R` via `toLin.symm` yields a rank-one
transvection. -/
theorem isRankOneTransvection_toLin_symm_transvection
    {f : Module.Dual R (m → R)} {u : m → R} (hfu : f u = 0) (hne : f.smulRight u ≠ 0) :
    IsRankOneTransvection (toLin.symm (LinearMap.GeneralLinearGroup.transvection hfu)) :=
  (isRankOneTransvection_toLin_symm_iff _).mpr
    (LinearMap.GeneralLinearGroup.isRankOneTransvection_transvection hfu hne)

/-- Every rank-one transvection in $\mathrm{GL}_m(R)$ is distinct from the identity matrix. -/
theorem IsRankOneTransvection.ne_one {τ : GL m R} (hτ : IsRankOneTransvection τ) : τ ≠ 1 := by
  intro h1
  exact ((isRankOneTransvection_toLin_iff τ).mpr hτ).ne_one (by simp [h1])

theorem not_isRankOneTransvection_one : ¬ IsRankOneTransvection (1 : GL m R) :=
  fun h ↦ h.ne_one rfl

/-- A matrix $\tau \in \mathrm{GL}_m(R)$ is a rank-one transvection if and only if its induced
linear equivalence lies in `LinearEquiv.transvections R (m → R)` and $\tau \neq 1$. -/
theorem isRankOneTransvection_iff_mem_transvections_and_ne_one (τ : GL m R) :
    IsRankOneTransvection τ ↔
      (toLin τ).toLinearEquiv ∈ LinearEquiv.transvections R (m → R) ∧ τ ≠ 1 := by
  rw [← isRankOneTransvection_toLin_iff,
    LinearMap.GeneralLinearGroup.isRankOneTransvection_iff_mem_transvections_and_ne_one,
    ne_eq, map_eq_one_iff toLin toLin.injective]

/-- The inverse of a rank-one transvection in $\mathrm{GL}_m(R)$ is a rank-one transvection. -/
theorem IsRankOneTransvection.inv {τ : GL m R} (hτ : IsRankOneTransvection τ) :
    IsRankOneTransvection τ⁻¹ := by
  rw [← isRankOneTransvection_toLin_iff, map_inv]
  exact ((isRankOneTransvection_toLin_iff τ).mpr hτ).inv

/-- Conjugating a rank-one transvection in $\mathrm{GL}_m(R)$ by any $\sigma \in \mathrm{GL}_m(R)$
yields a rank-one transvection. -/
theorem IsRankOneTransvection.conj {τ : GL m R} (hτ : IsRankOneTransvection τ) (σ : GL m R) :
    IsRankOneTransvection (σ * τ * σ⁻¹) := by
  rw [← isRankOneTransvection_toLin_iff, map_mul, map_mul, map_inv]
  exact ((isRankOneTransvection_toLin_iff τ).mpr hτ).conj (toLin σ)

end RankOneTransvection

end Matrix.GeneralLinearGroup

/-! ### Unimodular Direction Vectors and Standard Basis Nonvanishing -/

namespace Module.IsUnimodular

/-- If $u \in V$ is unimodular over a semiring $R$ and $f \in V^*$ is nonzero, then the rank-one
endomorphism $x \mapsto f(x) \cdot u$ is nonzero. -/
theorem smulRight_ne_zero {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    {u : V} {f : Module.Dual R V} (hu : Module.IsUnimodular R u) (hf : f ≠ 0) :
    f.smulRight u ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hu
  intro h0
  apply hf
  ext x
  have hx := congrArg φ (DFunLike.congr_fun h0 x)
  simpa [hφ] using hx

end Module.IsUnimodular

namespace LinearMap.GeneralLinearGroup

open _root_.LinearMap (GeneralLinearGroup)

/-- Every general-linear automorphism $\sigma \in \mathrm{GL}_R(V)$ preserves unimodularity of
vectors in $V$. -/
theorem isUnimodular_apply {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (σ : GeneralLinearGroup R V) {u : V} (hu : Module.IsUnimodular R u) :
    Module.IsUnimodular R ((σ : Module.End R V) u) :=
  hu.map_linearEquiv σ.toLinearEquiv

end LinearMap.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup (toLin)

/-- For any invertible matrix $\sigma \in \mathrm{GL}_m(R)$ over a commutative ring $R$ and any
index $i \in m$, the image $\sigma e_i$ of the $i$-th standard basis vector is unimodular in
$R^m$. -/
theorem isUnimodular_mulVec_single {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (σ : GL m R) (i : m) :
    Module.IsUnimodular R ((σ : Matrix m m R) *ᵥ Pi.single i 1) := by
  have hsingle : Module.IsUnimodular R (Pi.single i (1 : R) : m → R) :=
    Module.isUnimodular_of_apply_eq_one
      (f := LinearMap.proj (R := R) (φ := fun _ : m ↦ R) i) (Pi.single_eq_same i 1)
  exact LinearMap.GeneralLinearGroup.isUnimodular_apply (toLin σ) hsingle

end Matrix.GeneralLinearGroup

namespace LinearMap

/-- Over any semiring $R$, if a linear functional $f \in (R^m)^*$ is nonzero, then for every index
$i \in m$ the rank-one endomorphism $x \mapsto f(x) \cdot e_i$ associated to the standard basis
vector $e_i = \mathrm{Pi.single}\; i\; 1$ is nonzero. -/
theorem smulRight_single_one_ne_zero {R m : Type*} [Semiring R] [DecidableEq m]
    {f : Module.Dual R (m → R)} (hf : f ≠ 0) (i : m) :
    f.smulRight (Pi.single i 1 : m → R) ≠ 0 :=
  Module.IsUnimodular.smulRight_ne_zero (Module.isUnimodular_of_apply_eq_one
    (f := LinearMap.proj (R := R) (φ := fun _ : m ↦ R) i)
    (Pi.single_eq_same i 1)) hf

/-- For a nonzero linear functional $f \in (R^n)^*$ over a commutative ring $R$ and any index
$i \in \mathrm{Fin}\; n$, the rank-one endomorphism $x \mapsto f(x) \cdot e_i$ is nonzero. -/
theorem smulRight_fin_single_one_ne_zero {R : Type*} [CommRing R] {n : ℕ}
    {f : Module.Dual R (Fin n → R)} (hf : f ≠ 0) (i : Fin n) :
    f.smulRight (Pi.single i 1 : Fin n → R) ≠ 0 :=
  smulRight_single_one_ne_zero hf i

end LinearMap

/-! ### Unipotent Matrices and Concrete Witnesses in `GL (Fin 3) ℤ` -/

namespace Matrix.GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup (toLin)

section Unipotent

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- A matrix $g \in \mathrm{GL}_m(R)$ is unipotent if $(g : \mathrm{Matrix}\; m\; m\; R) - 1$ is
nilpotent. -/
def IsUnipotent (g : GL m R) : Prop :=
  _root_.IsNilpotent ((g : Matrix m m R) - 1)

/-- Explicit nilpotency characterization of `Matrix.GeneralLinearGroup.IsUnipotent`. -/
theorem isUnipotent_def (g : GL m R) :
    IsUnipotent g ↔ _root_.IsNilpotent ((g : Matrix m m R) - 1) := by
  rfl

theorem isUnipotent_iff_toLin (g : GL m R) :
    IsUnipotent g ↔ LinearMap.GeneralLinearGroup.IsUnipotent (toLin g) :=
  (LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff m R g).symm

theorem isUnipotent_one : IsUnipotent (1 : GL m R) := by
  rw [isUnipotent_iff_toLin, map_one]
  exact LinearMap.GeneralLinearGroup.isUnipotent_one

/-- The inverse of a unipotent matrix in $\mathrm{GL}_m(R)$ is unipotent. -/
theorem IsUnipotent.inv {g : GL m R} (hg : IsUnipotent g) : IsUnipotent g⁻¹ := by
  rw [isUnipotent_iff_toLin, map_inv]
  exact ((isUnipotent_iff_toLin g).mp hg).inv

/-- Conjugating a unipotent matrix in $\mathrm{GL}_m(R)$ by any $h \in \mathrm{GL}_m(R)$ yields a
unipotent matrix. -/
theorem IsUnipotent.conj {g : GL m R} (hg : IsUnipotent g) (h : GL m R) :
    IsUnipotent (h * g * h⁻¹) := by
  rw [isUnipotent_iff_toLin, map_mul, map_mul, map_inv,
    LinearMap.GeneralLinearGroup.isUnipotent_conj_iff]
  exact (isUnipotent_iff_toLin g).mp hg

/-- Every rank-one transvection in $\mathrm{GL}_m(R)$ is unipotent. -/
theorem IsRankOneTransvection.isUnipotent {τ : GL m R} (hτ : IsRankOneTransvection τ) :
    IsUnipotent τ := by
  rw [isUnipotent_iff_toLin]
  exact ((isRankOneTransvection_toLin_iff τ).mpr hτ).isUnipotent

end Unipotent

/-! ### Concrete Positive and Negative Benchmarks on $\mathrm{GL}_3(\mathbb{Z})$ -/

/-- The explicit off-diagonal elementary shear $I_3 + E_{0, 1} \in \mathrm{GL}_3(\mathbb{Z})$
sending $(x_0, x_1, x_2) \mapsto (x_0 + x_1, x_1, x_2)$. -/
def intFin3Shear01 : GL (Fin 3) ℤ :=
  toLin.symm
    (LinearMap.GeneralLinearGroup.transvection
      (f := LinearMap.proj (1 : Fin 3))
      (v := Pi.single (0 : Fin 3) (1 : ℤ))
      (by decide))

/-- Explicit definition of `intFin3Shear01` via `toLin.symm` and
`LinearMap.GeneralLinearGroup.transvection`. -/
theorem intFin3Shear01_def :
    intFin3Shear01 =
      toLin.symm
        (LinearMap.GeneralLinearGroup.transvection
          (f := LinearMap.proj (1 : Fin 3))
          (v := Pi.single (0 : Fin 3) (1 : ℤ))
          (by decide)) := by
  rfl

/-- The off-diagonal shear `intFin3Shear01` in $\mathrm{GL}_3(\mathbb{Z})$ is a rank-one
transvection. -/
theorem isRankOneTransvection_intFin3Shear01 : IsRankOneTransvection intFin3Shear01 := by
  rw [intFin3Shear01_def]
  refine isRankOneTransvection_toLin_symm_transvection (by decide) ?_
  refine LinearMap.smulRight_fin_single_one_ne_zero (fun h0 ↦ ?_) 0
  have h1 := DFunLike.congr_fun h0 (Pi.single (1 : Fin 3) (1 : ℤ))
  simp at h1

/-- The off-diagonal shear `intFin3Shear01` in $\mathrm{GL}_3(\mathbb{Z})$ is unipotent. -/
theorem isUnipotent_intFin3Shear01 : IsUnipotent intFin3Shear01 :=
  isRankOneTransvection_intFin3Shear01.isUnipotent

/-- In $\mathrm{GL}_3(\mathbb{Z})$, the central involution $-I_3$ is not unipotent. -/
theorem not_isUnipotent_neg_one_int_fin3 : ¬ IsUnipotent (-1 : GL (Fin 3) ℤ) := by
  rw [isUnipotent_def]
  rintro ⟨k, hk⟩
  have hdiag : ((-1 : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) - 1 =
      Matrix.diagonal (fun _ : Fin 3 ↦ (-2 : ℤ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.diagonal_pow] at hk
  have h00 : (-2 : ℤ) ^ k = 0 := by
    simpa using congr_fun (congr_fun hk 0) 0
  exact pow_ne_zero k (by omega : (-2 : ℤ) ≠ 0) h00

end Matrix.GeneralLinearGroup

end Papers.arxiv_2609_17006
