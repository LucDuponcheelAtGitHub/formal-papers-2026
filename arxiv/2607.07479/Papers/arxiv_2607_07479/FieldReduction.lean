module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Alessandro Neri,
   Beatrice Toesca, "Combinatorial constructions of Schubert subspace codes", arXiv:2607.07479,
   https://arxiv.org/abs/2607.07479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.Evasive
public import Papers.arxiv_2607_07479.Preliminaries

/-!
# Field Reduction Constructions from Evasive and Scattered Subspaces

This module formalizes Section 4 (`Constructions from evasive and scattered subspaces`) of Gianira
N. Alfarano, Alessandro Neri, and Beatrice Toesca, *Combinatorial constructions of Schubert subspace
codes* (`arXiv:2607.07479`):

1. **Field-reduction families (`lambdaFamily`, `fieldReductionCode`)**:
   for a field extension $E / F$, an $E$-vector space $V_E$, an $F$-linear equivalence
   $\psi : V_E \simeq_F W$, and an $F$-subspace $\mathcal{U} \le V_E$, we define
   $\Lambda_{\ell, \mathcal{U}} = \{A \le_E V_E : \dim_E A = \ell \text{ and }
   \dim_F(A|_F \cap \mathcal{U}) = \ell\}$ and its field-reduced image
   $\mathcal{S}_{\ell, U} = \psi(\Lambda_{\ell, \mathcal{U}})$ with
   $U = \psi(\mathcal{U})$, together with membership characterizations, cardinality preservation
   `ncard_fieldReductionCode`, and the $\ell$-scattered equivalence
   `mem_lambdaFamily_iff_le_of_isHScattered`.
2. **General field-reduction construction (`isLTIntersectingSet_fieldReductionCode`)**:
   whenever $[E : F] = k$ is finite and $1 \le \ell$, `fieldReductionCode E ψ 𝒰 ℓ` is an
   $(\ell, (\ell - 1)k)$-intersecting set in dimension $\ell k$ with respect to
   $\mathcal{U}.\mathrm{map}\,\psi$ of size $|\Lambda_{\ell, \mathcal{U}}|$, together with the
   coordinate-space specialization `isLTIntersectingSet_fieldReductionCode_equiv` along
   `Projectivization.fieldReductionEquiv b r`.
3. **$h$-scattered span rigidity and exact cardinality
   (`isHScattered_finrank_span_eq`, `ncard_fieldReductionCode_eq_qBinom_of_isHScattered`)**:
   when $\mathcal{U}$ is $h$-scattered with $1 \le h \le \dim_E V_E$ and $\dim_F \mathcal{U} = u$,
   the map $A \mapsto (A|_F) \cap \mathcal{U}$ defines an explicit bijection from
   $\Lambda_{h, \mathcal{U}}$ to the $h$-dimensional $F$-subspaces of $\mathcal{U}$
   (`lambdaFamilyEquivSubmoduleOfIsHScattered`), yielding exact size
   $|\mathcal{S}_{h, U}| = \binom{u}{h}_q$ (and at $h = 1$, a $(1, 0)$-intersecting set of size
   $\binom{u}{1}_q$).
4. **Upper bound for field-reduction parameters
   (`ncard_mul_qBinom_le_of_isLTIntersectingSet_fieldReduction`,
   `ncard_le_qBinom_mul_div_of_isLTIntersectingSet_fieldReduction`)**:
   for $1 \le h, k$, $\dim_F V = rk$, $\dim_F U = u$, and any $(h, (h - 1)k)$-intersecting
   set $\mathcal{S}$ of $hk$-dimensional subspaces with respect to $U$,
   $$|\mathcal{S}| \le \binom{u}{h}_q \frac{\binom{rk - h}{(h - 1)(k - 1)}_q}
   {\binom{hk - h}{(h - 1)(k - 1)}_q},$$
   with the quotient factor reducing to $1$ at $h = 1$.
5. **Binary non-vacuity and optimality witnesses**:
   concrete instantiation over `ZMod 2` and `GaloisField 2 2` in $r = 3$ coordinates for both
   $h = 2$ (`fieldReductionCode_stdFieldSubspace_galoisField_two_two`, yielding a $(2, 2)$-set of
   $4$-spaces in $\mathbb{F}_2^6$ of size $\binom{3}{2}_2 = 7$) and $h = 1$
   (`maxLTIntersectingCard_zmod_two_fin_six_two_three_one_zero`, showing $m_2(6, 2, 3, 1, 0) = 7$).

## Main declarations

- `lambdaFamily`, `lambdaFamily_def`, `mem_lambdaFamily_iff`, `fieldReductionCode`,
  `fieldReductionCode_def`, `mem_fieldReductionCode_iff`, `ncard_fieldReductionCode`,
  `mem_lambdaFamily_iff_le_of_isHScattered`: the field-reduction families
  $\Lambda_{\ell, \mathcal{U}}$ and $\mathcal{S}_{\ell, U}$.
- `isLTIntersectingSet_fieldReductionCode`, `isLTIntersectingSet_fieldReductionCode_equiv`:
  general field-reduction construction of $(\ell, (\ell - 1)k)$-intersecting sets.
- `isHScattered_finrank_span_eq`, `lambdaFamilyEquivSubmoduleOfIsHScattered`,
  `lambdaFamilyEquivSubmoduleOfIsHScattered_apply`,
  `lambdaFamilyEquivSubmoduleOfIsHScattered_symm_apply`,
  `ncard_lambdaFamily_eq_qBinom_of_isHScattered`,
  `ncard_fieldReductionCode_eq_qBinom_of_isHScattered`,
  `fieldReductionCode_isLTIntersectingSet_and_ncard_of_isHScattered`,
  `ncard_fieldReductionCode_one_eq_qBinom`: $h$-scattered span rigidity, explicit bijection, exact
  size $\binom{u}{h}_q$, and the $h = 1$ specialization.
- `ncard_mul_qBinom_le_of_isLTIntersectingSet_fieldReduction`,
  `ncard_le_qBinom_mul_div_of_isLTIntersectingSet_fieldReduction`,
  `ncard_le_qBinom_one_of_isLTIntersectingSet_fieldReduction`: integer and real quotient
  upper bounds for $(h, (h - 1)k)$-intersecting sets of $hk$-spaces and the $h = 1$
  specialization.
- `fieldReductionCode_stdFieldSubspace_galoisField_two_two`,
  `maxLTIntersectingCard_zmod_two_fin_six_two_three_one_zero`: concrete binary constructions and
  optimality witnesses over `ZMod 2` and `GaloisField 2 2`.

## Source correspondence

- `combinatorial_constructions_Schubert.tex`
  (Section 4):
  - Definitions of $\Lambda_{\ell, \mathcal{U}}$ and $\mathcal{S}_{\ell, U}$ (lines 1326–1334):
    `lambdaFamily`, `fieldReductionCode`, `ncard_fieldReductionCode`,
    `mem_lambdaFamily_iff_le_of_isHScattered`.
  - Proposition 4.2 (lines 1336–1339):
    `isLTIntersectingSet_fieldReductionCode`, `isLTIntersectingSet_fieldReductionCode_equiv`.
  - Lemma 4.3 (lines 1358–1362): `isHScattered_finrank_span_eq`.
  - Theorem 4.4 (lines 1378–1384): `lambdaFamilyEquivSubmoduleOfIsHScattered`,
    `ncard_lambdaFamily_eq_qBinom_of_isHScattered`,
    `ncard_fieldReductionCode_eq_qBinom_of_isHScattered`,
    `fieldReductionCode_isLTIntersectingSet_and_ncard_of_isHScattered`.
  - Remark 4.5 (lines 1402–1408, $h = 1$): `ncard_fieldReductionCode_one_eq_qBinom`.
  - Proposition 4.6 (lines 1410–1422):
    `ncard_mul_qBinom_le_of_isLTIntersectingSet_fieldReduction`,
    `ncard_le_qBinom_mul_div_of_isLTIntersectingSet_fieldReduction`.
  - Remark 4.7 (lines 1460–1464, $h = 1$):
    `ncard_le_qBinom_one_of_isLTIntersectingSet_fieldReduction`.

## Formalization Notes

- **Formalization note on Lemma 4.3 and Theorem 4.4 (Section 4, lines 1318, 1358–1384)**:
  Section 4 introduces $h$-scattered subspaces only for $1 \le h < r$, whereas both results
  remain valid for $h = r$ (and the counting bijection holds for all $h \le \dim_E V_E$).
- **Formalization note on the proof of Proposition 4.6 (Section 4, line 1437)**:
  the intermediate quotient intersection bound $(h - 1)k - h$ in the source proof equals $-1$
  when $h = 1$ or $k = 1$, where $\mathbb{N}$-subtraction would truncate to $0$; our proof
  handles the uniform dimension identity $h + (h - 1)(k - 1) = (h - 1)k + 1$ directly on
  intermediate subspaces $X \le Y \le S$ without forming $(h - 1)k - h$.
-/

public section

namespace Papers.arxiv_2607_07479

open SubspaceCode

/-! ### 1. Field-Reduction Families $\Lambda_{\ell, \mathcal{U}}$ and $\mathcal{S}_{\ell, U}$ -/

section LambdaFamily

/-- The family $\Lambda_{\ell, \mathcal{U}}$ of finite-dimensional $\ell$-dimensional $E$-subspaces
$A \le V_E$ meeting a fixed $F$-subspace $\mathcal{U} \le V_E$ in a finite-dimensional $F$-subspace
of $F$-dimension exactly $\ell$. -/
@[expose] def lambdaFamily (E : Type*) {F V_E : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]
    (𝒰 : Submodule F V_E) (ℓ : ℕ) : Set (Submodule E V_E) :=
  {A : Submodule E V_E |
    Module.Finite E A ∧ Module.finrank E A = ℓ ∧
      Module.Finite F ↥((A.restrictScalars F) ⊓ 𝒰) ∧
      Module.finrank F ↥((A.restrictScalars F) ⊓ 𝒰) = ℓ}

/-- Definitional expansion of `lambdaFamily`. -/
theorem lambdaFamily_def (E : Type*) {F V_E : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]
    (𝒰 : Submodule F V_E) (ℓ : ℕ) :
    lambdaFamily E 𝒰 ℓ =
      {A : Submodule E V_E |
        Module.Finite E A ∧ Module.finrank E A = ℓ ∧
          Module.Finite F ↥((A.restrictScalars F) ⊓ 𝒰) ∧
          Module.finrank F ↥((A.restrictScalars F) ⊓ 𝒰) = ℓ} :=
  rfl

variable {F E V_E : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]

/-- Membership characterization for `lambdaFamily`. -/
@[simp, grind =]
theorem mem_lambdaFamily_iff {𝒰 : Submodule F V_E} {ℓ : ℕ} {A : Submodule E V_E} :
    A ∈ lambdaFamily E 𝒰 ℓ ↔
      Module.Finite E A ∧ Module.finrank E A = ℓ ∧
        Module.Finite F ↥((A.restrictScalars F) ⊓ 𝒰) ∧
        Module.finrank F ↥((A.restrictScalars F) ⊓ 𝒰) = ℓ :=
  Iff.rfl

/-- When $\mathcal{U}$ is $\ell$-scattered over $E$, membership in `lambdaFamily E 𝒰 ℓ` is
equivalent to `Module.Finite E A`, $\dim_E A = \ell$, and
$\ell \le \dim_F((A|_F) \cap \mathcal{U})$. -/
theorem mem_lambdaFamily_iff_le_of_isHScattered {𝒰 : Submodule F V_E} {ℓ : ℕ}
    (h𝒰 : Projectivization.IsHScattered E ℓ 𝒰) {A : Submodule E V_E} :
    A ∈ lambdaFamily E 𝒰 ℓ ↔
      Module.Finite E A ∧ Module.finrank E A = ℓ ∧
        ℓ ≤ Module.finrank F ↥((A.restrictScalars F) ⊓ 𝒰) := by
  rw [mem_lambdaFamily_iff]
  refine and_congr_right fun hAf ↦ and_congr_right fun hA ↦ ?_
  have hinf := h𝒰.2 A hAf hA
  exact ⟨fun ⟨_, h⟩ ↦ h.ge, fun hle ↦ ⟨hinf.1, le_antisymm hinf.2 hle⟩⟩

end LambdaFamily

section FieldReductionCode

/-- The field-reduced subspace code $\mathcal{S}_{\ell, U}$ obtained by applying
`Projectivization.fieldReductionSubmodule ψ` to every $E$-subspace in `lambdaFamily E 𝒰 ℓ`. -/
@[expose] def fieldReductionCode (E : Type*) {F V_E W : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]
    [AddCommGroup W] [Module F W]
    (ψ : V_E ≃ₗ[F] W) (𝒰 : Submodule F V_E) (ℓ : ℕ) : Set (Submodule F W) :=
  (Projectivization.fieldReductionSubmodule (E := E) ψ) '' lambdaFamily E 𝒰 ℓ

/-- Definitional expansion of `fieldReductionCode`. -/
theorem fieldReductionCode_def (E : Type*) {F V_E W : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]
    [AddCommGroup W] [Module F W]
    (ψ : V_E ≃ₗ[F] W) (𝒰 : Submodule F V_E) (ℓ : ℕ) :
    fieldReductionCode E ψ 𝒰 ℓ =
      (Projectivization.fieldReductionSubmodule (E := E) ψ) '' lambdaFamily E 𝒰 ℓ :=
  rfl

variable {F E V_E W : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]
  [AddCommGroup W] [Module F W]

/-- Membership characterization for `fieldReductionCode`. -/
@[simp, grind =]
theorem mem_fieldReductionCode_iff {ψ : V_E ≃ₗ[F] W} {𝒰 : Submodule F V_E} {ℓ : ℕ}
    {S : Submodule F W} :
    S ∈ fieldReductionCode E ψ 𝒰 ℓ ↔
      ∃ A : Submodule E V_E,
        (Module.Finite E A ∧ Module.finrank E A = ℓ ∧
          Module.Finite F ↥((A.restrictScalars F) ⊓ 𝒰) ∧
          Module.finrank F ↥((A.restrictScalars F) ⊓ 𝒰) = ℓ) ∧
          Projectivization.fieldReductionSubmodule ψ A = S :=
  Iff.rfl

/-- Because field reduction is injective on $E$-subspaces, `fieldReductionCode E ψ 𝒰 ℓ` has the
same cardinality as `lambdaFamily E 𝒰 ℓ`. -/
theorem ncard_fieldReductionCode (ψ : V_E ≃ₗ[F] W) (𝒰 : Submodule F V_E) (ℓ : ℕ) :
    (fieldReductionCode E ψ 𝒰 ℓ).ncard = (lambdaFamily E 𝒰 ℓ).ncard :=
  Set.ncard_image_of_injective _ (Projectivization.fieldReductionSubmodule_injective ψ)

end FieldReductionCode

/-! ### 2. General Field-Reduction Construction -/

section FieldReductionGeneral

/-- **General field-reduction construction**: for a finite field extension $E / F$ of degree
$k = \dim_F E$ and any $\ell \ge 1$, `fieldReductionCode E ψ 𝒰 ℓ` is an
$(\ell, (\ell - 1)k)$-intersecting set in dimension $\ell k$ with respect to
`𝒰.map ψ.toLinearMap`. -/
theorem isLTIntersectingSet_fieldReductionCode {F E V_E W : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E]
    [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]
    [AddCommGroup W] [Module F W]
    (ψ : V_E ≃ₗ[F] W) (𝒰 : Submodule F V_E) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsLTIntersectingSet (ℓ * Module.finrank F E) (𝒰.map ψ.toLinearMap) ℓ
      ((ℓ - 1) * Module.finrank F E) (fieldReductionCode E ψ 𝒰 ℓ) := by
  rw [isLTIntersectingSet_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    rw [mem_lambdaFamily_iff] at hA
    have _ : Module.Finite E A := hA.1
    have _ : Module.Finite F A := Module.Finite.trans E A
    have _ : Module.Finite F ↥(A.restrictScalars F) := ‹Module.Finite F A›
    have hfinW : Module.Finite F ↥(Projectivization.fieldReductionSubmodule ψ A) := by
      rw [Projectivization.fieldReductionSubmodule_def]
      exact Module.Finite.map (A.restrictScalars F) ψ.toLinearMap
    rw [mem_omegaSubspace_iff, Projectivization.finrank_fieldReductionSubmodule,
      Projectivization.finrank_fieldReductionSubmodule_inf_sub, hA.2.1, hA.2.2.2, mul_comm]
    exact ⟨hfinW, rfl, le_rfl⟩
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    rw [mem_lambdaFamily_iff] at hA hB
    have hAB_ne : A ≠ B := fun h ↦ hne (congrArg _ h)
    have _ : Module.Finite E A := hA.1
    have _ : Module.Finite E B := hB.1
    have hlt : A ⊓ B < A := by
      refine lt_of_le_of_ne inf_le_left fun heq ↦ hAB_ne ?_
      have hle : A ≤ B := heq.symm.le.trans inf_le_right
      exact Submodule.eq_of_le_of_finrank_eq hle (hA.2.1.trans hB.2.1.symm)
    have hfin_lt : Module.finrank E ↥(A ⊓ B) < ℓ :=
      hA.2.1 ▸ Submodule.finrank_lt_finrank_of_lt hlt
    rw [Projectivization.finrank_fieldReductionSubmodule_inf, mul_comm (ℓ - 1)]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Coordinate-space specialization of `isLTIntersectingSet_fieldReductionCode` along
`Projectivization.fieldReductionEquiv b r : (Fin r → E) ≃ₗ[F] (Fin (r * k) → F)` induced by an
$F$-basis `b : Module.Basis (Fin k) F E`. -/
theorem isLTIntersectingSet_fieldReductionCode_equiv {F E : Type*} [Field F] [Field E]
    [Algebra F E] {k r ℓ : ℕ} (b : Module.Basis (Fin k) F E)
    (𝒰 : Submodule F (Fin r → E)) (hℓ : 1 ≤ ℓ) :
    IsLTIntersectingSet (ℓ * k)
      (𝒰.map (Projectivization.fieldReductionEquiv b r).toLinearMap) ℓ ((ℓ - 1) * k)
      (fieldReductionCode E (Projectivization.fieldReductionEquiv b r) 𝒰 ℓ) := by
  have _ : FiniteDimensional F E := Module.Finite.of_basis b
  have hk : Module.finrank F E = k := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  have hres := isLTIntersectingSet_fieldReductionCode (E := E)
    (Projectivization.fieldReductionEquiv b r) 𝒰 hℓ
  rwa [hk] at hres

end FieldReductionGeneral

/-! ### 3. $h$-Scattered Span Rigidity and Exact Cardinality -/

section HScatteredSize

private lemma moduleFinite_submodule_over_base {F E V_E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [AddCommGroup V_E] [Module F V_E] [Module E V_E]
    [IsScalarTower F E V_E] [FiniteDimensional E V_E] (𝒰 : Submodule F V_E) :
    Module.Finite F 𝒰 := by
  have hfinV : Module.Finite F V_E := Module.Finite.trans E V_E
  exact Module.Finite.of_injective 𝒰.subtype 𝒰.injective_subtype

/-- **$h$-scattered span lemma**: for an $h$-scattered $F$-subspace
$\mathcal{U} \le V_E$ with $h \le \dim_E V_E$, every $h$-dimensional $F$-subspace
$X \le \mathcal{U}$ spans an $h$-dimensional $E$-subspace whose intersection with $\mathcal{U}$ is
precisely $X$. -/
theorem isHScattered_finrank_span_eq {F E V_E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup V_E] [Module F V_E] [Module E V_E]
    [IsScalarTower F E V_E] [FiniteDimensional E V_E] {h : ℕ} {𝒰 : Submodule F V_E}
    (h𝒰 : Projectivization.IsHScattered E h 𝒰) (hhV : h ≤ Module.finrank E V_E)
    {X : Submodule F V_E} (hXU : X ≤ 𝒰) (hX : Module.finrank F X = h) :
    Module.finrank E (Submodule.span E (X : Set V_E)) = h ∧
      (Submodule.span E (X : Set V_E)).restrictScalars F ⊓ 𝒰 = X := by
  have hfin𝒰 : Module.Finite F 𝒰 := moduleFinite_submodule_over_base (E := E) 𝒰
  exact h𝒰.finrank_span_eq hhV hXU hX

/-- Explicit bijection `lambdaFamily E 𝒰 h ≃ {X : Submodule F 𝒰 // Module.finrank F X = h}`
sending an $E$-subspace $A \in \Lambda_{h, \mathcal{U}}$ to $(A|_F) \cap \mathcal{U}$ (viewed as
a submodule of $\mathcal{U}$) and an $h$-dimensional $F$-subspace $X \le \mathcal{U}$ to its
$E$-span $\langle X \rangle_E$. -/
@[expose] noncomputable def lambdaFamilyEquivSubmoduleOfIsHScattered {F E V_E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [AddCommGroup V_E] [Module F V_E]
    [Module E V_E] [IsScalarTower F E V_E] [FiniteDimensional E V_E] {h : ℕ} {𝒰 : Submodule F V_E}
    (h𝒰 : Projectivization.IsHScattered E h 𝒰) (hhV : h ≤ Module.finrank E V_E) :
    lambdaFamily E 𝒰 h ≃ {X : Submodule F 𝒰 // Module.finrank F X = h} where
  toFun A :=
    ⟨((A.1.restrictScalars F) ⊓ 𝒰).comap 𝒰.subtype,
      (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq.trans
        (mem_lambdaFamily_iff.mp A.2).2.2.2⟩
  invFun X :=
    ⟨Submodule.span E ((X.1.map 𝒰.subtype : Submodule F V_E) : Set V_E), by
      have _ : Module.Finite F 𝒰 := moduleFinite_submodule_over_base (E := E) 𝒰
      have _ : Module.Finite F X.1 :=
        Module.Finite.of_injective X.1.subtype X.1.injective_subtype
      have hfinX : Module.Finite F ↥(X.1.map 𝒰.subtype) := Module.Finite.map X.1 𝒰.subtype
      have hX'le : X.1.map 𝒰.subtype ≤ 𝒰 := Submodule.map_subtype_le 𝒰 X.1
      have hX'dim : Module.finrank F (X.1.map 𝒰.subtype) = h :=
        (Submodule.equivMapOfInjective 𝒰.subtype 𝒰.injective_subtype X.1).symm.finrank_eq.trans
          X.2
      have hspan := isHScattered_finrank_span_eq h𝒰 hhV hX'le hX'dim
      rw [mem_lambdaFamily_iff, hspan.1, hspan.2, hX'dim]
      exact ⟨inferInstance, rfl, hfinX, rfl⟩⟩
  left_inv := by
    rintro ⟨A, hA⟩
    apply Subtype.ext
    change Submodule.span E
        ((((A.restrictScalars F) ⊓ 𝒰).comap 𝒰.subtype).map 𝒰.subtype : Set V_E) = A
    have hA_mem := mem_lambdaFamily_iff.mp hA
    have hmap : (((A.restrictScalars F) ⊓ 𝒰).comap 𝒰.subtype).map 𝒰.subtype =
        (A.restrictScalars F) ⊓ 𝒰 := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_right]
    rw [hmap]
    have hle : Submodule.span E (((A.restrictScalars F) ⊓ 𝒰 : Submodule F V_E) : Set V_E) ≤ A :=
      Submodule.span_le.mpr inf_le_left
    have hspan := isHScattered_finrank_span_eq h𝒰 hhV
      (inf_le_right : (A.restrictScalars F) ⊓ 𝒰 ≤ 𝒰) hA_mem.2.2.2
    exact Submodule.eq_of_le_of_finrank_eq hle (hspan.1.trans hA_mem.2.1.symm)
  right_inv := by
    rintro ⟨X, hX⟩
    apply Subtype.ext
    change (((Submodule.span E ((X.map 𝒰.subtype : Submodule F V_E) : Set V_E)).restrictScalars F)
        ⊓ 𝒰).comap 𝒰.subtype = X
    have hX'le : X.map 𝒰.subtype ≤ 𝒰 := Submodule.map_subtype_le 𝒰 X
    have hX'dim : Module.finrank F (X.map 𝒰.subtype) = h :=
      (Submodule.equivMapOfInjective 𝒰.subtype 𝒰.injective_subtype X).symm.finrank_eq.trans hX
    have hspan := isHScattered_finrank_span_eq h𝒰 hhV hX'le hX'dim
    rw [hspan.2, Submodule.comap_map_eq_of_injective 𝒰.injective_subtype]

/-- Forward evaluation of `lambdaFamilyEquivSubmoduleOfIsHScattered`. -/
@[simp]
theorem lambdaFamilyEquivSubmoduleOfIsHScattered_apply {F E V_E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [AddCommGroup V_E] [Module F V_E] [Module E V_E]
    [IsScalarTower F E V_E] [FiniteDimensional E V_E] {h : ℕ} {𝒰 : Submodule F V_E}
    (h𝒰 : Projectivization.IsHScattered E h 𝒰) (hhV : h ≤ Module.finrank E V_E)
    (A : lambdaFamily E 𝒰 h) :
    (lambdaFamilyEquivSubmoduleOfIsHScattered h𝒰 hhV A).1 =
      ((A.1.restrictScalars F) ⊓ 𝒰).comap 𝒰.subtype :=
  rfl

/-- Inverse evaluation of `lambdaFamilyEquivSubmoduleOfIsHScattered`. -/
@[simp]
theorem lambdaFamilyEquivSubmoduleOfIsHScattered_symm_apply {F E V_E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [AddCommGroup V_E] [Module F V_E] [Module E V_E]
    [IsScalarTower F E V_E] [FiniteDimensional E V_E] {h : ℕ} {𝒰 : Submodule F V_E}
    (h𝒰 : Projectivization.IsHScattered E h 𝒰) (hhV : h ≤ Module.finrank E V_E)
    (X : {X : Submodule F 𝒰 // Module.finrank F X = h}) :
    ((lambdaFamilyEquivSubmoduleOfIsHScattered h𝒰 hhV).symm X).1 =
      Submodule.span E (Subtype.val '' (X.1 : Set 𝒰)) := by
  have hval : ((lambdaFamilyEquivSubmoduleOfIsHScattered h𝒰 hhV).symm X).1 =
      Submodule.span E ((X.1.map 𝒰.subtype : Submodule F V_E) : Set V_E) := rfl
  rw [hval, Submodule.map_coe, Submodule.coe_subtype]

/-- Cardinality of $\Lambda_{h, \mathcal{U}}$ for an $h$-scattered subspace $\mathcal{U}$ of
dimension $u$: $|\Lambda_{h, \mathcal{U}}| = \binom{u}{h}_q$. -/
theorem ncard_lambdaFamily_eq_qBinom_of_isHScattered {F E V_E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite F] [FiniteDimensional F E]
    [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]
    [FiniteDimensional E V_E] {h u : ℕ} {𝒰 : Submodule F V_E}
    (hhV : h ≤ Module.finrank E V_E) (hu : Module.finrank F 𝒰 = u)
    (h𝒰 : Projectivization.IsHScattered E h 𝒰) :
    (lambdaFamily E 𝒰 h).ncard = qBinom (Nat.card F) u h := by
  have hfin𝒰 : Module.Finite F 𝒰 := moduleFinite_submodule_over_base (E := E) 𝒰
  rw [← Nat.card_coe_set_eq, Nat.card_congr (lambdaFamilyEquivSubmoduleOfIsHScattered h𝒰 hhV),
    Submodule.natCard_finrank_eq (F := F) (V := 𝒰) h, hu]

/-- **Exact cardinality of the $h$-scattered field-reduction code**: for a
finite field $F$, finite extension $E / F$, finite-dimensional $E$-space $V_E$, $h \le \dim_E V_E$,
and an $h$-scattered subspace $\mathcal{U} \le V_E$ of $F$-dimension $u$,
`fieldReductionCode E ψ 𝒰 h` has cardinality $\binom{u}{h}_q$. -/
theorem ncard_fieldReductionCode_eq_qBinom_of_isHScattered {F E V_E W : Type*} [Field F] [Field E]
    [Algebra F E] [Finite F] [FiniteDimensional F E]
    [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]
    [FiniteDimensional E V_E] [AddCommGroup W] [Module F W]
    (ψ : V_E ≃ₗ[F] W) {h u : ℕ} {𝒰 : Submodule F V_E}
    (hhV : h ≤ Module.finrank E V_E) (hu : Module.finrank F 𝒰 = u)
    (h𝒰 : Projectivization.IsHScattered E h 𝒰) :
    (fieldReductionCode E ψ 𝒰 h).ncard = qBinom (Nat.card F) u h := by
  rw [ncard_fieldReductionCode, ncard_lambdaFamily_eq_qBinom_of_isHScattered hhV hu h𝒰]

/-- **Intersecting-set property and exact cardinality for $h$-scattered field-reduction codes**:
for $1 \le h \le \dim_E V_E$ and an $h$-scattered $F$-subspace $\mathcal{U} \le V_E$ of dimension
$u$, `fieldReductionCode E ψ 𝒰 h` is an $(h, (h - 1)k)$-intersecting set in dimension $hk$ with
respect to `𝒰.map ψ.toLinearMap` of exact cardinality $\binom{u}{h}_q$. -/
theorem fieldReductionCode_isLTIntersectingSet_and_ncard_of_isHScattered
    {F E V_E W : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [FiniteDimensional F E]
    [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]
    [FiniteDimensional E V_E] [AddCommGroup W] [Module F W]
    (ψ : V_E ≃ₗ[F] W) {h u : ℕ} {𝒰 : Submodule F V_E}
    (hh : 1 ≤ h) (hhV : h ≤ Module.finrank E V_E) (hu : Module.finrank F 𝒰 = u)
    (h𝒰 : Projectivization.IsHScattered E h 𝒰) :
    IsLTIntersectingSet (h * Module.finrank F E) (𝒰.map ψ.toLinearMap) h
        ((h - 1) * Module.finrank F E) (fieldReductionCode E ψ 𝒰 h) ∧
      (fieldReductionCode E ψ 𝒰 h).ncard = qBinom (Nat.card F) u h :=
  ⟨isLTIntersectingSet_fieldReductionCode ψ 𝒰 hh,
    ncard_fieldReductionCode_eq_qBinom_of_isHScattered ψ hhV hu h𝒰⟩

/-- **$1$-scattered field-reduction specialization**: when
$1 \le \dim_E V_E$ and $\mathcal{U}$ is $1$-scattered of dimension $u$,
`fieldReductionCode E ψ 𝒰 1` is a $(1, 0)$-intersecting set in dimension $[E : F]$ of size
$\binom{u}{1}_q$. -/
theorem ncard_fieldReductionCode_one_eq_qBinom {F E V_E W : Type*} [Field F] [Field E]
    [Algebra F E] [Finite F] [FiniteDimensional F E]
    [AddCommGroup V_E] [Module F V_E] [Module E V_E] [IsScalarTower F E V_E]
    [FiniteDimensional E V_E] [AddCommGroup W] [Module F W]
    (ψ : V_E ≃ₗ[F] W) {u : ℕ} {𝒰 : Submodule F V_E}
    (hV : 1 ≤ Module.finrank E V_E) (hu : Module.finrank F 𝒰 = u)
    (h𝒰 : Projectivization.IsHScattered E 1 𝒰) :
    IsLTIntersectingSet (Module.finrank F E) (𝒰.map ψ.toLinearMap) 1 0
        (fieldReductionCode E ψ 𝒰 1) ∧
      (fieldReductionCode E ψ 𝒰 1).ncard = qBinom (Nat.card F) u 1 := by
  have h := fieldReductionCode_isLTIntersectingSet_and_ncard_of_isHScattered
    ψ (h := 1) le_rfl hV hu h𝒰
  rwa [one_mul, Nat.sub_self, zero_mul] at h

end HScatteredSize

/-! ### 4. Upper Bound for $(h, (h - 1)k)$-Intersecting Sets -/

section FieldReductionUpperBound

private lemma add_pred_mul_pred_eq_pred_mul_add_one {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    h + (h - 1) * (k - 1) = (h - 1) * k + 1 := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

private lemma pred_mul_pred_le_mul_sub {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    (h - 1) * (k - 1) ≤ h * k - h := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hmul : (h' + 1) * (k' + 1) - (h' + 1) = h' * k' + k' := by
    rw [mul_add, mul_one, add_tsub_cancel_right]
    ring
  rw [hmul]
  exact Nat.le_add_right _ _

private lemma fiber_ncard_mul_qBinom_le {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {h k r : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) (hV : Module.finrank F V = r * k)
    {U X : Submodule F V} {S : Finset (Submodule F V)}
    [DecidablePred (fun A : Submodule F V ↦ X ≤ A)]
    (hS : IsLTIntersectingSet (h * k) U h ((h - 1) * k) (S : Set (Submodule F V)))
    (hX : Module.finrank F X = h) :
    (S.filter (fun A ↦ X ≤ A)).card * qBinom (Fintype.card F) (h * k - h) ((h - 1) * (k - 1)) ≤
      qBinom (Fintype.card F) (r * k - h) ((h - 1) * (k - 1)) := by
  have hfinV : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let d : ℕ := (h - 1) * (k - 1)
  let SX : Finset (Submodule F V) := S.filter (fun A ↦ X ≤ A)
  let upper : Submodule F V → Finset (Submodule F V) := fun A ↦
    Finset.univ.filter (fun Y : Submodule F V ↦ X ≤ Y ∧ Y ≤ A ∧ Module.finrank F Y = h + d)
  have hcard_each : ∀ A ∈ SX,
      (upper A).card = qBinom (Fintype.card F) (h * k - h) d := by
    intro A hA
    have hAS : A ∈ S := (Finset.mem_filter.mp hA).1
    have hXA : X ≤ A := (Finset.mem_filter.mp hA).2
    have hA_dim : Module.finrank F A = h * k :=
      (mem_omegaSubspace_iff.mp ((isLTIntersectingSet_iff.mp hS).1 hAS)).2.1
    have heq : upper A = Finset.univ.filter
        (fun Y : Submodule F V ↦ X ≤ Y ∧ Y ≤ A ∧ Module.finrank F Y = Module.finrank F X + d) := by
      ext Y; simp only [upper, hX]
    rw [heq, Submodule.card_le_and_le_and_finrank_eq hXA d, hA_dim, hX]
  have hdisj : (SX : Set (Submodule F V)).PairwiseDisjoint upper := by
    intro A₁ h₁ A₂ h₂ hne
    refine Finset.disjoint_left.mpr fun Y hY₁ hY₂ ↦ ?_
    simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at hY₁ hY₂
    have hY_inf : Y ≤ A₁ ⊓ A₂ := le_inf hY₁.2.1 hY₂.2.1
    have hY_dim : h + d ≤ Module.finrank F ↥(A₁ ⊓ A₂) :=
      hY₁.2.2 ▸ Submodule.finrank_mono hY_inf
    have hinf_le : Module.finrank F ↥(A₁ ⊓ A₂) ≤ (h - 1) * k :=
      (isLTIntersectingSet_iff.mp hS).2 A₁ (Finset.mem_filter.mp h₁).1 A₂
        (Finset.mem_filter.mp h₂).1 hne
    have hsum : h + d = (h - 1) * k + 1 := add_pred_mul_pred_eq_pred_mul_add_one hh hk
    omega
  have hsub : SX.biUnion upper ⊆ upper ⊤ := by
    intro Y hY
    rw [Finset.mem_biUnion] at hY
    rcases hY with ⟨A, _, hYA⟩
    simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at hYA ⊢
    exact ⟨hYA.1, le_top, hYA.2.2⟩
  have hsum : SX.card * qBinom (Fintype.card F) (h * k - h) d =
      ∑ A ∈ SX, (upper A).card := by
    rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul]
  have htop_card : (upper ⊤).card = qBinom (Fintype.card F) (r * k - h) d := by
    have heq : upper ⊤ = Finset.univ.filter
        (fun Y : Submodule F V ↦ X ≤ Y ∧ Y ≤ ⊤ ∧ Module.finrank F Y = Module.finrank F X + d) := by
      ext Y; simp only [upper, hX]
    rw [heq, Submodule.card_le_and_le_and_finrank_eq le_top d, finrank_top, hV, hX]
  calc SX.card * qBinom (Fintype.card F) (h * k - h) d
      = ∑ A ∈ SX, (upper A).card := hsum
    _ = (SX.biUnion upper).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (upper ⊤).card := Finset.card_le_card hsub
    _ = qBinom (Fintype.card F) (r * k - h) d := htop_card

/-- **Counting upper bound for $(h, (h - 1)k)$-intersecting sets (integer form)**: for $1 \le h$,
$1 \le k$, $\dim_F V = rk$, $\dim_F U = u$, and any $(h, (h - 1)k)$-intersecting set
$S$ of $hk$-dimensional subspaces with respect to $U$,
$$|S| \binom{hk - h}{(h - 1)(k - 1)}_q \le \binom{u}{h}_q \binom{rk - h}{(h - 1)(k - 1)}_q.$$ -/
theorem ncard_mul_qBinom_le_of_isLTIntersectingSet_fieldReduction
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {h k r u : ℕ} {U : Submodule F V} {S : Set (Submodule F V)}
    (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hV : Module.finrank F V = r * k) (hU : Module.finrank F U = u)
    (hS : IsLTIntersectingSet (h * k) U h ((h - 1) * k) S) :
    S.ncard * qBinom (Nat.card F) (h * k - h) ((h - 1) * (k - 1)) ≤
      qBinom (Nat.card F) u h * qBinom (Nat.card F) (r * k - h) ((h - 1) * (k - 1)) := by
  have hfinV : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  have hfinSub : Finite (Submodule F V) :=
    Finite.of_injective (SetLike.coe : Submodule F V → Set V) SetLike.coe_injective
  let Sfin : Finset (Submodule F V) := S.toFinset
  have hSfin : (Sfin : Set (Submodule F V)) = S := by
    ext A; simp [Sfin]
  have hS_set : IsLTIntersectingSet (h * k) U h ((h - 1) * k) (Sfin : Set (Submodule F V)) := by
    rwa [hSfin]
  let subU : Finset (Submodule F V) :=
    Finset.univ.filter (fun X : Submodule F V ↦ X ≤ U ∧ Module.finrank F X = h)
  have hcover : Sfin ⊆ subU.biUnion (fun X ↦ Sfin.filter (fun A ↦ X ≤ A)) := by
    intro A hA
    have hA_mem : A ∈ S := (Set.mem_toFinset).mp hA
    have hAU : h ≤ Module.finrank F ↥(A ⊓ U) :=
      (mem_omegaSubspace_iff.mp ((isLTIntersectingSet_iff.mp hS).1 hA_mem)).2.2
    let I : Submodule F U := (A ⊓ U).comap U.subtype
    have hI_dim : Module.finrank F I = Module.finrank F ↥(A ⊓ U) :=
      (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
    obtain ⟨B, hBI, hB⟩ := Submodule.exists_le_and_finrank_eq I (hI_dim ▸ hAU)
    let X : Submodule F V := B.map U.subtype
    have hXU : X ≤ U := Submodule.map_subtype_le U B
    have hXA : X ≤ A := by
      have hmap := Submodule.map_mono (f := U.subtype) hBI
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_right] at hmap
      exact hmap.trans inf_le_left
    have hX_dim : Module.finrank F X = h := by
      rw [← hB]
      exact (Submodule.equivMapOfInjective U.subtype U.injective_subtype B).symm.finrank_eq
    exact Finset.mem_biUnion.mpr
      ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXU, hX_dim⟩, Finset.mem_filter.mpr ⟨hA, hXA⟩⟩
  have hncard_le : S.ncard ≤ ∑ X ∈ subU, (Sfin.filter (fun A ↦ X ≤ A)).card := by
    rw [Set.ncard_eq_toFinset_card' S]
    exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hmul_le : S.ncard * qBinom (Fintype.card F) (h * k - h) ((h - 1) * (k - 1)) ≤
      ∑ X ∈ subU, (Sfin.filter (fun A ↦ X ≤ A)).card *
        qBinom (Fintype.card F) (h * k - h) ((h - 1) * (k - 1)) := by
    calc S.ncard * qBinom (Fintype.card F) (h * k - h) ((h - 1) * (k - 1))
        ≤ (∑ X ∈ subU, (Sfin.filter (fun A ↦ X ≤ A)).card) *
            qBinom (Fintype.card F) (h * k - h) ((h - 1) * (k - 1)) :=
          Nat.mul_le_mul_right _ hncard_le
      _ = ∑ X ∈ subU, (Sfin.filter (fun A ↦ X ≤ A)).card *
            qBinom (Fintype.card F) (h * k - h) ((h - 1) * (k - 1)) := Finset.sum_mul _ _ _
  have hterm_le : ∑ X ∈ subU, (Sfin.filter (fun A ↦ X ≤ A)).card *
        qBinom (Fintype.card F) (h * k - h) ((h - 1) * (k - 1)) ≤
      ∑ _ ∈ subU, qBinom (Fintype.card F) (r * k - h) ((h - 1) * (k - 1)) := by
    refine Finset.sum_le_sum fun X hX ↦ ?_
    have hX_dim : Module.finrank F X = h := (Finset.mem_filter.mp hX).2.2
    exact fiber_ncard_mul_qBinom_le hh hk hV hS_set hX_dim
  have hsubU_card : subU.card = qBinom (Fintype.card F) u h := by
    simpa [subU, hU] using Submodule.card_le_and_finrank_eq U h
  rw [Nat.card_eq_fintype_card]
  calc S.ncard * qBinom (Fintype.card F) (h * k - h) ((h - 1) * (k - 1))
      ≤ ∑ _ ∈ subU, qBinom (Fintype.card F) (r * k - h) ((h - 1) * (k - 1)) :=
        hmul_le.trans hterm_le
    _ = subU.card * qBinom (Fintype.card F) (r * k - h) ((h - 1) * (k - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = qBinom (Fintype.card F) u h * qBinom (Fintype.card F) (r * k - h) ((h - 1) * (k - 1)) := by
        rw [hsubU_card]

/-- **Quotient upper bound for $(h, (h - 1)k)$-intersecting sets (real form)**: for $1 \le h$,
$1 \le k$, $\dim_F V = rk$, $\dim_F U = u$, and any $(h, (h - 1)k)$-intersecting set
$S$ of $hk$-dimensional subspaces with respect to $U$,
$$|S| \le \binom{u}{h}_q \frac{\binom{rk - h}{(h - 1)(k - 1)}_q}
{\binom{hk - h}{(h - 1)(k - 1)}_q}.$$ -/
theorem ncard_le_qBinom_mul_div_of_isLTIntersectingSet_fieldReduction
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {h k r u : ℕ} {U : Submodule F V} {S : Set (Submodule F V)}
    (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hV : Module.finrank F V = r * k) (hU : Module.finrank F U = u)
    (hS : IsLTIntersectingSet (h * k) U h ((h - 1) * k) S) :
    (S.ncard : ℝ) ≤
      (qBinom (Nat.card F) u h : ℝ) *
        ((qBinom (Nat.card F) (r * k - h) ((h - 1) * (k - 1)) : ℝ) /
          (qBinom (Nat.card F) (h * k - h) ((h - 1) * (k - 1)) : ℝ)) := by
  have hq_cast : ∀ n m : ℕ,
      ((qBinom (Nat.card F) n m : ℕ) : ℝ) = qBinom (Nat.card F : ℝ) n m := fun n m ↦ by
    have hmap := RingHom.map_qBinom (Nat.castRingHom ℝ) (Nat.card F) n m
    simpa only [eq_natCast] using hmap
  rw [← hq_cast u h, ← hq_cast (r * k - h) ((h - 1) * (k - 1)),
    ← hq_cast (h * k - h) ((h - 1) * (k - 1))]
  have hden_pos_nat : 0 < qBinom (Nat.card F) (h * k - h) ((h - 1) * (k - 1)) :=
    Nat.qBinom_pos (Nat.card F) (pred_mul_pred_le_mul_sub hh hk)
  have hden_pos : (0 : ℝ) < (qBinom (Nat.card F) (h * k - h) ((h - 1) * (k - 1)) : ℕ) :=
    Nat.cast_pos.mpr hden_pos_nat
  have hnat := ncard_mul_qBinom_le_of_isLTIntersectingSet_fieldReduction hh hk hV hU hS
  have hreal : (S.ncard : ℝ) * ((qBinom (Nat.card F) (h * k - h) ((h - 1) * (k - 1)) : ℕ) : ℝ) ≤
      ((qBinom (Nat.card F) u h : ℕ) : ℝ) *
        ((qBinom (Nat.card F) (r * k - h) ((h - 1) * (k - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hden_pos).mpr hreal

/-- **Specialization of the counting upper bound at $h = 1$**: when
$h = 1$, the quotient factor in `ncard_le_qBinom_mul_div_of_isLTIntersectingSet_fieldReduction`
equals $1$ and any $(1, 0)$-intersecting set $S$ of $k$-dimensional subspaces with respect to $U$
satisfies $|S| \le \binom{u}{1}_q$. -/
theorem ncard_le_qBinom_one_of_isLTIntersectingSet_fieldReduction
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k r u : ℕ} {U : Submodule F V} {S : Set (Submodule F V)}
    (hk : 1 ≤ k)
    (hV : Module.finrank F V = r * k) (hU : Module.finrank F U = u)
    (hS : IsLTIntersectingSet k U 1 0 S) :
    ((qBinom (Nat.card F) (r * k - 1) ((1 - 1) * (k - 1)) : ℝ) /
        (qBinom (Nat.card F) (1 * k - 1) ((1 - 1) * (k - 1)) : ℝ) = 1) ∧
      S.ncard ≤ qBinom (Nat.card F) u 1 := by
  have hS' : IsLTIntersectingSet (1 * k) U 1 ((1 - 1) * k) S := by
    simpa only [one_mul, Nat.sub_self, zero_mul] using hS
  have hnat := ncard_mul_qBinom_le_of_isLTIntersectingSet_fieldReduction
    (h := 1) le_rfl hk hV hU hS'
  simp only [Nat.sub_self, zero_mul, qBinom_zero_right, mul_one] at hnat ⊢
  exact ⟨div_one _, hnat⟩

end FieldReductionUpperBound

/-! ### 5. Concrete Non-Degenerate Binary Witnesses -/

section ConcreteWitnesses

/-- Concrete intended-domain witness over `ZMod 2` and `GaloisField 2 2` ($k = 2$, $r = 3$,
$u = 3$, $h = 2$): field reduction of
`Projectivization.stdFieldSubspace (ZMod 2) (GaloisField 2 2) 3` produces a $(2, 2)$-intersecting
set of $4$-dimensional subspaces in `Fin 6 → ZMod 2` of exact cardinality $\binom{3}{2}_2 = 7$,
witnessing $7 \le m_2(6, 4, 3, 2, 2) \le 35$. -/
theorem fieldReductionCode_stdFieldSubspace_galoisField_two_two :
    let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2)
      (GaloisField.finrank 2 two_ne_zero)
    let ψ := Projectivization.fieldReductionEquiv b 3
    let 𝒰 := Projectivization.stdFieldSubspace (ZMod 2) (GaloisField 2 2) 3
    let S := fieldReductionCode (GaloisField 2 2) ψ 𝒰 2
    IsLTIntersectingSet 4 (𝒰.map ψ.toLinearMap) 2 2 S ∧
      Module.finrank (ZMod 2) (𝒰.map ψ.toLinearMap) = 3 ∧
      S.ncard = 7 ∧
      7 ≤ maxLTIntersectingCard (ZMod 2) (Fin 6 → ZMod 2) 4 3 2 2 ∧
      maxLTIntersectingCard (ZMod 2) (Fin 6 → ZMod 2) 4 3 2 2 ≤ 35 := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2)
    (GaloisField.finrank 2 two_ne_zero)
  let ψ := Projectivization.fieldReductionEquiv b 3
  let 𝒰 := Projectivization.stdFieldSubspace (ZMod 2) (GaloisField 2 2) 3
  let U : Submodule (ZMod 2) (Fin 6 → ZMod 2) := 𝒰.map ψ.toLinearMap
  let S : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) := fieldReductionCode (GaloisField 2 2) ψ 𝒰 2
  have h𝒰_scat : Projectivization.IsHScattered (GaloisField 2 2) 2 𝒰 :=
    Projectivization.isHScattered_stdFieldSubspace_galoisField_two_two
  have h𝒰_dim : Module.finrank (ZMod 2) 𝒰 = 3 :=
    Projectivization.finrank_stdFieldSubspace (ZMod 2) (GaloisField 2 2) 3
  have hU_dim : Module.finrank (ZMod 2) U = 3 := by
    rw [LinearEquiv.finrank_map_eq, h𝒰_dim]
  have hhV : 2 ≤ Module.finrank (GaloisField 2 2) (Fin 3 → GaloisField 2 2) := by
    rw [Module.finrank_fin_fun]; decide
  have hmain := fieldReductionCode_isLTIntersectingSet_and_ncard_of_isHScattered
    ψ (h := 2) (u := 3) (by decide) hhV h𝒰_dim h𝒰_scat
  have hk_dim : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 two_ne_zero
  have h4 : 2 * Module.finrank (ZMod 2) (GaloisField 2 2) = 4 := by rw [hk_dim]
  have h2 : (2 - 1) * Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := by rw [hk_dim]
  have hIS : IsLTIntersectingSet 4 U 2 2 S := by
    have h1 := hmain.1
    rwa [h4, h2] at h1
  have hq7 : qBinom 2 3 2 = 7 := by decide
  have hS_card : S.ncard = 7 := by
    have h2' := hmain.2
    rwa [Nat.card_zmod, hq7] at h2'
  have hlb : 7 ≤ maxLTIntersectingCard (ZMod 2) (Fin 6 → ZMod 2) 4 3 2 2 := by
    have hle := hIS.ncard_le_maxLTIntersectingCardWith
    rw [hS_card, ← maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU_dim] at hle
    exact hle
  have hub : maxLTIntersectingCard (ZMod 2) (Fin 6 → ZMod 2) 4 3 2 2 ≤ 35 := by
    have hV6 : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 3 * 2 := by simp
    rw [maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU_dim]
    obtain ⟨S₀, hS₀, hcard₀⟩ :=
      exists_isLTIntersectingSet_ncard_eq_maxLTIntersectingCardWith
        (ZMod 2) (Fin 6 → ZMod 2) 4 U 2 2
    have hmul := ncard_mul_qBinom_le_of_isLTIntersectingSet_fieldReduction
      (h := 2) (k := 2) (r := 3) (u := 3) (by decide) (by decide) hV6 hU_dim hS₀
    rw [hcard₀, Nat.card_zmod] at hmul
    have hq221 : qBinom 2 (2 * 2 - 2) ((2 - 1) * (2 - 1)) = 3 := by decide
    have hq241 : qBinom 2 (3 * 2 - 2) ((2 - 1) * (2 - 1)) = 15 := by decide
    rw [hq221, hq7, hq241] at hmul
    omega
  exact ⟨hIS, hU_dim, hS_card, hlb, hub⟩

/-- Concrete $h = 1$ optimality witness over `ZMod 2` and `GaloisField 2 2` ($k = 2$, $r = 3$,
$u = 3$): `maxLTIntersectingCard (ZMod 2) (Fin 6 → ZMod 2) 2 3 1 0 = 7`. -/
theorem maxLTIntersectingCard_zmod_two_fin_six_two_three_one_zero :
    maxLTIntersectingCard (ZMod 2) (Fin 6 → ZMod 2) 2 3 1 0 = 7 := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2)
    (GaloisField.finrank 2 two_ne_zero)
  let ψ := Projectivization.fieldReductionEquiv b 3
  let 𝒰 := Projectivization.stdFieldSubspace (ZMod 2) (GaloisField 2 2) 3
  let U : Submodule (ZMod 2) (Fin 6 → ZMod 2) := 𝒰.map ψ.toLinearMap
  let S : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) := fieldReductionCode (GaloisField 2 2) ψ 𝒰 1
  have h𝒰_scat : Projectivization.IsHScattered (GaloisField 2 2) 1 𝒰 :=
    Projectivization.isHScattered_stdFieldSubspace (ZMod 2) (GaloisField 2 2) 3 1
  have h𝒰_dim : Module.finrank (ZMod 2) 𝒰 = 3 :=
    Projectivization.finrank_stdFieldSubspace (ZMod 2) (GaloisField 2 2) 3
  have hU_dim : Module.finrank (ZMod 2) U = 3 := by
    rw [LinearEquiv.finrank_map_eq, h𝒰_dim]
  have hhV : 1 ≤ Module.finrank (GaloisField 2 2) (Fin 3 → GaloisField 2 2) := by
    rw [Module.finrank_fin_fun]; decide
  have hmain := ncard_fieldReductionCode_one_eq_qBinom ψ hhV h𝒰_dim h𝒰_scat
  have hk_dim : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 two_ne_zero
  have hIS : IsLTIntersectingSet 2 U 1 0 S := by
    have h1 := hmain.1
    rwa [hk_dim] at h1
  have hq7 : qBinom 2 3 1 = 7 := qBinom_two_three_one
  have hS_card : S.ncard = 7 := by
    have h2 := hmain.2
    rwa [Nat.card_zmod, hq7] at h2
  rw [maxLTIntersectingCard_eq_maxLTIntersectingCardWith hU_dim]
  refine le_antisymm ?_ ?_
  · obtain ⟨S₀, hS₀, hcard₀⟩ :=
      exists_isLTIntersectingSet_ncard_eq_maxLTIntersectingCardWith
        (ZMod 2) (Fin 6 → ZMod 2) 2 U 1 0
    have hV6 : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 3 * 2 := by simp
    have hub := (ncard_le_qBinom_one_of_isLTIntersectingSet_fieldReduction
      (k := 2) (r := 3) (u := 3) (by decide) hV6 hU_dim hS₀).2
    rw [hcard₀, Nat.card_zmod, hq7] at hub
    exact hub
  · exact hS_card ▸ hIS.ncard_le_maxLTIntersectingCardWith

end ConcreteWitnesses

end Papers.arxiv_2607_07479
