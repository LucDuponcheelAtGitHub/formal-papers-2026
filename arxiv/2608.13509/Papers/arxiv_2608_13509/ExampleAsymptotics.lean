module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jack Heimrath,
   Bernd Sing, Nicolás Sirolli, Caylee Spivey, Michael Wijaya, "The distribution of $k$-free
   ideals in ray class groups", arXiv:2608.13509, https://arxiv.org/abs/2608.13509. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13509.Defs
public import Papers.arxiv_2608_13509.ExampleCbrt7ClassGroup
public import Papers.arxiv_2608_13509.ExampleCbrt7Invariants
public import Papers.arxiv_2608_13509.ExampleSqrt5

import Papers.arxiv_2608_13509.MainTheorem
import Papers.arxiv_2608_13509.Specializations

/-!
# Worked Asymptotic Formulas for $\mathbb{Q}(\sqrt{5})$ and $\mathbb{Q}(\sqrt[3]{7})$

This module combines the specialized asymptotic distribution theorems for $k$-free ideals in ray
classes and ordinary ideal class groups with the explicit algebraic invariants computed for
$K = \mathbb{Q}(\sqrt{5})$ modulo $\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ and for
$K = \mathbb{Q}(\sqrt[3]{7})$ (`arXiv:2608.13509`), and exhibits concrete non-degenerate number
field and modulus witnesses across all three error-term regimes of the main tuple asymptotic
theorem.

To preserve exact axiom hygiene:
* All ray-class asymptotic formulas for $K = \mathbb{Q}(\sqrt{5})$ modulo
  $\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ (`example_sqrt5_asymptotic_sq`,
  `example_sqrt5_asymptotic_ge_three`, `example_sqrt5_asymptotic_sq_explicit`,
  `example_sqrt5_asymptotic_ge_three_explicit`, `ratAdjoinGoldenRatio_asymptotic_sq`,
  `ratAdjoinGoldenRatio_asymptotic_ge_three`, and
  `thm_main_theorem_critical_witness_sqrt5_modulusFour`) are derived from the Lang-exponent
  ray-class specializations ($\delta = 1/d$) and depend strictly on standard Lean axioms.
* The improved Landau-exponent class-group asymptotic formulas for $K = \mathbb{Q}(\sqrt[3]{7})$
  (`example_cbrt7_asymptotic_sq`, `example_cbrt7_asymptotic_ge_three`,
  `ratAdjoinCbrt7_asymptotic_sq`, `ratAdjoinCbrt7_asymptotic_ge_three`,
  `ratAdjoinCbrt7_asymptotic_sq_classes`, `ratAdjoinCbrt7_asymptotic_ge_three_classes`) and the
  trivial-modulus regime witnesses (`thm_main_theorem_subcritical_witness_sqrt5`,
  `thm_main_theorem_critical_witness_cbrt7`, `thm_main_theorem_supercritical_witness_cbrt7`)
  invoke `PaperLib.NumberField.landau_narkiewicz_rayClassIdealCountingFunction_sub` under standard
  Lean axioms.

## Main declarations

* `example_sqrt5_asymptotic_sq`, `example_sqrt5_asymptotic_ge_three`,
  `example_sqrt5_asymptotic_sq_explicit`, `example_sqrt5_asymptotic_ge_three_explicit`:
  asymptotic distribution of squarefree and $k$-free ($k \ge 3$) integral ideals in each ray class
  modulo $\langle 4 \rangle \infty_1 \infty_2$ over $\mathbb{Q}(\sqrt{5})$, proved under standard
  Lean axioms.
* `ratAdjoinGoldenRatio_asymptotic_sq`, `ratAdjoinGoldenRatio_asymptotic_ge_three`: concrete
  instantiations on `RatAdjoinGoldenRatio`, proved under standard Lean axioms.
* `example_cbrt7_asymptotic_sq`, `example_cbrt7_asymptotic_ge_three`: asymptotic distribution of
  squarefree and $k$-free ($k \ge 3$) integral ideals in each ordinary ideal class of
  $\mathbb{Q}(\sqrt[3]{7})$.
* `ratAdjoinCbrt7_asymptotic_sq`, `ratAdjoinCbrt7_asymptotic_ge_three`,
  `ratAdjoinCbrt7_asymptotic_sq_classes`, `ratAdjoinCbrt7_asymptotic_ge_three_classes`: concrete
  instantiations on `RatAdjoinCbrt7` and its three explicit ideal classes
  $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$.
* `thm_main_theorem_subcritical_witness_sqrt5`,
  `thm_main_theorem_critical_witness_sqrt5_modulusFour`,
  `thm_main_theorem_critical_witness_cbrt7`,
  `thm_main_theorem_supercritical_witness_cbrt7`: concrete intended-domain witnesses inhabiting
  the subcritical ($< 1$), critical ($= 1$), and supercritical ($> 1$) error-term regimes of
  `thm_main_theorem`.

## Source correspondence

* `ideals-in-ray-classes.tex` (`arXiv:2608.13509`):
  * Section 1.3, Example 1.8 (lines 804--823): `example_cbrt7_asymptotic_sq`,
    `example_cbrt7_asymptotic_ge_three`, `ratAdjoinCbrt7_asymptotic_sq`,
    `ratAdjoinCbrt7_asymptotic_ge_three`, `ratAdjoinCbrt7_asymptotic_sq_classes`,
    `ratAdjoinCbrt7_asymptotic_ge_three_classes`.
  * Section 1.3, Example 1.9 (lines 951--993): `example_sqrt5_asymptotic_sq`,
    `example_sqrt5_asymptotic_ge_three`, `example_sqrt5_asymptotic_sq_explicit`,
    `example_sqrt5_asymptotic_ge_three_explicit`, `ratAdjoinGoldenRatio_asymptotic_sq`,
    `ratAdjoinGoldenRatio_asymptotic_ge_three`.
  * Section 1.2, Theorem 1.1 (`\label{thm:main-theorem}`, `\label{eqn:main-error-term}`):
    `thm_main_theorem_subcritical_witness_sqrt5`,
    `thm_main_theorem_critical_witness_sqrt5_modulusFour`,
    `thm_main_theorem_critical_witness_cbrt7`,
    `thm_main_theorem_supercritical_witness_cbrt7`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_13509

open Asymptotics Filter IsDedekindDomain NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField
open scoped nonZeroDivisors NumberField Topology

private theorem isBigO_congr_forall_asymptotics {f₁ f₂ g₁ g₂ : ℝ → ℝ} (h : f₁ =O[atTop] g₁)
    (hf : ∀ X, f₁ X = f₂ X) (hg : ∀ X, g₁ X = g₂ X) : f₂ =O[atTop] g₂ :=
  h.congr' (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall hg)

/-! ### 1. Worked Ray-Class Asymptotics for $\mathbb{Q}(\sqrt{5})$ -/

private theorem sqrt5_rayMainTerm_eq {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (k : ℕ) (X : ℝ) :
    rayResidue (sqrt5ModulusFour (K := K)) / dedekindZetaReal K k *
        eulerFactorModulus (sqrt5ModulusFour (K := K)) k * X =
      sqrt5MainTermConst k * (X / dedekindZetaReal K k) := by
  rw [← tupleMainTermCoeff_one, sqrt5_tupleMainTerm_eq_const_mul_div hmin hgen k X]

/-- Asymptotic formula for squarefree ($k = 2$) integral ideals in a ray class $\mathfrak{A}$
modulo $\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ over $K = \mathbb{Q}(\sqrt{5})$:
$Q_K^2(X; \mathfrak{A}) = C_K(\mathfrak{m}, 2) \frac{X}{\zeta_K(2)} + O(X^{1/2} \log X)$, proved
under standard Lean axioms. -/
theorem example_sqrt5_asymptotic_sq {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (𝔄 : RayClassGroup (sqrt5ModulusFour (K := K))) :
    (fun X : ℝ ↦
      (kFreeRayClassCount (sqrt5ModulusFour (K := K)) 2 X 𝔄 : ℝ) -
        sqrt5MainTermConst 2 * (X / dedekindZetaReal K 2))
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X := by
  refine isBigO_congr_forall_asymptotics
    (thm_kFree_rayClass_deg_two_sq (sqrt5ModulusFour (K := K))
      (Sqrt5.finrank_eq_two hmin hgen) 𝔄)
    (fun X ↦ ?_) (fun _ ↦ rfl)
  have hmain := sqrt5_rayMainTerm_eq hmin hgen 2 X
  norm_num at hmain
  rw [hmain]

/-- Asymptotic formula for $k$-free ($k \ge 3$) integral ideals in a ray class $\mathfrak{A}$
modulo $\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ over $K = \mathbb{Q}(\sqrt{5})$:
$Q_K^k(X; \mathfrak{A}) = C_K(\mathfrak{m}, k) \frac{X}{\zeta_K(k)} + O(X^{1/2})$, proved under
standard Lean axioms. -/
theorem example_sqrt5_asymptotic_ge_three {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {k : ℕ} (hk : 3 ≤ k) (𝔄 : RayClassGroup (sqrt5ModulusFour (K := K))) :
    (fun X : ℝ ↦
      (kFreeRayClassCount (sqrt5ModulusFour (K := K)) k X 𝔄 : ℝ) -
        sqrt5MainTermConst k * (X / dedekindZetaReal K k))
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  isBigO_congr_forall_asymptotics
    (thm_kFree_rayClass_deg_two_ge_three (sqrt5ModulusFour (K := K))
      (Sqrt5.finrank_eq_two hmin hgen) hk 𝔄)
    (fun X ↦ by rw [sqrt5_rayMainTerm_eq hmin hgen k X]) (fun _ ↦ rfl)

/-- Expanded radical-form asymptotic formula for squarefree ($k = 2$) integral ideals in a ray
class modulo $\langle 4 \rangle \infty_1 \infty_2$ over $\mathbb{Q}(\sqrt{5})$, proved under
standard Lean axioms. -/
theorem example_sqrt5_asymptotic_sq_explicit {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (𝔄 : RayClassGroup (sqrt5ModulusFour (K := K))) :
    (fun X : ℝ ↦
      (kFreeRayClassCount (sqrt5ModulusFour (K := K)) 2 X 𝔄 : ℝ) -
        3 / (8 * Real.sqrt 5) * Real.log ((1 + Real.sqrt 5) / 2) *
          (1 - 1 / (4 : ℝ) ^ 2)⁻¹ * (X / dedekindZetaReal K 2))
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X :=
  isBigO_congr_forall_asymptotics (example_sqrt5_asymptotic_sq hmin hgen 𝔄)
    (fun _ ↦ by rw [sqrt5MainTermConst_def]) (fun _ ↦ rfl)

/-- Expanded radical-form asymptotic formula for $k$-free ($k \ge 3$) integral ideals in a ray
class modulo $\langle 4 \rangle \infty_1 \infty_2$ over $\mathbb{Q}(\sqrt{5})$, proved under
standard Lean axioms. -/
theorem example_sqrt5_asymptotic_ge_three_explicit {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {k : ℕ} (hk : 3 ≤ k) (𝔄 : RayClassGroup (sqrt5ModulusFour (K := K))) :
    (fun X : ℝ ↦
      (kFreeRayClassCount (sqrt5ModulusFour (K := K)) k X 𝔄 : ℝ) -
        3 / (8 * Real.sqrt 5) * Real.log ((1 + Real.sqrt 5) / 2) *
          (1 - 1 / (4 : ℝ) ^ k)⁻¹ * (X / dedekindZetaReal K k))
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  isBigO_congr_forall_asymptotics (example_sqrt5_asymptotic_ge_three hmin hgen hk 𝔄)
    (fun _ ↦ by rw [sqrt5MainTermConst_def]) (fun _ ↦ rfl)

/-- Concrete squarefree ($k = 2$) ray-class asymptotic formula on `RatAdjoinGoldenRatio` modulo
`sqrt5ModulusFour`, proved under standard Lean axioms. -/
theorem ratAdjoinGoldenRatio_asymptotic_sq
    (𝔄 : RayClassGroup (sqrt5ModulusFour (K := RatAdjoinGoldenRatio))) :
    (fun X : ℝ ↦
      (kFreeRayClassCount (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)) 2 X 𝔄 : ℝ) -
        sqrt5MainTermConst 2 * (X / dedekindZetaReal RatAdjoinGoldenRatio 2))
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X :=
  example_sqrt5_asymptotic_sq minpoly_goldenRatioInt adjoin_goldenRatioInt 𝔄

/-- Concrete $k$-free ($k \ge 3$) ray-class asymptotic formula on `RatAdjoinGoldenRatio` modulo
`sqrt5ModulusFour`, proved under standard Lean axioms. -/
theorem ratAdjoinGoldenRatio_asymptotic_ge_three {k : ℕ} (hk : 3 ≤ k)
    (𝔄 : RayClassGroup (sqrt5ModulusFour (K := RatAdjoinGoldenRatio))) :
    (fun X : ℝ ↦
      (kFreeRayClassCount (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)) k X 𝔄 : ℝ) -
        sqrt5MainTermConst k * (X / dedekindZetaReal RatAdjoinGoldenRatio k))
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  example_sqrt5_asymptotic_ge_three minpoly_goldenRatioInt adjoin_goldenRatioInt hk 𝔄

/-! ### 2. Worked Class-Group Asymptotics for $\mathbb{Q}(\sqrt[3]{7})$ -/

private theorem cbrt7_classMainTerm_eq {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 3 - C 7) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (s : ℝ) :
    NumberField.dedekindZeta_residue K / ((NumberField.classNumber K : ℝ) * dedekindZetaReal K s) =
      2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal K s) *
        Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) := by
  rw [← div_div, cbrt7_dedekindZeta_residue_div_classNumber hmin hgen, mul_div_right_comm, div_div]

/-- Asymptotic formula for squarefree ($k = 2$) integral ideals in an ordinary ideal class
$\mathfrak{C} \in \mathrm{Cl}_K$ of $K = \mathbb{Q}(\sqrt[3]{7})$:
$Q_K^2(X; \mathfrak{C}) = \frac{2\pi}{\sqrt{1323}\,\zeta_K(2)}
\log(4 + 2\sqrt[3]{7} + \sqrt[3]{49}) X + O(X^{1/2} \log X)$. -/
theorem example_cbrt7_asymptotic_sq {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 3 - C 7) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (ℭ : ClassGroup (𝓞 K)) :
    (fun X : ℝ ↦
      (kFreeClassCount K 2 X ℭ : ℝ) -
        2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal K 2) *
          Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X :=
  isBigO_congr_forall_asymptotics
    (thm_kFree_classGroup_deg_three_sq (cbrt7_finrank_eq_three hmin hgen) ℭ)
    (fun _ ↦ by rw [cbrt7_classMainTerm_eq hmin hgen 2]) (fun _ ↦ rfl)

/-- Asymptotic formula for $k$-free ($k \ge 3$) integral ideals in an ordinary ideal class
$\mathfrak{C} \in \mathrm{Cl}_K$ of $K = \mathbb{Q}(\sqrt[3]{7})$:
$Q_K^k(X; \mathfrak{C}) = \frac{2\pi}{\sqrt{1323}\,\zeta_K(k)}
\log(4 + 2\sqrt[3]{7} + \sqrt[3]{49}) X + O(X^{1/2})$. -/
theorem example_cbrt7_asymptotic_ge_three {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 3 - C 7) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {k : ℕ} (hk : 3 ≤ k) (ℭ : ClassGroup (𝓞 K)) :
    (fun X : ℝ ↦
      (kFreeClassCount K k X ℭ : ℝ) -
        2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal K k) *
          Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  isBigO_congr_forall_asymptotics
    (thm_kFree_classGroup_deg_three_ge_three (cbrt7_finrank_eq_three hmin hgen) hk ℭ)
    (fun _ ↦ by rw [cbrt7_classMainTerm_eq hmin hgen k]) (fun _ ↦ rfl)

/-- Concrete squarefree ($k = 2$) class-group asymptotic formula on `RatAdjoinCbrt7`. -/
theorem ratAdjoinCbrt7_asymptotic_sq (ℭ : ClassGroup (𝓞 RatAdjoinCbrt7)) :
    (fun X : ℝ ↦
      (kFreeClassCount RatAdjoinCbrt7 2 X ℭ : ℝ) -
        2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal RatAdjoinCbrt7 2) *
          Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X :=
  example_cbrt7_asymptotic_sq minpoly_cbrt7Int adjoin_cbrt7Int ℭ

/-- Concrete $k$-free ($k \ge 3$) class-group asymptotic formula on `RatAdjoinCbrt7`. -/
theorem ratAdjoinCbrt7_asymptotic_ge_three {k : ℕ} (hk : 3 ≤ k)
    (ℭ : ClassGroup (𝓞 RatAdjoinCbrt7)) :
    (fun X : ℝ ↦
      (kFreeClassCount RatAdjoinCbrt7 k X ℭ : ℝ) -
        2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal RatAdjoinCbrt7 k) *
          Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) * X)
      =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) :=
  example_cbrt7_asymptotic_ge_three minpoly_cbrt7Int adjoin_cbrt7Int hk ℭ

/-- Explicit squarefree ($k = 2$) asymptotic formulas for all three ideal classes
$\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$ of `RatAdjoinCbrt7`. -/
theorem ratAdjoinCbrt7_asymptotic_sq_classes :
    ((fun X : ℝ ↦
        (kFreeClassCount RatAdjoinCbrt7 2 X (cbrt7Class1 RatAdjoinCbrt7) : ℝ) -
          2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal RatAdjoinCbrt7 2) *
            Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) * X)
        =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X) ∧
      ((fun X : ℝ ↦
        (kFreeClassCount RatAdjoinCbrt7 2 X (cbrt7Class2 cbrt7Int) : ℝ) -
          2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal RatAdjoinCbrt7 2) *
            Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) * X)
        =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X) ∧
      ((fun X : ℝ ↦
        (kFreeClassCount RatAdjoinCbrt7 2 X (cbrt7Class3 cbrt7Int) : ℝ) -
          2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal RatAdjoinCbrt7 2) *
            Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) * X)
        =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X) :=
  ⟨ratAdjoinCbrt7_asymptotic_sq (cbrt7Class1 RatAdjoinCbrt7),
    ratAdjoinCbrt7_asymptotic_sq (cbrt7Class2 cbrt7Int),
    ratAdjoinCbrt7_asymptotic_sq (cbrt7Class3 cbrt7Int)⟩

/-- Explicit $k$-free ($k \ge 3$) asymptotic formulas for all three ideal classes
$\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$ of `RatAdjoinCbrt7`. -/
theorem ratAdjoinCbrt7_asymptotic_ge_three_classes {k : ℕ} (hk : 3 ≤ k) :
    ((fun X : ℝ ↦
        (kFreeClassCount RatAdjoinCbrt7 k X (cbrt7Class1 RatAdjoinCbrt7) : ℝ) -
          2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal RatAdjoinCbrt7 k) *
            Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) * X)
        =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2)) ∧
      ((fun X : ℝ ↦
        (kFreeClassCount RatAdjoinCbrt7 k X (cbrt7Class2 cbrt7Int) : ℝ) -
          2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal RatAdjoinCbrt7 k) *
            Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) * X)
        =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2)) ∧
      ((fun X : ℝ ↦
        (kFreeClassCount RatAdjoinCbrt7 k X (cbrt7Class3 cbrt7Int) : ℝ) -
          2 * Real.pi / (Real.sqrt 1323 * dedekindZetaReal RatAdjoinCbrt7 k) *
            Real.log (4 + 2 * (7 : ℝ) ^ ((3 : ℝ)⁻¹) + (49 : ℝ) ^ ((3 : ℝ)⁻¹)) * X)
        =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2)) :=
  ⟨ratAdjoinCbrt7_asymptotic_ge_three hk (cbrt7Class1 RatAdjoinCbrt7),
    ratAdjoinCbrt7_asymptotic_ge_three hk (cbrt7Class2 cbrt7Int),
    ratAdjoinCbrt7_asymptotic_ge_three hk (cbrt7Class3 cbrt7Int)⟩

/-! ### 3. Concrete Intended-Domain Witnesses Across All Three Error-Term Regimes -/

/-- Concrete witness for the subcritical regime $k(r - \delta_d(\mathfrak{m})) < 1$ of
`thm_main_theorem`: on $K = \mathbb{Q}(\sqrt{5})$ (`RatAdjoinGoldenRatio`) with the trivial
modulus $\mathfrak{m} = (1)$, $k = 2$, and $r = 1$, one has $\delta_2(\mathfrak{m}) = 2/3$,
$2(1 - \delta_2(\mathfrak{m})) = 2/3 < 1$, positive main-term coefficient, and remainder
$O(X^{1/2})$. -/
theorem thm_main_theorem_subcritical_witness_sqrt5 :
    ((2 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - deltaModulus (Modulus.one RatAdjoinGoldenRatio)) < 1 ∧
      0 < tupleMainTermCoeff (Modulus.one RatAdjoinGoldenRatio) 2 1 ∧
      ∀ 𝔄 : Fin 1 → RayClassGroup (Modulus.one RatAdjoinGoldenRatio),
        (fun X : ℝ ↦
          (relKFreeRayClassTupleCount (Modulus.one RatAdjoinGoldenRatio) 2 1 X 𝔄 : ℝ) -
            tupleMainTermCoeff (Modulus.one RatAdjoinGoldenRatio) 2 1 * X ^ 1)
          =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) := by
  have hd : Module.finrank ℚ RatAdjoinGoldenRatio = 2 :=
    Sqrt5.finrank_eq_two minpoly_goldenRatioInt adjoin_goldenRatioInt
  have hreg :
      ((2 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - deltaModulus (Modulus.one RatAdjoinGoldenRatio)) < 1 := by
    rw [deltaModulus_one, hd]; norm_num
  refine ⟨hreg, tupleMainTermCoeff_pos _ (by norm_num), fun 𝔄 ↦ ?_⟩
  refine isBigO_congr_forall_asymptotics
    (thm_main_theorem_lt_one (Modulus.one RatAdjoinGoldenRatio)
      (by omega : 1 ≤ 2) le_rfl (by omega : 1 < 2 * 1) hreg 𝔄)
    (fun _ ↦ rfl) (fun _ ↦ by norm_num)

/-- Concrete ray-class witness for the critical regime $k(r - \delta_d(\mathfrak{m})) = 1$: on
$K = \mathbb{Q}(\sqrt{5})$ (`RatAdjoinGoldenRatio`) with the nontrivial modulus
$\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ (`sqrt5ModulusFour`), $k = 2$, and $r = 1$,
one has $\delta_2(\mathfrak{m}) = 1/2$, $2(1 - \delta_2(\mathfrak{m})) = 1$, positive main-term
coefficient, and remainder $O(X^{1/2} \log X)$, proved under standard Lean axioms. -/
theorem thm_main_theorem_critical_witness_sqrt5_modulusFour :
    ((2 : ℕ) : ℝ) *
        (((1 : ℕ) : ℝ) - deltaModulus (sqrt5ModulusFour (K := RatAdjoinGoldenRatio))) = 1 ∧
      0 < tupleMainTermCoeff (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)) 2 1 ∧
      ∀ 𝔄 : Fin 1 → RayClassGroup (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)),
        (fun X : ℝ ↦
          (relKFreeRayClassTupleCount
              (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)) 2 1 X 𝔄 : ℝ) -
            tupleMainTermCoeff (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)) 2 1 * X ^ 1)
          =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X := by
  have hd : Module.finrank ℚ RatAdjoinGoldenRatio = 2 :=
    Sqrt5.finrank_eq_two minpoly_goldenRatioInt adjoin_goldenRatioInt
  have hδ : deltaModulus (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)) = 1 / 2 :=
    sqrt5_deltaModulus_modulusFour minpoly_goldenRatioInt adjoin_goldenRatioInt
  have hreg : ((2 : ℕ) : ℝ) *
      (((1 : ℕ) : ℝ) - deltaModulus (sqrt5ModulusFour (K := RatAdjoinGoldenRatio))) = 1 := by
    rw [hδ]; norm_num
  have hreg_inv :
      ((2 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - (Module.finrank ℚ RatAdjoinGoldenRatio : ℝ)⁻¹) = 1 := by
    rw [hd]; norm_num
  refine ⟨hreg, tupleMainTermCoeff_pos _ (by norm_num), fun 𝔄 ↦ ?_⟩
  refine isBigO_congr_forall_asymptotics
    (isBigO_relKFreeRayClassTupleCount_inv_finrank
      (sqrt5ModulusFour (K := RatAdjoinGoldenRatio)) (by omega : 1 ≤ 2) le_rfl
      (by omega : 1 < 2 * 1) 𝔄)
    (fun _ ↦ rfl) fun X ↦ ?_
  rw [tupleErrorRateOfDelta_of_eq_one hreg_inv, hd]
  norm_num

/-- Concrete cubic class-group witness for the critical regime
$k(r - \delta_d(\mathfrak{m})) = 1$ of `thm_main_theorem`: on $K = \mathbb{Q}(\sqrt[3]{7})$
(`RatAdjoinCbrt7`) with the trivial modulus $\mathfrak{m} = (1)$, $k = 2$, and $r = 1$, one has
$\delta_3(\mathfrak{m}) = 1/2$, $2(1 - \delta_3(\mathfrak{m})) = 1$, positive main-term
coefficient, and remainder $O(X^{1/2} \log X)$. -/
theorem thm_main_theorem_critical_witness_cbrt7 :
    ((2 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - deltaModulus (Modulus.one RatAdjoinCbrt7)) = 1 ∧
      0 < tupleMainTermCoeff (Modulus.one RatAdjoinCbrt7) 2 1 ∧
      ∀ 𝔄 : Fin 1 → RayClassGroup (Modulus.one RatAdjoinCbrt7),
        (fun X : ℝ ↦
          (relKFreeRayClassTupleCount (Modulus.one RatAdjoinCbrt7) 2 1 X 𝔄 : ℝ) -
            tupleMainTermCoeff (Modulus.one RatAdjoinCbrt7) 2 1 * X ^ 1)
          =O[atTop] fun X : ℝ ↦ X ^ ((1 : ℝ) / 2) * Real.log X := by
  have hδ : deltaModulus (Modulus.one RatAdjoinCbrt7) = 1 / 2 := by
    rw [deltaModulus_one, ratAdjoinCbrt7_finrank]; norm_num
  have hreg :
      ((2 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - deltaModulus (Modulus.one RatAdjoinCbrt7)) = 1 := by
    rw [hδ]; norm_num
  refine ⟨hreg, tupleMainTermCoeff_pos _ (by norm_num), fun 𝔄 ↦ ?_⟩
  refine isBigO_congr_forall_asymptotics
    (thm_main_theorem_eq_one (Modulus.one RatAdjoinCbrt7)
      (by omega : 1 ≤ 2) le_rfl (by omega : 1 < 2 * 1) hreg 𝔄)
    (fun _ ↦ rfl) fun X ↦ ?_
  rw [hδ]; norm_num

/-- Concrete tuple witness for the supercritical regime $1 < k(r - \delta_d(\mathfrak{m}))$ of
`thm_main_theorem`: on $K = \mathbb{Q}(\sqrt[3]{7})$ (`RatAdjoinCbrt7`) with the trivial modulus
$\mathfrak{m} = (1)$, $k = 2$, and $r = 2$, one has $\delta_3(\mathfrak{m}) = 1/2$,
$2(2 - \delta_3(\mathfrak{m})) = 3 > 1$, positive main-term coefficient, and remainder
$O(X^{3/2})$. -/
theorem thm_main_theorem_supercritical_witness_cbrt7 :
    1 < ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - deltaModulus (Modulus.one RatAdjoinCbrt7)) ∧
      0 < tupleMainTermCoeff (Modulus.one RatAdjoinCbrt7) 2 2 ∧
      ∀ 𝔄 : Fin 2 → RayClassGroup (Modulus.one RatAdjoinCbrt7),
        (fun X : ℝ ↦
          (relKFreeRayClassTupleCount (Modulus.one RatAdjoinCbrt7) 2 2 X 𝔄 : ℝ) -
            tupleMainTermCoeff (Modulus.one RatAdjoinCbrt7) 2 2 * X ^ 2)
          =O[atTop] fun X : ℝ ↦ X ^ ((3 : ℝ) / 2) := by
  have hδ : deltaModulus (Modulus.one RatAdjoinCbrt7) = 1 / 2 := by
    rw [deltaModulus_one, ratAdjoinCbrt7_finrank]; norm_num
  have hreg :
      1 < ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - deltaModulus (Modulus.one RatAdjoinCbrt7)) := by
    rw [hδ]; norm_num
  refine ⟨hreg, tupleMainTermCoeff_pos _ (by norm_num), fun 𝔄 ↦ ?_⟩
  refine isBigO_congr_forall_asymptotics
    (thm_main_theorem_gt_one (Modulus.one RatAdjoinCbrt7)
      (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (by omega : 1 < 2 * 2) hreg 𝔄)
    (fun _ ↦ rfl) fun X ↦ ?_
  rw [hδ]; norm_num

end Papers.arxiv_2608_13509

end
