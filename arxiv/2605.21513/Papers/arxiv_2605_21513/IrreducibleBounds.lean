module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh, "On the Natural
   Density of Monic Integer Polynomials with Roots in a Fixed Number Field", arXiv:2605.21513,
   https://arxiv.org/abs/2605.21513. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.NumberField.Norm
public import PaperLib.FieldTheory.Minpoly.Charpoly
public import PaperLib.NumberTheory.NumberField.UnitHeightCount
public import Papers.arxiv_2605_21513.ReducibleBounds

/-!
# Irreducible Component Bounds and Corollary 4.3 (Sections 2–4)

This module formalizes the geometric-number-theoretic analysis of the irreducible polynomial
component $\mathrm{irr}_n(H)$ in Section 2.4 (p. 4, ll. 158–177), Section 3 (p. 6, ll. 230–239),
and Section 4, Corollary 4.3 (pp. 6–7, ll. 266–285) of Amirali Fatehizadeh, *"On the Natural
Density of Monic Integer Polynomials with Roots in a Fixed Number Field"* (`arXiv:2605.21513`):

* **Cauchy Logarithmic Region in `logSpace F` (Section 2.4 & Section 4, Corollary 4.3)**:
  * `cauchyLogBox`: the convex symmetric region $S_H(F)$ in
    `NumberField.Units.dirichletUnitTheorem.logSpace F` bounded by the Cauchy root bound
    proportional to $\log(2H)$.
  * `cauchyLogBoxVol`: the Lebesgue volume $\mathrm{Vol}(S_H(F))$ of $S_H(F)$ in `logSpace F`,
    together with `convex_cauchyLogBox`, `isBounded_cauchyLogBox`, `cauchyLogBoxVol_eq`, and
    `mulHeight₁_unit_le_exp_of_roots_in_paramBox`.
* **Subfield Decomposition of $\mathrm{irr}_n(H)$ (Section 3, p. 6, ll. 230–239)**:
  * `irrPolysInSubfield`: irreducible polynomials in $\mathcal{B}_n(H)$ with a root in
    $\mathcal{O}_F$ for an intermediate field $F \in \mathrm{Sub}_n(K)$.
  * `irrPolys_subset_biUnion_subfieldsOfDeg`, `irrPolys_eq_empty_of_subfieldsOfDeg_eq_empty`, and
    `irrPolys_eq_empty_of_finrank_lt`: when $[K : \mathbb{Q}] < n$, $\mathrm{irr}_n(H) = \emptyset$.
* **Corollary 4.3 (Explicit Subfield Ideal-and-Unit Bound for $\#\mathrm{irr}_n(H)$, Section 4,
  pp. 6–7, ll. 266–285)**:
  * `exists_ncard_irrPolys_le_explicit`: for any number field $K$ and $n \ge 2$,
    there exist effective error constants $C_{1,F}, C_{2,F} \ge 0$ for each
    $F \in \mathrm{Sub}_n(K)$ such that for all $H \ge 1$,
    $$\#\mathrm{irr}_n(H) \le \sum_{F \in \mathrm{Sub}_n(K)}
      \left(\kappa_F H + C_{1,F} H^{1 - 1/n}\right)
      \left(\frac{w_F}{R_F} \mathrm{Vol}(S_H(F)) + C_{2,F}\right).$$
* **Asymptotic Bound for $\#\mathrm{irr}_n(H)$ (Section 3, p. 6, l. 238)**:
  * `isBigO_ncard_irrPolys`: $\#\mathrm{irr}_n(H) = O\bigl(H (\log H)^{n-1}\bigr)$ as
    $H \to \infty$.
-/

public section

namespace Papers.arxiv_2605_21513

open Asymptotics Filter IntermediateField MeasureTheory NumberField
  NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Polynomial Set
open scoped BigOperators nonZeroDivisors Pointwise Real Topology

attribute [local instance 10] Classical.propDecidable

/-- Every intermediate field $F$ of a number field $K / \mathbb{Q}$ is itself a number field. -/
local instance instNumberFieldIntermediateField {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) : NumberField F :=
  NumberField.mk

/-! ### Cauchy Logarithmic Region $S_H(F)$ and its Volume $\mathrm{Vol}(S_H(F))$ -/

/-- The convex symmetric Cauchy logarithmic region $S_H(F)$ in the logarithmic space
`NumberField.Units.dirichletUnitTheorem.logSpace F` of $\mathcal{O}_F^\times$, defined as the dilate
$\bigl(2 n^2 \log(2H)\bigr) \cdot \mathcal{B}_F$ of the unit-height body
`NumberField.Units.unitHeightBody F` (Section 2.4, p. 4, ll. 168–175; Section 4, Corollary 4.3,
p. 7, l. 274). -/
noncomputable def cauchyLogBox (F : Type*) [Field F] [NumberField F] (n H : ℕ) :
    Set (dirichletUnitTheorem.logSpace F) :=
  (2 * (n : ℝ) ^ 2 * Real.log (2 * (H : ℝ))) • NumberField.Units.unitHeightBody F

theorem cauchyLogBox_def (F : Type*) [Field F] [NumberField F] (n H : ℕ) :
    cauchyLogBox F n H =
      (2 * (n : ℝ) ^ 2 * Real.log (2 * (H : ℝ))) • NumberField.Units.unitHeightBody F := by
  rfl

/-- The Lebesgue volume $\mathrm{Vol}(S_H(F))$ of the Cauchy logarithmic region $S_H(F)$ in
`dirichletUnitTheorem.logSpace F` (Section 4, Corollary 4.3, p. 7, ll. 269, 274). -/
noncomputable def cauchyLogBoxVol (F : Type*) [Field F] [NumberField F] (n H : ℕ) : ℝ :=
  MeasureTheory.volume.real (cauchyLogBox F n H)

theorem cauchyLogBoxVol_def (F : Type*) [Field F] [NumberField F] (n H : ℕ) :
    cauchyLogBoxVol F n H = MeasureTheory.volume.real (cauchyLogBox F n H) := by
  rfl

/-- The Cauchy logarithmic region $S_H(F)$ is convex in `logSpace F`. -/
theorem convex_cauchyLogBox (F : Type*) [Field F] [NumberField F] (n H : ℕ) :
    Convex ℝ (cauchyLogBox F n H) := by
  rw [cauchyLogBox_def]
  exact (NumberField.Units.convex_unitHeightBody F).smul _

/-- The Cauchy logarithmic region $S_H(F)$ is bounded in `logSpace F`. -/
theorem isBounded_cauchyLogBox (F : Type*) [Field F] [NumberField F] (n H : ℕ) :
    Bornology.IsBounded (cauchyLogBox F n H) := by
  rw [cauchyLogBox_def]
  exact (NumberField.Units.isBounded_unitHeightBody F).smul₀ _

/-- For $H \ge 1$, the volume $\mathrm{Vol}(S_H(F))$ scales as
$\bigl(2 n^2 \log(2H)\bigr)^{\mathrm{rank}(F)} \cdot \mathrm{Vol}(\mathcal{B}_F)$. -/
theorem cauchyLogBoxVol_eq (F : Type*) [Field F] [NumberField F] (n : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    cauchyLogBoxVol F n H =
      (2 * (n : ℝ) ^ 2 * Real.log (2 * (H : ℝ))) ^ NumberField.Units.rank F *
        MeasureTheory.volume.real (NumberField.Units.unitHeightBody F) := by
  have h2H : (1 : ℝ) ≤ 2 * (H : ℝ) := by
    have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hlog : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg h2H
  have hr : 0 ≤ 2 * (n : ℝ) ^ 2 * Real.log (2 * (H : ℝ)) := by positivity
  rw [cauchyLogBoxVol_def, cauchyLogBox_def, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.addHaar_smul, NumberField.Units.finrank_eq_rank,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg (pow_nonneg hr _), ← MeasureTheory.measureReal_def]

theorem cauchyLogBoxVol_nonneg (F : Type*) [Field F] [NumberField F] (n H : ℕ) :
    0 ≤ cauchyLogBoxVol F n H := by
  rw [cauchyLogBoxVol_def]
  exact ENNReal.toReal_nonneg

/-- Multiplying $\mathrm{Vol}(S_H(F))$ by $w_F / R_F$ gives
$2^{\mathrm{rank}(F)} \cdot c_F \cdot \bigl(n^2 \log(2H)\bigr)^{\mathrm{rank}(F)}$, where
$c_F = \mathrm{unitHeightCountConst}\, F = w_F \mathrm{Vol}(\mathcal{B}_F) / R_F$. -/
theorem torsionOrder_div_regulator_mul_cauchyLogBoxVol (F : Type*) [Field F] [NumberField F]
    (n : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    (NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
        cauchyLogBoxVol F n H =
      (2 : ℝ) ^ NumberField.Units.rank F * NumberField.Units.unitHeightCountConst F *
        ((n : ℝ) ^ 2 * Real.log (2 * (H : ℝ))) ^ NumberField.Units.rank F := by
  rw [cauchyLogBoxVol_eq F n hH, NumberField.Units.unitHeightCountConst_eq_div_regulator,
    mul_assoc (2 : ℝ), mul_pow (2 : ℝ)]
  ring

/-- The Dirichlet unit rank $\mathrm{rank}(F) = r_1 + r_2 - 1$ of a number field $F$ is at most
$[F : \mathbb{Q}] - 1$ (Section 3, p. 6, l. 234). -/
theorem units_rank_le_finrank_sub_one (F : Type*) [Field F] [NumberField F] :
    NumberField.Units.rank F ≤ Module.finrank ℚ F - 1 := by
  have hcard : Fintype.card (InfinitePlace F) ≤ Module.finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq]
    calc Fintype.card (InfinitePlace F)
        = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [InfinitePlace.mult]
          split_ifs <;> decide
  rw [NumberField.Units.rank]
  omega

/-! ### Subfield Decomposition of $\mathrm{irr}_n(H)$ (Section 3, p. 6, ll. 230–239) -/

/-- The subset of irreducible polynomials $P \in \mathcal{B}_n(H)$ that have at least one root in
the ring of integers $\mathcal{O}_F$ of an intermediate field $F \subseteq K$. -/
def irrPolysInSubfield {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (n H : ℕ) : Set ℤ[X] :=
  {P ∈ paramBox n H | Irreducible (P.map (algebraMap ℤ ℚ)) ∧ ∃ α : 𝓞 F, aeval (α : F) P = 0}

@[simp]
theorem mem_irrPolysInSubfield {K : Type*} [Field K] [NumberField K]
    {F : IntermediateField ℚ K} {n H : ℕ} {P : ℤ[X]} :
    P ∈ irrPolysInSubfield F n H ↔
      P ∈ paramBox n H ∧ Irreducible (P.map (algebraMap ℤ ℚ)) ∧
        ∃ α : 𝓞 F, aeval (α : F) P = 0 := by
  rfl

theorem finite_irrPolysInSubfield {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (n H : ℕ) :
    (irrPolysInSubfield F n H).Finite :=
  (finite_paramBox n H).subset fun _ h => (mem_irrPolysInSubfield.mp h).1

/-- If $P \in \mathcal{P}_n$ is irreducible over $\mathbb{Q}$ and $\alpha \in F$ is a root of $P$
in any characteristic-zero field $F$, then $\mathrm{minpoly}\,\mathbb{Q}\,\alpha =
P.\mathrm{map}(\mathbb{Z} \to \mathbb{Q})$ and $\mathrm{minpoly}\,\mathbb{Z}\,\alpha = P$. -/
private theorem minpoly_eq_of_mem_monicIntPolys_of_irreducible {F : Type*} [Field F] [CharZero F]
    {n : ℕ} {P : ℤ[X]} (hPm : P ∈ monicIntPolys n)
    (hPirr : Irreducible (P.map (algebraMap ℤ ℚ))) {x : F} (hroot : aeval x P = 0) :
    minpoly ℚ x = P.map (algebraMap ℤ ℚ) ∧ minpoly ℤ x = P := by
  have hmon : P.Monic := (mem_monicIntPolys.mp hPm).1
  have hx_int : IsIntegral ℤ x := isIntegral_of_mem_monicIntPolys_of_aeval_eq_zero hPm hroot
  have hroot_rat : aeval x (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap]
    exact hroot
  have hmin_rat : minpoly ℚ x = P.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hPirr hroot_rat (hmon.map (algebraMap ℤ ℚ))).symm
  have hmin_int_map : (minpoly ℤ x).map (algebraMap ℤ ℚ) = P.map (algebraMap ℤ ℚ) := by
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx_int, hmin_rat]
  have hmin_int : minpoly ℤ x = P :=
    Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective hmin_int_map
  exact ⟨hmin_rat, hmin_int⟩

/-- Every $P \in \mathrm{irr}_n(H)$ generates an intermediate field $F = \mathbb{Q}(\alpha) \in
\mathrm{Sub}_n(K)$ of degree $[F : \mathbb{Q}] = n$ and belongs to `irrPolysInSubfield F n H`
(Section 3, p. 6, ll. 230–231). -/
theorem irrPolys_subset_biUnion_subfieldsOfDeg (K : Type*) [Field K] [NumberField K] (n H : ℕ) :
    irrPolys K n H ⊆ ⋃ F ∈ subfieldsOfDeg K n, irrPolysInSubfield F n H := by
  intro P hP
  obtain ⟨hPt, hPirr⟩ := mem_irrPolys.mp hP
  obtain ⟨hPr, hPb⟩ := mem_targetPolys.mp hPt
  obtain ⟨hPm, x, hroot⟩ := mem_polysWithRootIn.mp hPr
  obtain ⟨hmon, hdeg⟩ := mem_monicIntPolys.mp hPm
  obtain ⟨hmin_rat, _⟩ :=
    minpoly_eq_of_mem_monicIntPolys_of_irreducible hPm hPirr hroot
  have hx_int_Q : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let F : IntermediateField ℚ K := ℚ⟮x⟯
  have hF_deg : Module.finrank ℚ F = n := by
    rw [IntermediateField.adjoin.finrank hx_int_Q, hmin_rat,
      hmon.natDegree_map (algebraMap ℤ ℚ), hdeg]
  have hF_mem : F ∈ subfieldsOfDeg K n := mem_subfieldsOfDeg.mpr hF_deg
  let xF : F := IntermediateField.AdjoinSimple.gen ℚ x
  have hrootF : aeval xF P = 0 := by
    apply (algebraMap F K).injective
    rw [map_zero, aeval_def, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq ℤ F K]
    exact hroot
  have hxF_int : IsIntegral ℤ xF :=
    isIntegral_of_mem_monicIntPolys_of_aeval_eq_zero hPm hrootF
  let α : 𝓞 F := ⟨xF, hxF_int⟩
  rw [Set.mem_iUnion₂]
  exact ⟨F, hF_mem, mem_irrPolysInSubfield.mpr ⟨hPb, hPirr, α, hrootF⟩⟩

/-- If $\mathrm{Sub}_n(K) = \emptyset$, then $\mathrm{irr}_n(H) = \emptyset$
(Section 3, p. 6, l. 230). -/
theorem irrPolys_eq_empty_of_subfieldsOfDeg_eq_empty {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hsub : subfieldsOfDeg K n = ∅) (H : ℕ) :
    irrPolys K n H = ∅ := by
  rw [← Set.subset_empty_iff]
  refine Set.Subset.trans (irrPolys_subset_biUnion_subfieldsOfDeg K n H) ?_
  rw [hsub]
  simp

/-- If $[K : \mathbb{Q}] < n$, then $\mathrm{irr}_n(H) = \emptyset$
(Section 3, p. 6, l. 230). -/
theorem irrPolys_eq_empty_of_finrank_lt {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (h : Module.finrank ℚ K < n) (H : ℕ) :
    irrPolys K n H = ∅ :=
  irrPolys_eq_empty_of_subfieldsOfDeg_eq_empty (subfieldsOfDeg_eq_empty_of_finrank_lt K h) H

/-! ### Ideal-Norm and Unit-Height Bounds in a Fixed Subfield $F \in \mathrm{Sub}_n(K)$ -/

/-- If $F$ is a number field of degree $[F : \mathbb{Q}] = n \ge 2$, $P \in \mathcal{B}_n(H)$ is
irreducible over $\mathbb{Q}$, and $\alpha \in \mathcal{O}_F$ is a root of $P$, then $\alpha \ne 0$,
the principal ideal $\mathfrak{a} = (\alpha)\mathcal{O}_F$ is non-zero, and its absolute norm
satisfies $N(\mathfrak{a}) = |N_{F/\mathbb{Q}}(\alpha)| = |P(0)| \le H$
(Section 2.4, p. 4, l. 158; Section 3, p. 6, ll. 232–233). -/
private theorem ne_zero_and_absNorm_span_le_of_mem_irrPolysInSubfield
    {F : Type*} [Field F] [NumberField F] {n H : ℕ} (hn : 2 ≤ n)
    (hF : Module.finrank ℚ F = n) {P : ℤ[X]} (hPb : P ∈ paramBox n H)
    (hPirr : Irreducible (P.map (algebraMap ℤ ℚ))) {α : 𝓞 F} (hroot : aeval (α : F) P = 0) :
    α ≠ 0 ∧ Ideal.span ({α} : Set (𝓞 F)) ≠ ⊥ ∧
      Ideal.absNorm (Ideal.span ({α} : Set (𝓞 F))) ≤ H := by
  obtain ⟨hPm, hPcoeff⟩ := mem_paramBox.mp hPb
  obtain ⟨hmon, hdeg⟩ := mem_monicIntPolys.mp hPm
  obtain ⟨hmin_rat, _⟩ :=
    minpoly_eq_of_mem_monicIntPolys_of_irreducible hPm hPirr hroot
  have hmin_deg : (minpoly ℚ (α : F)).natDegree = n := by
    rw [hmin_rat, hmon.natDegree_map (algebraMap ℤ ℚ), hdeg]
  have hα0 : α ≠ 0 := by
    intro h0
    have hcoe0 : (α : F) = 0 := by simp [h0]
    rw [hcoe0, minpoly.zero, Polynomial.natDegree_X] at hmin_deg
    omega
  have hspan_ne : Ideal.span ({α} : Set (𝓞 F)) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hα0
  have hrel_deg : Module.finrank ℚ⟮(α : F)⟯ F = 1 := by
    have hmul := minpoly.natDegree_mul_finrank_adjoin (K := ℚ) (α : F)
    rw [hmin_deg, hF] at hmul
    nlinarith
  have hnorm_rat : Algebra.norm ℚ (α : F) = (-1 : ℚ) ^ n * (P.coeff 0 : ℚ) := by
    rw [Algebra.norm_eq_sign_mul_minpoly_coeff_zero_pow (K := ℚ) (α : F),
      hF, hrel_deg, pow_one, hmin_rat, Polynomial.coeff_map]
    rfl
  have hnorm_int_cast : ((Algebra.norm ℤ α : ℤ) : ℚ) =
      (((-1 : ℤ) ^ n * P.coeff 0 : ℤ) : ℚ) := by
    rw [Algebra.coe_norm_int, hnorm_rat]
    push_cast
    rfl
  have hnorm_int : Algebra.norm ℤ α = (-1 : ℤ) ^ n * P.coeff 0 :=
    Int.cast_injective hnorm_int_cast
  have habs : Ideal.absNorm (Ideal.span ({α} : Set (𝓞 F))) = (P.coeff 0).natAbs := by
    rw [Ideal.absNorm_span_singleton, hnorm_int, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  have hc0_le : (P.coeff 0).natAbs ≤ H :=
    le_trans (natAbs_coeff_le_coeffVecSupNorm P (by omega : 0 < n)) hPcoeff
  exact ⟨hα0, hspan_ne, habs.le.trans hc0_le⟩

/-- If $\alpha_0, \alpha \in \mathcal{O}_F \setminus \{0\}$ are two roots of polynomials
$P_0, P \in \mathcal{B}_n(H)$ ($H \ge 1$) in a number field $F$ of degree $[F : \mathbb{Q}] = n$
that differ by a unit $\alpha = (u : \mathcal{O}_F) \cdot \alpha_0$ ($u \in \mathcal{O}_F^\times$),
then $\mathrm{logEmbedding}\, F\, (Additive.ofMul\, u) \in S_H(F)$ and
$\mathrm{Height.mulHeight}_1(u : F) \le \exp\bigl(n^2 \log(2H)\bigr)$
(Section 2.4, p. 4, ll. 166–175; Section 3, p. 6, ll. 234–235). -/
theorem mulHeight₁_unit_le_exp_of_roots_in_paramBox
    {F : Type*} [Field F] [NumberField F] {n H : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    (hF : Module.finrank ℚ F = n) {P₀ P : ℤ[X]} (hP₀b : P₀ ∈ paramBox n H)
    (hPb : P ∈ paramBox n H) {α₀ : 𝓞 F} (hα₀ : α₀ ≠ 0)
    (hroot₀ : aeval (α₀ : F) P₀ = 0) (u : (𝓞 F)ˣ)
    (hroot : aeval (((u : 𝓞 F) * α₀ : 𝓞 F) : F) P = 0) :
    Height.mulHeight₁ (u : F) ≤ Real.exp ((n : ℝ) ^ 2 * Real.log (2 * (H : ℝ))) ∧
      logEmbedding F (Additive.ofMul u) ∈ cauchyLogBox F n H := by
  have h2H_ge1 : (1 : ℝ) ≤ 2 * (H : ℝ) := by
    have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hlog2H_nonneg : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg h2H_ge1
  have hα_ne : ((u : 𝓞 F) * α₀ : 𝓞 F) ≠ 0 := mul_ne_zero (Units.ne_zero u) hα₀
  have hlog_place : ∀ w : InfinitePlace F,
      |Real.log (w (u : F))| ≤ (n : ℝ) * Real.log (2 * (H : ℝ)) := by
    intro w
    have hb₀ := neg_sub_one_mul_log_le_log_place_and_le hn hH hF hP₀b hα₀ hroot₀ w
    have hb₁ := neg_sub_one_mul_log_le_log_place_and_le hn hH hF hPb hα_ne hroot w
    have hmul_w : w (((u : 𝓞 F) * α₀ : 𝓞 F) : F) = w (u : F) * w (α₀ : F) := by
      push_cast
      exact map_mul w (u : F) (α₀ : F)
    have hu_pos : 0 < w (u : F) := InfinitePlace.pos_iff.mpr (Units.coe_ne_zero u)
    have hα₀_pos : 0 < w (α₀ : F) :=
      InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hα₀)
    have hlog_add : Real.log (w (((u : 𝓞 F) * α₀ : 𝓞 F) : F)) =
        Real.log (w (u : F)) + Real.log (w (α₀ : F)) := by
      rw [hmul_w, Real.log_mul hu_pos.ne' hα₀_pos.ne']
    rw [hlog_add] at hb₁
    rw [abs_le]
    constructor <;> linarith [hb₀.1, hb₀.2, hb₁.1, hb₁.2]
  have hsum_comp :
      ∑ w : {w : InfinitePlace F // w ≠ dirichletUnitTheorem.w₀},
        |logEmbedding F (Additive.ofMul u) w| ≤
      (n : ℝ) ^ 2 * Real.log (2 * (H : ℝ)) := by
    calc ∑ w : {w : InfinitePlace F // w ≠ dirichletUnitTheorem.w₀},
          |logEmbedding F (Additive.ofMul u) w|
        = ∑ w : {w : InfinitePlace F // w ≠ dirichletUnitTheorem.w₀},
            (w.val.mult : ℝ) * |Real.log (w.val (u : F))| := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [logEmbedding_component, abs_mul, Nat.abs_cast]
      _ ≤ ∑ w : {w : InfinitePlace F // w ≠ dirichletUnitTheorem.w₀},
            (w.val.mult : ℝ) * ((n : ℝ) * Real.log (2 * (H : ℝ))) := by
          refine Finset.sum_le_sum fun w _ => ?_
          exact mul_le_mul_of_nonneg_left (hlog_place w.val) (Nat.cast_nonneg _)
      _ = (∑ w : {w : InfinitePlace F // w ≠ dirichletUnitTheorem.w₀}, (w.val.mult : ℝ)) *
            ((n : ℝ) * Real.log (2 * (H : ℝ))) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ w : InfinitePlace F, (w.mult : ℝ)) *
            ((n : ℝ) * Real.log (2 * (H : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub := Finset.sum_le_univ_sum_of_nonneg
            (f := fun w : InfinitePlace F => (w.mult : ℝ)) (fun _ => Nat.cast_nonneg _)
            (s := Finset.univ.filter (fun w : InfinitePlace F => w ≠ dirichletUnitTheorem.w₀))
          rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ] at hsub
          exact hsub
      _ = (n : ℝ) ^ 2 * Real.log (2 * (H : ℝ)) := by
          rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hF]
          ring
  have hsum_total :
      (∑ w, |logEmbedding F (Additive.ofMul u) w|) +
        |∑ w, logEmbedding F (Additive.ofMul u) w| ≤
      2 * ((n : ℝ) ^ 2 * Real.log (2 * (H : ℝ))) := by
    have htri : |∑ w, logEmbedding F (Additive.ofMul u) w| ≤
        ∑ w, |logEmbedding F (Additive.ofMul u) w| :=
      Finset.abs_sum_le_sum_abs _ _
    linarith
  have hheight_eq := TauCeti.NumberField.Units.two_mul_logHeight₁_eq_sum_abs_logEmbedding u
  have hlogH_le : Height.logHeight₁ (u : F) ≤ (n : ℝ) ^ 2 * Real.log (2 * (H : ℝ)) := by
    linarith
  have hmulH_le : Height.mulHeight₁ (u : F) ≤
      Real.exp ((n : ℝ) ^ 2 * Real.log (2 * (H : ℝ))) := by
    rw [← Real.log_le_log_iff (Height.mulHeight₁_pos (u : F)) (Real.exp_pos _),
       ← Height.logHeight₁_eq_log_mulHeight₁, Real.log_exp]
    exact hlogH_le
  have hmem_box : logEmbedding F (Additive.ofMul u) ∈ cauchyLogBox F n H := by
    have hB : (1 : ℝ) ≤ Real.exp ((n : ℝ) ^ 2 * Real.log (2 * (H : ℝ))) :=
      Real.one_le_exp (by positivity)
    have hmem1 := (NumberField.Units.logEmbedding_mem_smul_unitHeightBody_iff hB u).mp hmulH_le
    rw [Real.log_exp] at hmem1
    obtain ⟨y, hy, hy_eq⟩ := hmem1
    rw [cauchyLogBox_def]
    refine ⟨(2 : ℝ)⁻¹ • y, ?_, ?_⟩
    · rw [NumberField.Units.mem_unitHeightBody_iff] at hy ⊢
      have h1 : (∑ w, |((2 : ℝ)⁻¹ • y) w|) + |∑ w, ((2 : ℝ)⁻¹ • y) w| =
          (2 : ℝ)⁻¹ * ((∑ w, |y w|) + |∑ w, y w|) := by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), ← Finset.mul_sum, mul_add]
      rw [h1]
      linarith
    · dsimp only at hy_eq ⊢
      rw [smul_smul]
      convert hy_eq using 2
      ring
  exact ⟨hmulH_le, hmem_box⟩

/-- For any subfield $F \in \mathrm{Sub}_n(K)$ ($n \ge 2$) and $H \ge 1$, the number of irreducible
polynomials in `irrPolysInSubfield F n H` is at most the product of `idealCountLE F (H : ℝ)` and the
number of units $u \in \mathcal{O}_F^\times$ with
$\mathrm{Height.mulHeight}_1(u : F) \le \exp\bigl(n^2 \log(2H)\bigr)$
(Section 3, p. 6, ll. 232–236; Section 4, Corollary 4.3, p. 7, ll. 279–285). -/
private theorem ncard_irrPolysInSubfield_le_idealCountLE_mul_units
    {K : Type*} [Field K] [NumberField K] (F : IntermediateField ℚ K)
    {n H : ℕ} (hn : 2 ≤ n) (hH : 1 ≤ H) (hF : Module.finrank ℚ F = n) :
    (irrPolysInSubfield F n H).ncard ≤
      idealCountLE F (H : ℝ) *
        {u : (𝓞 F)ˣ |
          Height.mulHeight₁ (u : F) ≤ Real.exp ((n : ℝ) ^ 2 * Real.log (2 * (H : ℝ)))}.ncard := by
  let B : ℝ := Real.exp ((n : ℝ) ^ 2 * Real.log (2 * (H : ℝ)))
  let A_set : Set (𝓞 F) :=
    {α : 𝓞 F | ∃ P ∈ irrPolysInSubfield F n H, aeval (α : F) P = 0}
  let I_all : Set (Ideal (𝓞 F))⁰ :=
    {I : (Ideal (𝓞 F))⁰ | (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ≤ (H : ℝ)}
  let I_set : Set (Ideal (𝓞 F))⁰ :=
    {I : (Ideal (𝓞 F))⁰ | I ∈ I_all ∧
      ∃ α ∈ A_set, Ideal.span ({α} : Set (𝓞 F)) = (I : Ideal (𝓞 F))}
  let U_set : Set (𝓞 F)ˣ := {u : (𝓞 F)ˣ | Height.mulHeight₁ (u : F) ≤ B}
  have hI_all_fin : I_all.Finite := by
    refine ((Ring.HasFiniteQuotients.finite_absNorm_le H).preimage
      Subtype.coe_injective.injOn).subset ?_
    intro I hI
    change (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ≤ (H : ℝ) at hI
    change Ideal.absNorm (I : Ideal (𝓞 F)) ≤ H
    exact_mod_cast hI
  have hI_sub : I_set ⊆ I_all := fun _ hI => hI.1
  have hI_fin : I_set.Finite := hI_all_fin.subset hI_sub
  have hU_fin : U_set.Finite := NumberField.Units.finite_mulHeight₁_le B
  have hprod_fin : (I_set ×ˢ U_set).Finite := hI_fin.prod hU_fin
  let rep : (Ideal (𝓞 F))⁰ → 𝓞 F := fun I =>
    if h : I ∈ I_set then h.2.choose else 0
  have hrep_mem : ∀ {I : (Ideal (𝓞 F))⁰} (h : I ∈ I_set),
      rep I ∈ A_set ∧ Ideal.span ({rep I} : Set (𝓞 F)) = (I : Ideal (𝓞 F)) := by
    intro I h
    simp only [rep, h, ↓reduceDIte]
    exact h.2.choose_spec
  let mulGen : (Ideal (𝓞 F))⁰ × (𝓞 F)ˣ → 𝓞 F := fun p => (p.2 : 𝓞 F) * rep p.1
  have hA_sub : A_set ⊆ mulGen '' (I_set ×ˢ U_set) := by
    intro α hα
    rcases hα with ⟨P, hP_mem, hroot⟩
    have hα_in : α ∈ A_set := ⟨P, hP_mem, hroot⟩
    obtain ⟨hPb, hPirr, _⟩ := mem_irrPolysInSubfield.mp hP_mem
    obtain ⟨hα0, hspan_ne, hspan_norm⟩ :=
      ne_zero_and_absNorm_span_le_of_mem_irrPolysInSubfield hn hF hPb hPirr hroot
    let I : (Ideal (𝓞 F))⁰ :=
      ⟨Ideal.span ({α} : Set (𝓞 F)), mem_nonZeroDivisors_of_ne_zero hspan_ne⟩
    have hI_all_mem : I ∈ I_all := by
      change (Ideal.absNorm (Ideal.span ({α} : Set (𝓞 F))) : ℝ) ≤ (H : ℝ)
      exact_mod_cast hspan_norm
    have hI_in : I ∈ I_set := ⟨hI_all_mem, α, hα_in, rfl⟩
    obtain ⟨hrep_A, hrep_span⟩ := hrep_mem hI_in
    obtain ⟨P₀, hP₀_mem, hroot₀⟩ := hrep_A
    obtain ⟨hP₀b, hP₀irr, _⟩ := mem_irrPolysInSubfield.mp hP₀_mem
    obtain ⟨hrep0, _, _⟩ :=
      ne_zero_and_absNorm_span_le_of_mem_irrPolysInSubfield hn hF hP₀b hP₀irr hroot₀
    have hassoc : Associated (rep I) α :=
      Ideal.span_singleton_eq_span_singleton.mp hrep_span
    obtain ⟨u, hu⟩ := hassoc
    have hα_eq : ((u : 𝓞 F) * rep I : 𝓞 F) = α := by
      rw [mul_comm, hu]
    have hroot_u : aeval (((u : 𝓞 F) * rep I : 𝓞 F) : F) P = 0 := by
      rwa [hα_eq]
    have hu_height :=
      (mulHeight₁_unit_le_exp_of_roots_in_paramBox (by omega : 1 ≤ n) hH hF hP₀b hPb hrep0
        hroot₀ u hroot_u).1
    exact ⟨(I, u), ⟨hI_in, hu_height⟩, hα_eq⟩
  have hA_fin : A_set.Finite := (hprod_fin.image mulGen).subset hA_sub
  have hP_sub : irrPolysInSubfield F n H ⊆ (fun α : 𝓞 F => minpoly ℤ (α : F)) '' A_set := by
    intro P hP
    obtain ⟨hPb, hPirr, α, hroot⟩ := mem_irrPolysInSubfield.mp hP
    have hPm := (mem_paramBox.mp hPb).1
    have hmin := (minpoly_eq_of_mem_monicIntPolys_of_irreducible hPm hPirr hroot).2
    exact ⟨α, ⟨P, hP, hroot⟩, hmin⟩
  have hI_all_card : I_all.ncard = idealCountLE F (H : ℝ) := by
    rw [idealCountLE_def]
    exact (Nat.card_coe_set_eq I_all).symm
  calc (irrPolysInSubfield F n H).ncard
      ≤ ((fun α : 𝓞 F => minpoly ℤ (α : F)) '' A_set).ncard :=
        Set.ncard_le_ncard hP_sub (hA_fin.image _)
    _ ≤ A_set.ncard := Set.ncard_image_le hA_fin
    _ ≤ (mulGen '' (I_set ×ˢ U_set)).ncard :=
        Set.ncard_le_ncard hA_sub (hprod_fin.image mulGen)
    _ ≤ (I_set ×ˢ U_set).ncard := Set.ncard_image_le hprod_fin
    _ = I_set.ncard * U_set.ncard := Set.ncard_prod
    _ ≤ idealCountLE F (H : ℝ) * U_set.ncard := by
        rw [← hI_all_card]
        exact Nat.mul_le_mul_right U_set.ncard (Set.ncard_le_ncard hI_sub hI_all_fin)

/-- For any number field $F$ and degree $n \ge 2$, there exists a non-negative constant $C_{2,F}$
such that for all $H \ge 1$, the number of units $u \in \mathcal{O}_F^\times$ with
$\mathrm{Height.mulHeight}_1(u : F) \le \exp\bigl(n^2 \log(2H)\bigr)$ is bounded by
$\frac{w_F}{R_F} \mathrm{Vol}(S_H(F)) + C_{2,F}$
(Section 4, Corollary 4.3, p. 7, ll. 269, 282–285). -/
private theorem exists_units_cauchy_bound (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₂ ≥ (0 : ℝ), ∀ {H : ℕ}, 1 ≤ H →
      ({u : (𝓞 F)ˣ |
        Height.mulHeight₁ (u : F) ≤
          Real.exp ((n : ℝ) ^ 2 * Real.log (2 * (H : ℝ)))}.ncard : ℝ) ≤
        (NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
          cauchyLogBoxVol F n H + C₂ := by
  obtain ⟨A, hA0, hlat⟩ := NumberField.Units.exists_abs_ncard_mulHeight₁_le_sub_le F
  let cF : ℝ := NumberField.Units.unitHeightCountConst F
  have hcF_pos : 0 < cF := NumberField.Units.unitHeightCountConst_pos F
  let rF : ℕ := NumberField.Units.rank F
  let M : ℝ := max 1 (A / cF)
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  let C₂ : ℝ := A * M ^ (rF - 1)
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  refine ⟨C₂, hC₂_nonneg, fun {H} hH => ?_⟩
  let L : ℝ := (n : ℝ) ^ 2 * Real.log (2 * (H : ℝ))
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at this
    linarith
  have hlog2H_ge : Real.log 2 ≤ Real.log (2 * (H : ℝ)) :=
    Real.log_le_log (by norm_num) (by
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith)
  have hn_sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hL_ge1 : 1 ≤ L := by
    dsimp [L]
    nlinarith
  have hB_ge : Real.exp 1 ≤ Real.exp L := Real.exp_le_exp.mpr hL_ge1
  have hbound := (abs_le.mp (hlat (Real.exp L) hB_ge)).2
  rw [Real.log_exp] at hbound
  have hvol_eq := torsionOrder_div_regulator_mul_cauchyLogBoxVol F n hH
  change (NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
      cauchyLogBoxVol F n H = (2 : ℝ) ^ rF * cF * L ^ rF at hvol_eq
  rw [hvol_eq]
  have h1 : (({u : (𝓞 F)ˣ | Height.mulHeight₁ (u : F) ≤ Real.exp L}).ncard : ℝ) ≤
      cF * L ^ rF + A * L ^ (rF - 1) := by
    linarith
  refine le_trans h1 ?_
  rcases Nat.eq_zero_or_pos rF with hr0 | hr_pos
  · rw [hr0]
    dsimp [C₂]
    rw [hr0]
    simp only [Nat.zero_sub, pow_zero, mul_one]
    linarith
  · by_cases hAL : A ≤ cF * L
    · have hAL_pow : A * L ^ (rF - 1) ≤ cF * L ^ rF := by
        calc A * L ^ (rF - 1)
            ≤ (cF * L) * L ^ (rF - 1) :=
              mul_le_mul_of_nonneg_right hAL (by positivity)
          _ = cF * (L * L ^ (rF - 1)) := by ring
          _ = cF * L ^ rF := by
              rw [← pow_succ', Nat.sub_add_cancel hr_pos]
      have h2_pow : (2 : ℝ) ≤ (2 : ℝ) ^ rF := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ rF := pow_le_pow_right₀ (by norm_num) hr_pos
      have h2c : 2 * (cF * L ^ rF) ≤ (2 : ℝ) ^ rF * cF * L ^ rF := by
        calc 2 * (cF * L ^ rF) = 2 * (cF * L ^ rF) := rfl
          _ ≤ (2 : ℝ) ^ rF * (cF * L ^ rF) :=
              mul_le_mul_of_nonneg_right h2_pow (by positivity)
          _ = (2 : ℝ) ^ rF * cF * L ^ rF := by ring
      linarith
    · push Not at hAL
      have hL_le_M : L ≤ M := by
        have hdiv : L ≤ A / cF := (le_div_iff₀ hcF_pos).mpr (by linarith)
        exact le_trans hdiv (le_max_right 1 _)
      have hpow_M : A * L ^ (rF - 1) ≤ C₂ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL_le_M _) hA0
      have h1_le_2 : (1 : ℝ) ≤ (2 : ℝ) ^ rF := one_le_pow₀ (by norm_num)
      have hc_le : cF * L ^ rF ≤ (2 : ℝ) ^ rF * cF * L ^ rF := by
        calc cF * L ^ rF = 1 * (cF * L ^ rF) := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ rF * (cF * L ^ rF) :=
              mul_le_mul_of_nonneg_right h1_le_2 (by positivity)
          _ = (2 : ℝ) ^ rF * cF * L ^ rF := by ring
      linarith

/-! ### Corollary 4.3: Explicit Bound for $\#\mathrm{irr}_n(H)$ (Section 4, pp. 6–7, ll. 266–285) -/

/-- **Corollary 4.3 (Explicit Subfield Ideal-and-Unit Bound for $\#\mathrm{irr}_n(H)$)**
(Section 4, pp. 6–7, ll. 266–285):
Let $K$ be a fixed number field and $n \ge 2$ be an integer. There exist non-negative error
constants $C_1, C_2 : \mathrm{IntermediateField}\,\mathbb{Q}\,K \to \mathbb{R}$ (with
$0 \le C_1 F$ and $0 \le C_2 F$ for every $F$) such that for all $H \ge 1$:
$$\#\mathrm{irr}_n(H) \le \sum_{F \in \mathrm{Sub}_n(K)}
  \left(\kappa_F H + C_{1,F} H^{1 - 1/n}\right)
  \left(\frac{w_F}{R_F} \cdot \mathrm{Vol}(S_H(F)) + C_{2,F}\right),$$
where $\kappa_F = \mathrm{dedekindZeta\_residue}\, F$, $w_F = \mathrm{torsionOrder}\, F$,
$R_F = \mathrm{regulator}\, F$, and $\mathrm{Vol}(S_H(F)) = \mathrm{cauchyLogBoxVol}\, F\, n\, H$.
(Note: Corollary 4.3 in the paper assumes $\mathrm{Sub}_n(K) \ne \emptyset$; the sum formula
above holds unconditionally for all $K$ and $n \ge 2$, reducing to $0 \le 0$ when
$\mathrm{Sub}_n(K) = \emptyset$.) -/
theorem exists_ncard_irrPolys_le_explicit (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (C₁ C₂ : IntermediateField ℚ K → ℝ),
      (∀ F, 0 ≤ C₁ F) ∧ (∀ F, 0 ≤ C₂ F) ∧
      ∀ {H : ℕ}, 1 ≤ H →
        ((irrPolys K n H).ncard : ℝ) ≤
          ∑ F ∈ (finite_subfieldsOfDeg K n).toFinset,
            (dedekindZeta_residue F * (H : ℝ) + C₁ F * (H : ℝ) ^ (1 - 1 / (n : ℝ))) *
              ((NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
                cauchyLogBoxVol F n H + C₂ F) := by
  choose C₁ hC₁_nonneg hC₁_bound using fun F : IntermediateField ℚ K =>
    exists_idealCountLE_le_add_rpow F
  choose C₂ hC₂_nonneg hC₂_bound using fun F : IntermediateField ℚ K =>
    exists_units_cauchy_bound F hn
  refine ⟨C₁, C₂, hC₁_nonneg, hC₂_nonneg, fun {H} hH => ?_⟩
  let S := (finite_subfieldsOfDeg K n).toFinset
  have hcov : irrPolys K n H ⊆ ⋃ F ∈ S, irrPolysInSubfield F n H := by
    intro P hP
    have h1 := irrPolys_subset_biUnion_subfieldsOfDeg K n H hP
    rw [Set.mem_iUnion₂] at h1 ⊢
    obtain ⟨F, hF, hPF⟩ := h1
    exact ⟨F, (finite_subfieldsOfDeg K n).mem_toFinset.mpr hF, hPF⟩
  have hbi_fin : (⋃ F ∈ S, irrPolysInSubfield F n H).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet S) fun F _ => finite_irrPolysInSubfield F n H
  have hcard_le : (irrPolys K n H).ncard ≤ ∑ F ∈ S, (irrPolysInSubfield F n H).ncard := by
    refine le_trans (Set.ncard_le_ncard hcov hbi_fin) ?_
    induction S using Finset.induction_on with
    | empty => simp
    | insert F s hFs ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hFs]
      exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)
  calc ((irrPolys K n H).ncard : ℝ)
      ≤ ∑ F ∈ S, ((irrPolysInSubfield F n H).ncard : ℝ) := by
        exact_mod_cast hcard_le
    _ ≤ ∑ F ∈ S,
          (dedekindZeta_residue F * (H : ℝ) + C₁ F * (H : ℝ) ^ (1 - 1 / (n : ℝ))) *
            ((NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
              cauchyLogBoxVol F n H + C₂ F) := by
        refine Finset.sum_le_sum fun F hF_mem => ?_
        have hF_deg : Module.finrank ℚ F = n :=
          mem_subfieldsOfDeg.mp ((finite_subfieldsOfDeg K n).mem_toFinset.mp hF_mem)
        have hprod := ncard_irrPolysInSubfield_le_idealCountLE_mul_units F hn hH hF_deg
        have hideal := hC₁_bound F (H : ℝ) (by exact_mod_cast hH)
        rw [hF_deg, ← one_div] at hideal
        have hunit := hC₂_bound F hH
        calc ((irrPolysInSubfield F n H).ncard : ℝ)
            ≤ (idealCountLE F (H : ℝ) : ℝ) *
                ({u : (𝓞 F)ˣ |
                  Height.mulHeight₁ (u : F) ≤
                    Real.exp ((n : ℝ) ^ 2 * Real.log (2 * (H : ℝ)))}.ncard : ℝ) := by
              exact_mod_cast hprod
          _ ≤ (dedekindZeta_residue F * (H : ℝ) + C₁ F * (H : ℝ) ^ (1 - 1 / (n : ℝ))) *
                ((NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
                  cauchyLogBoxVol F n H + C₂ F) :=
              mul_le_mul hideal hunit (Nat.cast_nonneg _)
                (le_trans (Nat.cast_nonneg _) hideal)

/-! ### Section 3 Asymptotic Bound for $\#\mathrm{irr}_n(H)$ (Section 3, p. 6, l. 238) -/

/-- **Irreducible Component Asymptotic Bound** (Section 3, p. 6, l. 238):
For any number field $K$ and integer $n \ge 2$,
$$\#\mathrm{irr}_n(H) = O\bigl(H (\log H)^{n-1}\bigr) \quad \text{as } H \to \infty.$$ -/
theorem isBigO_ncard_irrPolys (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) :
    (fun H : ℕ => ((irrPolys K n H).ncard : ℝ)) =O[atTop]
      fun H : ℕ => (H : ℝ) * (Real.log (H : ℝ)) ^ (n - 1) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hexp⟩ := exists_ncard_irrPolys_le_explicit K hn
  let S := (finite_subfieldsOfDeg K n).toFinset
  let κ : ℝ := (Real.log 2)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ_pos : 0 < κ := inv_pos.mpr hlog2_pos
  let termConst : IntermediateField ℚ K → ℝ := fun F =>
    (|dedekindZeta_residue F| + C₁ F) *
      (((NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
        MeasureTheory.volume.real (NumberField.Units.unitHeightBody F) *
        (4 * (n : ℝ) ^ 2) ^ NumberField.Units.rank F + C₂ F) *
        (max 1 κ) ^ (n - 1))
  let C_total : ℝ := ∑ F ∈ S, termConst F
  refine IsBigO.of_bound C_total ?_
  filter_upwards [eventually_ge_atTop 2] with H hH
  have hH1 : 1 ≤ H := by omega
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hlogH_ge : Real.log 2 ≤ Real.log (H : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hH)
  have hlogH_pos : 0 < Real.log (H : ℝ) := lt_of_lt_of_le hlog2_pos hlogH_ge
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  have h1 := hexp hH1
  calc ((irrPolys K n H).ncard : ℝ)
      ≤ ∑ F ∈ S,
          (dedekindZeta_residue F * (H : ℝ) + C₁ F * (H : ℝ) ^ (1 - 1 / (n : ℝ))) *
            ((NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
              cauchyLogBoxVol F n H + C₂ F) := h1
    _ ≤ ∑ F ∈ S, termConst F * ((H : ℝ) * (Real.log (H : ℝ)) ^ (n - 1)) := by
        refine Finset.sum_le_sum fun F hF_mem => ?_
        have hF_deg : Module.finrank ℚ F = n :=
          mem_subfieldsOfDeg.mp ((finite_subfieldsOfDeg K n).mem_toFinset.mp hF_mem)
        have hC₁F := hC₁ F
        have hC₂F := hC₂ F
        have hrpow_le : (H : ℝ) ^ (1 - 1 / (n : ℝ)) ≤ (H : ℝ) := by
          calc (H : ℝ) ^ (1 - 1 / (n : ℝ))
              ≤ (H : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hH_ge1
                  (by
                    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
                    linarith)
            _ = (H : ℝ) := Real.rpow_one (H : ℝ)
        have hfirst : dedekindZeta_residue F * (H : ℝ) +
            C₁ F * (H : ℝ) ^ (1 - 1 / (n : ℝ)) ≤
            (|dedekindZeta_residue F| + C₁ F) * (H : ℝ) := by
          have habs : dedekindZeta_residue F ≤ |dedekindZeta_residue F| := le_abs_self _
          nlinarith
        have hlog2H_nonneg : 0 ≤ Real.log (2 * (H : ℝ)) :=
          Real.log_nonneg (by linarith)
        have hlog2H_le : Real.log (2 * (H : ℝ)) ≤ 2 * Real.log (H : ℝ) := by
          rw [Real.log_mul two_ne_zero hH_pos.ne']
          linarith
        have h1_le_κlog : 1 ≤ max 1 κ * Real.log (H : ℝ) := by
          calc (1 : ℝ) = κ * Real.log 2 := (inv_mul_cancel₀ hlog2_pos.ne').symm
            _ ≤ max 1 κ * Real.log (H : ℝ) :=
                mul_le_mul (le_max_right 1 κ) hlogH_ge hlog2_pos.le (by positivity)
        have hlog_le_κlog : Real.log (H : ℝ) ≤ max 1 κ * Real.log (H : ℝ) :=
          le_mul_of_one_le_left hlogH_pos.le (le_max_left 1 κ)
        have hrF_le : NumberField.Units.rank F ≤ n - 1 := by
          rw [← hF_deg]
          exact units_rank_le_finrank_sub_one F
        have hpow_log : (Real.log (H : ℝ)) ^ NumberField.Units.rank F ≤
            (max 1 κ * Real.log (H : ℝ)) ^ (n - 1) := by
          calc (Real.log (H : ℝ)) ^ NumberField.Units.rank F
              ≤ (max 1 κ * Real.log (H : ℝ)) ^ NumberField.Units.rank F :=
                pow_le_pow_left₀ hlogH_pos.le hlog_le_κlog _
            _ ≤ (max 1 κ * Real.log (H : ℝ)) ^ (n - 1) :=
                pow_le_pow_right₀ h1_le_κlog hrF_le
        have hvol_le : cauchyLogBoxVol F n H ≤
            MeasureTheory.volume.real (NumberField.Units.unitHeightBody F) *
              (4 * (n : ℝ) ^ 2) ^ NumberField.Units.rank F *
              (max 1 κ * Real.log (H : ℝ)) ^ (n - 1) := by
          rw [cauchyLogBoxVol_eq F n hH1]
          have hbase : 2 * (n : ℝ) ^ 2 * Real.log (2 * (H : ℝ)) ≤
              4 * (n : ℝ) ^ 2 * Real.log (H : ℝ) := by
            nlinarith
          calc (2 * (n : ℝ) ^ 2 * Real.log (2 * (H : ℝ))) ^ NumberField.Units.rank F *
                MeasureTheory.volume.real (NumberField.Units.unitHeightBody F)
              ≤ (4 * (n : ℝ) ^ 2 * Real.log (H : ℝ)) ^ NumberField.Units.rank F *
                  MeasureTheory.volume.real (NumberField.Units.unitHeightBody F) := by
                gcongr
            _ = MeasureTheory.volume.real (NumberField.Units.unitHeightBody F) *
                  (4 * (n : ℝ) ^ 2) ^ NumberField.Units.rank F *
                  (Real.log (H : ℝ)) ^ NumberField.Units.rank F := by
                rw [mul_pow]
                ring
            _ ≤ MeasureTheory.volume.real (NumberField.Units.unitHeightBody F) *
                  (4 * (n : ℝ) ^ 2) ^ NumberField.Units.rank F *
                  (max 1 κ * Real.log (H : ℝ)) ^ (n - 1) := by
                gcongr
        have hC₂_le : C₂ F ≤ C₂ F * (max 1 κ * Real.log (H : ℝ)) ^ (n - 1) :=
          le_mul_of_one_le_right hC₂F (one_le_pow₀ h1_le_κlog)
        have hwR_nonneg : 0 ≤ (NumberField.Units.torsionOrder F : ℝ) /
            NumberField.Units.regulator F :=
          div_nonneg (Nat.cast_nonneg _) (NumberField.Units.regulator_pos F).le
        have hsecond : (NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
              cauchyLogBoxVol F n H + C₂ F ≤
            (((NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
              MeasureTheory.volume.real (NumberField.Units.unitHeightBody F) *
              (4 * (n : ℝ) ^ 2) ^ NumberField.Units.rank F + C₂ F) *
              (max 1 κ) ^ (n - 1)) * (Real.log (H : ℝ)) ^ (n - 1) := by
          calc (NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
                cauchyLogBoxVol F n H + C₂ F
              ≤ (NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
                  (MeasureTheory.volume.real (NumberField.Units.unitHeightBody F) *
                    (4 * (n : ℝ) ^ 2) ^ NumberField.Units.rank F *
                    (max 1 κ * Real.log (H : ℝ)) ^ (n - 1)) +
                  C₂ F * (max 1 κ * Real.log (H : ℝ)) ^ (n - 1) :=
                add_le_add (mul_le_mul_of_nonneg_left hvol_le hwR_nonneg) hC₂_le
            _ = (((NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
                  MeasureTheory.volume.real (NumberField.Units.unitHeightBody F) *
                  (4 * (n : ℝ) ^ 2) ^ NumberField.Units.rank F + C₂ F) *
                  (max 1 κ) ^ (n - 1)) * (Real.log (H : ℝ)) ^ (n - 1) := by
                rw [mul_pow]
                ring
        have hsec_nonneg : 0 ≤ (NumberField.Units.torsionOrder F : ℝ) /
            NumberField.Units.regulator F * cauchyLogBoxVol F n H + C₂ F :=
          add_nonneg (mul_nonneg hwR_nonneg (cauchyLogBoxVol_nonneg F n H)) hC₂F
        calc (dedekindZeta_residue F * (H : ℝ) + C₁ F * (H : ℝ) ^ (1 - 1 / (n : ℝ))) *
              ((NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
                cauchyLogBoxVol F n H + C₂ F)
            ≤ ((|dedekindZeta_residue F| + C₁ F) * (H : ℝ)) *
                ((((NumberField.Units.torsionOrder F : ℝ) / NumberField.Units.regulator F *
                  MeasureTheory.volume.real (NumberField.Units.unitHeightBody F) *
                  (4 * (n : ℝ) ^ 2) ^ NumberField.Units.rank F + C₂ F) *
                  (max 1 κ) ^ (n - 1)) * (Real.log (H : ℝ)) ^ (n - 1)) :=
              mul_le_mul hfirst hsecond hsec_nonneg (by positivity)
          _ = termConst F * ((H : ℝ) * (Real.log (H : ℝ)) ^ (n - 1)) := by
              dsimp [termConst]
              ring
    _ = C_total * ((H : ℝ) * (Real.log (H : ℝ)) ^ (n - 1)) := by
        rw [← Finset.sum_mul]

end Papers.arxiv_2605_21513
