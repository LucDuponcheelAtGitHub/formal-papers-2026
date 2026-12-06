module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harrison Lemley and David Chew,
"The sum-product conjecture holds for fixed-field lattice product constructions",
arXiv:2610.26737 (v1), https://arxiv.org/abs/2610.26737. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_26737.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import PaperLib.NumberTheory.NumberField.TotallyRealBounded

/-!
# Admissibility of Fixed-Field Additive and Multiplicative Boxes

This module formalizes the Bloom–Sawin–Schildkraut–Zhelezov (BSSZ) fixed-field additive and
multiplicative unit boxes in a totally real number field $F$, establishes their two-sided
cardinality bounds, verifies both the coefficient admissibility condition and the full-dimensional
multiplicative lattice condition, and records the linear sumset growth in the fixed-unit-scale
regime:

1. **Fixed-field additive and unit boxes**: `Papers.arxiv_2610_26737.bsszAddBox` ($B_F^+(X)$),
   `Papers.arxiv_2610_26737.unitSubgroup` ($\mathcal{O}_F^\times \le F^\times$) with canonical
   multiplicative equivalence `Papers.arxiv_2610_26737.unitSubgroupEquiv`,
   `Papers.arxiv_2610_26737.bsszUnitGroupBox` and `Papers.arxiv_2610_26737.bsszUnitBox`
   ($B_F^\times(Y)$), shifted coefficient boxes `Papers.arxiv_2610_26737.bsszCoeffSet` ($P_X = X +
   B_F^+(\varepsilon X)$), and lattice product sets `Papers.arxiv_2610_26737.bsszSet` ($A_{X, Y} =
   P_X B_F^\times(Y)$), together with membership APIs and finiteness when $F$ is totally real.
2. **Unit rank and torsion-free coordinate equivalence**: for totally real $F$ of degree
   $d = [F : \mathbb{Q}]$, the unit rank satisfies $\mathrm{rank}(\mathcal{O}_F^\times) = d - 1$
   (`Papers.arxiv_2610_26737.units_rank_eq_of_isTotallyReal`,
   `Papers.arxiv_2610_26737.one_le_units_rank_of_isTotallyReal`), and
   `Papers.arxiv_2610_26737.unitSubgroupModTorsionEquiv` transports
   `NumberField.Units.basisModTorsion` to an isomorphism $\mathcal{O}_F^\times /
   (\mathcal{O}_F^\times)_{\mathrm{tors}} \simeq \mathbb{Z}^{\mathrm{rank}\,F}$.
3. **Admissibility of the fixed-field boxes**: Minkowski embedding of a $\mathbb{Z}$-basis of
   $\mathcal{O}_F$ yields $|P_X| \asymp_{F, \varepsilon} X^d$, $0 \notin P_X$, and
   `Papers.arxiv_2610_26737.IsAdmissibleCoeffSet` with $w = 1$ and $\kappa = 1 / d$
   (`Papers.arxiv_2610_26737.exists_bsszCoeffSet_ncard_bounds`,
   `Papers.arxiv_2610_26737.zero_notMem_bsszCoeffSet`,
   `Papers.arxiv_2610_26737.exists_bsszCoeffSet_integral_and_norm_le`,
   `Papers.arxiv_2610_26737.exists_isAdmissibleCoeffSet_bsszCoeffSet`,
   `Papers.arxiv_2610_26737.isAdmissibleCoeffFamily_bsszCoeffSet`). Dirichlet's unit theorem and the
   logarithmic lattice basis yield $|B_F^\times(Y)| \asymp_F Y^{d - 1}$ and
   `Papers.arxiv_2610_26737.IsMulLatticeSetAt` at scale $Y \ge 2$
   (`Papers.arxiv_2610_26737.exists_bsszUnitBox_bounds_and_isMulLatticeSetAt`,
   `Papers.arxiv_2610_26737.isFullDimMulLatticeFamily_bsszUnitGroupBox`).
4. **Non-maximal sumsets at fixed unit scale**: for fixed $Y \ge 0$ and $\varepsilon > 0$,
   $A_{X, Y} + A_{X, Y} \subseteq B_F^+\bigl(2 (1 + \varepsilon) e^Y X\bigr)$ and
   $|A_{X, Y} + A_{X, Y}| \ll_{F, \varepsilon, Y} |A_{X, Y}|$ for all $X \ge 1$
   (`Papers.arxiv_2610_26737.bsszSet_add_self_subset_bsszAddBox`,
   `Papers.arxiv_2610_26737.exists_bsszSet_add_self_ncard_le_mul`).

## Main declarations

* `Papers.arxiv_2610_26737.bsszAddBox`, `Papers.arxiv_2610_26737.mem_bsszAddBox_iff`,
  `Papers.arxiv_2610_26737.zero_mem_bsszAddBox`, `Papers.arxiv_2610_26737.finite_bsszAddBox`:
  additive algebraic-integer box $B_F^+(X)$.
* `Papers.arxiv_2610_26737.unitSubgroup`, `Papers.arxiv_2610_26737.unitSubgroupEquiv`,
  `Papers.arxiv_2610_26737.bsszUnitGroupBox`, `Papers.arxiv_2610_26737.bsszUnitBox`,
  `Papers.arxiv_2610_26737.mem_bsszUnitBox_iff`, `Papers.arxiv_2610_26737.one_mem_bsszUnitGroupBox`,
  `Papers.arxiv_2610_26737.finite_bsszUnitGroupBox`, `Papers.arxiv_2610_26737.finite_bsszUnitBox`:
  unit subgroup $\mathcal{O}_F^\times \le F^\times$ and multiplicative unit box $B_F^\times(Y)$.
* `Papers.arxiv_2610_26737.bsszCoeffSet`, `Papers.arxiv_2610_26737.bsszSet`,
  `Papers.arxiv_2610_26737.bsszSet_eq_mulLatticeProd`,
  `Papers.arxiv_2610_26737.finite_bsszCoeffSet`, `Papers.arxiv_2610_26737.finite_bsszSet`: shifted
  additive box $P_X$ and product set $A_{X, Y} = P_X B_F^\times(Y)$.
* `Papers.arxiv_2610_26737.units_rank_eq_of_isTotallyReal`,
  `Papers.arxiv_2610_26737.one_le_units_rank_of_isTotallyReal`,
  `Papers.arxiv_2610_26737.unitSubgroupModTorsionEquiv`: unit rank $d - 1$ and canonical
  torsion-free quotient isomorphism.
* `Papers.arxiv_2610_26737.exists_bsszCoeffSet_ncard_bounds`,
  `Papers.arxiv_2610_26737.zero_notMem_bsszCoeffSet`,
  `Papers.arxiv_2610_26737.exists_bsszCoeffSet_integral_and_norm_le`,
  `Papers.arxiv_2610_26737.exists_isAdmissibleCoeffSet_bsszCoeffSet`,
  `Papers.arxiv_2610_26737.isAdmissibleCoeffFamily_bsszCoeffSet`: two-sided size bounds and $(C_P,
  1/d)$ admissibility of $P_X$ with rescaling unit $w = 1$.
* `Papers.arxiv_2610_26737.exists_bsszUnitBox_bounds_and_isMulLatticeSetAt`,
  `Papers.arxiv_2610_26737.isFullDimMulLatticeFamily_bsszUnitGroupBox`: two-sided size bounds
  $|B_F^\times(Y)| \asymp_F Y^{d - 1}$ and full-dimensional lattice admissibility of
  $B_F^\times(Y)$ for $Y \ge 2$.
* `Papers.arxiv_2610_26737.bsszSet_add_self_subset_bsszAddBox`,
  `Papers.arxiv_2610_26737.exists_bsszSet_add_self_ncard_le_mul`: additive containment and linear
  sumset upper bound $|A_{X, Y} + A_{X, Y}| \le C |A_{X, Y}|$ at fixed unit scale $Y$.

## Source correspondence

Anchored to `arXiv:2610.26737v1` (`main.tex`):
* Section 1.2 (lines 280–307) & Section 5.1 (lines 1649–1657): `Papers.arxiv_2610_26737.bsszAddBox`,
  `Papers.arxiv_2610_26737.unitSubgroup`, `Papers.arxiv_2610_26737.unitSubgroupEquiv`,
  `Papers.arxiv_2610_26737.bsszUnitGroupBox`, `Papers.arxiv_2610_26737.bsszUnitBox`,
  `Papers.arxiv_2610_26737.bsszCoeffSet`, `Papers.arxiv_2610_26737.bsszSet`,
  `Papers.arxiv_2610_26737.bsszSet_eq_mulLatticeProd`.
* Section 5.1, Lemma 5.1 (`\label{lem:box-admissibility}`, lines 1649–1755):
  `Papers.arxiv_2610_26737.units_rank_eq_of_isTotallyReal`,
  `Papers.arxiv_2610_26737.one_le_units_rank_of_isTotallyReal`,
  `Papers.arxiv_2610_26737.unitSubgroupModTorsionEquiv`,
  `Papers.arxiv_2610_26737.exists_bsszCoeffSet_ncard_bounds`,
  `Papers.arxiv_2610_26737.zero_notMem_bsszCoeffSet`,
  `Papers.arxiv_2610_26737.exists_bsszCoeffSet_integral_and_norm_le`,
  `Papers.arxiv_2610_26737.exists_isAdmissibleCoeffSet_bsszCoeffSet`,
  `Papers.arxiv_2610_26737.isAdmissibleCoeffFamily_bsszCoeffSet`,
  `Papers.arxiv_2610_26737.exists_bsszUnitBox_bounds_and_isMulLatticeSetAt`,
  `Papers.arxiv_2610_26737.isFullDimMulLatticeFamily_bsszUnitGroupBox`.
* Section 5.1, fixed-$Y$ sumset remark (lines 1772–1785):
  `Papers.arxiv_2610_26737.bsszSet_subset_bsszAddBox`,
  `Papers.arxiv_2610_26737.bsszSet_add_self_subset_bsszAddBox`,
  `Papers.arxiv_2610_26737.exists_bsszSet_add_self_ncard_le_mul`.

## Formalization notes

None.
-/

public section

open scoped NumberField Pointwise

namespace Papers.arxiv_2610_26737

open NumberField

/-! ### Fixed-field additive and multiplicative unit boxes -/

section Boxes

variable {F : Type*} [Field F]

variable (F) in
/-- The additive box $B_F^+(X) := \{\alpha \in \mathcal{O}_F \mid \forall \sigma : F \hookrightarrow
\mathbb{R},\, |\sigma(\alpha)| \le X\}$ inside a field $F$. -/
def bsszAddBox (X : ℝ) : Set F :=
  {x : F | IsIntegral ℤ x ∧ ∀ σ : F →+* ℝ, |σ x| ≤ X}

variable (F) in
/-- Defining formula for `Papers.arxiv_2610_26737.bsszAddBox`. -/
theorem bsszAddBox_def (X : ℝ) :
    bsszAddBox F X = {x : F | IsIntegral ℤ x ∧ ∀ σ : F →+* ℝ, |σ x| ≤ X} :=
  (rfl)

@[simp, grind =]
theorem mem_bsszAddBox_iff {X : ℝ} {x : F} :
    x ∈ bsszAddBox F X ↔ IsIntegral ℤ x ∧ ∀ σ : F →+* ℝ, |σ x| ≤ X :=
  Iff.rfl

/-- For $X \ge 0$, $0$ belongs to the additive box $B_F^+(X)$. -/
theorem zero_mem_bsszAddBox {X : ℝ} (hX : 0 ≤ X) : (0 : F) ∈ bsszAddBox F X := by
  rw [mem_bsszAddBox_iff]
  exact ⟨isIntegral_zero, fun σ ↦ by simpa using hX⟩

/-- Pointwise addition of additive boxes satisfies
$B_F^+(R_1) + B_F^+(R_2) \subseteq B_F^+(R_1 + R_2)$. -/
theorem bsszAddBox_add_subset (R₁ R₂ : ℝ) :
    bsszAddBox F R₁ + bsszAddBox F R₂ ⊆ bsszAddBox F (R₁ + R₂) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [mem_bsszAddBox_iff] at hx hy ⊢
  refine ⟨hx.1.add hy.1, fun σ ↦ ?_⟩
  rw [map_add]
  exact (abs_add_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))

/-- In a totally real number field $F$, the additive box $B_F^+(X)$ is finite for every $X \in
\mathbb{R}$. -/
theorem finite_bsszAddBox [NumberField F] [IsTotallyReal F] (X : ℝ) :
    (bsszAddBox F X).Finite := by
  refine (finite_algebraMap_ringOfIntegers_of_forall_realEmbedding_abs_le (K := F) X).subset ?_
  intro x hx
  rw [mem_bsszAddBox_iff] at hx
  exact ⟨⟨⟨x, hx.1⟩, rfl⟩, hx.2⟩

variable (F) in
/-- The subgroup $\mathcal{O}_F^\times \le F^\times$ consisting of units of the ring of integers
embedded into $F^\times$. -/
def unitSubgroup : Subgroup Fˣ :=
  Subgroup.map (Units.map (algebraMap (𝓞 F) F).toMonoidHom) ⊤

variable (F) in
/-- Defining formula for `Papers.arxiv_2610_26737.unitSubgroup`. -/
theorem unitSubgroup_def :
    unitSubgroup F = Subgroup.map (Units.map (algebraMap (𝓞 F) F).toMonoidHom) ⊤ :=
  (rfl)

@[simp, grind =]
theorem mem_unitSubgroup_iff {u : Fˣ} :
    u ∈ unitSubgroup F ↔ ∃ v : (𝓞 F)ˣ, ((v : 𝓞 F) : F) = (u : F) := by
  rw [unitSubgroup_def, Subgroup.mem_map]
  constructor
  · rintro ⟨v, -, rfl⟩
    exact ⟨v, rfl⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, Subgroup.mem_top v, Units.ext hv⟩

variable (F) in
/-- Canonical multiplicative isomorphism $(\mathcal{O}_F)^\times \simeq^* \mathrm{unitSubgroup}\,F$
induced by the injective coercion $\mathcal{O}_F \hookrightarrow F$. -/
noncomputable def unitSubgroupEquiv : (𝓞 F)ˣ ≃* unitSubgroup F :=
  let toSub : (𝓞 F)ˣ →* unitSubgroup F :=
    { toFun := fun u ↦ ⟨Units.map (algebraMap (𝓞 F) F).toMonoidHom u,
        Subgroup.mem_map_of_mem _ (Subgroup.mem_top u)⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp }
  MulEquiv.ofBijective toSub
    ⟨fun u v huv ↦ by
      have hval : ((u : 𝓞 F) : F) = ((v : 𝓞 F) : F) :=
        congrArg (fun g : unitSubgroup F ↦ ((g : Fˣ) : F)) huv
      exact Units.ext (RingOfIntegers.ext hval),
    fun g ↦ by
      obtain ⟨u, hu⟩ := mem_unitSubgroup_iff.mp g.2
      exact ⟨u, Subtype.ext (Units.ext hu)⟩⟩

@[simp, grind =]
theorem coe_unitSubgroupEquiv_apply (u : (𝓞 F)ˣ) :
    (((unitSubgroupEquiv F u : unitSubgroup F) : Fˣ) : F) = ((u : 𝓞 F) : F) :=
  (rfl)

@[simp, grind =]
theorem coe_unitSubgroupEquiv_symm_apply (g : unitSubgroup F) :
    (((unitSubgroupEquiv F).symm g : 𝓞 F) : F) = ((g : Fˣ) : F) := by
  have h := coe_unitSubgroupEquiv_apply (F := F) ((unitSubgroupEquiv F).symm g)
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

variable (F) in
/-- The multiplicative unit box inside $\mathrm{unitSubgroup}\,F$:
$\{g \in \mathcal{O}_F^\times \mid \forall \sigma : F \hookrightarrow \mathbb{R},\,
|\log|\sigma(g)|| \le Y\}$. -/
def bsszUnitGroupBox (Y : ℝ) : Set (unitSubgroup F) :=
  {g : unitSubgroup F | ∀ σ : F →+* ℝ, |Real.log (|σ (((g : unitSubgroup F) : Fˣ) : F)|)| ≤ Y}

variable (F) in
/-- Defining formula for `Papers.arxiv_2610_26737.bsszUnitGroupBox`. -/
theorem bsszUnitGroupBox_def (Y : ℝ) :
    bsszUnitGroupBox F Y =
      {g : unitSubgroup F |
        ∀ σ : F →+* ℝ, |Real.log (|σ (((g : unitSubgroup F) : Fˣ) : F)|)| ≤ Y} :=
  (rfl)

@[simp, grind =]
theorem mem_bsszUnitGroupBox_iff {Y : ℝ} {g : unitSubgroup F} :
    g ∈ bsszUnitGroupBox F Y ↔
      ∀ σ : F →+* ℝ, |Real.log (|σ (((g : unitSubgroup F) : Fˣ) : F)|)| ≤ Y :=
  Iff.rfl

/-- For $Y \ge 0$, the identity unit $1$ belongs to `bsszUnitGroupBox F Y`. -/
theorem one_mem_bsszUnitGroupBox {Y : ℝ} (hY : 0 ≤ Y) :
    (1 : unitSubgroup F) ∈ bsszUnitGroupBox F Y := by
  rw [mem_bsszUnitGroupBox_iff]
  intro σ
  simpa using hY

variable (F) in
/-- The multiplicative unit box $B_F^\times(Y) \subseteq F$, realized as the underlying field image
of `bsszUnitGroupBox F Y`. -/
def bsszUnitBox (Y : ℝ) : Set F :=
  mulLatticeSet (bsszUnitGroupBox F Y)

variable (F) in
/-- Defining formula for `Papers.arxiv_2610_26737.bsszUnitBox`. -/
theorem bsszUnitBox_def (Y : ℝ) :
    bsszUnitBox F Y = mulLatticeSet (bsszUnitGroupBox F Y) :=
  (rfl)

@[simp, grind =]
theorem mem_bsszUnitBox_iff {Y : ℝ} {x : F} :
    x ∈ bsszUnitBox F Y ↔
      ∃ u : (𝓞 F)ˣ, ((u : 𝓞 F) : F) = x ∧ ∀ σ : F →+* ℝ, |Real.log (|σ x|)| ≤ Y := by
  rw [bsszUnitBox_def, mem_mulLatticeSet_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_bsszUnitGroupBox_iff] at hg
    exact ⟨(unitSubgroupEquiv F).symm g, coe_unitSubgroupEquiv_symm_apply g, hg⟩
  · rintro ⟨u, rfl, hσ⟩
    refine ⟨unitSubgroupEquiv F u, ?_, coe_unitSubgroupEquiv_apply u⟩
    rw [mem_bsszUnitGroupBox_iff, coe_unitSubgroupEquiv_apply]
    exact hσ

/-- For $Y \ge 0$, $1 \in B_F^\times(Y)$. -/
theorem one_mem_bsszUnitBox {Y : ℝ} (hY : 0 ≤ Y) : (1 : F) ∈ bsszUnitBox F Y := by
  rw [bsszUnitBox_def, mem_mulLatticeSet_iff]
  exact ⟨1, one_mem_bsszUnitGroupBox hY, rfl⟩

/-- Every element of the multiplicative unit box $B_F^\times(Y)$ is an algebraic integer with real
conjugates bounded by $e^Y$, hence $B_F^\times(Y) \subseteq B_F^+(e^Y)$. -/
theorem bsszUnitBox_subset_bsszAddBox_exp (Y : ℝ) :
    bsszUnitBox F Y ⊆ bsszAddBox F (Real.exp Y) := by
  intro x hx
  rw [mem_bsszUnitBox_iff] at hx
  rcases hx with ⟨u, rfl, hlog⟩
  rw [mem_bsszAddBox_iff]
  refine ⟨u.1.2, fun σ ↦ ?_⟩
  have hne : (((u : 𝓞 F) : F)) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
  have hpos : 0 < |σ ((u : 𝓞 F) : F)| := abs_pos.mpr ((map_ne_zero σ).mpr hne)
  exact (Real.log_le_iff_le_exp hpos).mp ((le_abs_self _).trans (hlog σ))

/-- In a totally real number field $F$, the multiplicative unit box $B_F^\times(Y) \subseteq F$ is
finite for every $Y \in \mathbb{R}$. -/
theorem finite_bsszUnitBox [NumberField F] [IsTotallyReal F] (Y : ℝ) :
    (bsszUnitBox F Y).Finite :=
  (finite_bsszAddBox (Real.exp Y)).subset (bsszUnitBox_subset_bsszAddBox_exp Y)

/-- In a totally real number field $F$, `bsszUnitGroupBox F Y` is finite for every
$Y \in \mathbb{R}$. -/
theorem finite_bsszUnitGroupBox [NumberField F] [IsTotallyReal F] (Y : ℝ) :
    (bsszUnitGroupBox F Y).Finite := by
  have hfin := finite_bsszUnitBox (F := F) Y
  rw [bsszUnitBox_def, mulLatticeSet_def] at hfin
  exact hfin.of_finite_image (Units.val_injective.comp Subtype.val_injective).injOn

variable (F) in
/-- The shifted additive coefficient box $P_X := X + B_F^+(\varepsilon X) \subseteq F$. -/
def bsszCoeffSet (ε : ℝ) (X : ℕ) : Set F :=
  {(X : F)} + bsszAddBox F (ε * (X : ℝ))

variable (F) in
/-- Defining formula for `Papers.arxiv_2610_26737.bsszCoeffSet`. -/
theorem bsszCoeffSet_def (ε : ℝ) (X : ℕ) :
    bsszCoeffSet F ε X = {(X : F)} + bsszAddBox F (ε * (X : ℝ)) :=
  (rfl)

@[simp, grind =]
theorem mem_bsszCoeffSet_iff {ε : ℝ} {X : ℕ} {p : F} :
    p ∈ bsszCoeffSet F ε X ↔ ∃ α ∈ bsszAddBox F (ε * (X : ℝ)), (X : F) + α = p := by
  rw [bsszCoeffSet_def, Set.singleton_add, Set.mem_image]

/-- Translation invariance of cardinality: $|P_X| = |B_F^+(\varepsilon X)|$. -/
@[simp, grind =]
theorem ncard_bsszCoeffSet (ε : ℝ) (X : ℕ) :
    (bsszCoeffSet F ε X).ncard = (bsszAddBox F (ε * (X : ℝ))).ncard := by
  rw [bsszCoeffSet_def, Set.singleton_add]
  exact Set.ncard_image_of_injective _ (add_right_injective (X : F))

/-- In a totally real number field $F$, the shifted coefficient set $P_X$ is finite. -/
theorem finite_bsszCoeffSet [NumberField F] [IsTotallyReal F] (ε : ℝ) (X : ℕ) :
    (bsszCoeffSet F ε X).Finite := by
  rw [bsszCoeffSet_def]
  exact (Set.finite_singleton (X : F)).add (finite_bsszAddBox (ε * (X : ℝ)))

variable (F) in
/-- The fixed-field lattice product set $A_{X, Y} := (X + B_F^+(\varepsilon X)) B_F^\times(Y)
\subseteq F$. -/
def bsszSet (ε : ℝ) (X : ℕ) (Y : ℝ) : Set F :=
  bsszCoeffSet F ε X * bsszUnitBox F Y

variable (F) in
/-- Defining formula for `Papers.arxiv_2610_26737.bsszSet`. -/
theorem bsszSet_def (ε : ℝ) (X : ℕ) (Y : ℝ) :
    bsszSet F ε X Y = bsszCoeffSet F ε X * bsszUnitBox F Y :=
  (rfl)

/-- `bsszSet F ε X Y` coincides with `mulLatticeProd` of `bsszCoeffSet F ε X` and
`bsszUnitGroupBox F Y`. -/
theorem bsszSet_eq_mulLatticeProd (ε : ℝ) (X : ℕ) (Y : ℝ) :
    bsszSet F ε X Y = mulLatticeProd (bsszCoeffSet F ε X) (bsszUnitGroupBox F Y) := by
  rw [bsszSet_def, bsszUnitBox_def, mulLatticeProd_def]

/-- In a totally real number field $F$, the product set $A_{X, Y}$ is finite. -/
theorem finite_bsszSet [NumberField F] [IsTotallyReal F] (ε : ℝ) (X : ℕ) (Y : ℝ) :
    (bsszSet F ε X Y).Finite := by
  rw [bsszSet_eq_mulLatticeProd]
  exact finite_mulLatticeProd (finite_bsszCoeffSet ε X) (finite_bsszUnitGroupBox Y)

end Boxes

/-! ### Unit rank and canonical torsion-free coordinate equivalence -/

section UnitRankAndEquiv

variable {F : Type*} [Field F]

private lemma map_unitSubgroupEquiv_symm_torsion :
    (CommGroup.torsion (unitSubgroup F)).map (unitSubgroupEquiv F).symm.toMonoidHom =
      NumberField.Units.torsion F := by
  ext u
  rw [Subgroup.mem_map, NumberField.Units.torsion, CommGroup.mem_torsion]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (unitSubgroupEquiv F).symm.toMonoidHom.isOfFinOrder ((CommGroup.mem_torsion _).mp hg)
  · intro hu
    refine ⟨unitSubgroupEquiv F u, ?_, (unitSubgroupEquiv F).symm_apply_apply u⟩
    rw [CommGroup.mem_torsion]
    exact (unitSubgroupEquiv F).toMonoidHom.isOfFinOrder hu

variable [NumberField F]

private theorem card_infinitePlace_eq_finrank_of_isTotallyReal [IsTotallyReal F] :
    Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank]

/-- In a totally real number field $F$, Dirichlet's unit rank equals $[F : \mathbb{Q}] - 1$. -/
theorem units_rank_eq_of_isTotallyReal [IsTotallyReal F] :
    NumberField.Units.rank F = Module.finrank ℚ F - 1 := by
  rw [NumberField.Units.rank, card_infinitePlace_eq_finrank_of_isTotallyReal]

/-- In a totally real number field $F$ of degree $[F : \mathbb{Q}] \ge 2$, the unit rank is at
least $1$. -/
theorem one_le_units_rank_of_isTotallyReal [IsTotallyReal F] (hd : 2 ≤ Module.finrank ℚ F) :
    1 ≤ NumberField.Units.rank F := by
  rw [units_rank_eq_of_isTotallyReal]
  omega

variable (F) in
/-- Canonical multiplicative isomorphism from `unitSubgroup F ⧸ CommGroup.torsion (unitSubgroup F)`
to `Multiplicative (Fin (NumberField.Units.rank F) → ℤ)`, transporting
`NumberField.Units.basisModTorsion F` along `unitSubgroupEquiv F`. -/
noncomputable def unitSubgroupModTorsionEquiv :
    (unitSubgroup F ⧸ CommGroup.torsion (unitSubgroup F)) ≃*
      Multiplicative (Fin (NumberField.Units.rank F) → ℤ) :=
  (QuotientGroup.congr (CommGroup.torsion (unitSubgroup F)) (NumberField.Units.torsion F)
    (unitSubgroupEquiv F).symm map_unitSubgroupEquiv_symm_torsion).trans
    { toFun := fun q ↦
        Multiplicative.ofAdd ((NumberField.Units.basisModTorsion F).equivFun (Additive.ofMul q))
      invFun := fun z ↦ Additive.toMul
        ((NumberField.Units.basisModTorsion F).equivFun.symm (Multiplicative.toAdd z))
      left_inv := fun q ↦ by
        dsimp only
        rw [toAdd_ofAdd, LinearEquiv.symm_apply_apply, toMul_ofMul]
      right_inv := fun z ↦ by
        dsimp only
        rw [ofMul_toMul, LinearEquiv.apply_symm_apply, ofAdd_toAdd]
      map_mul' := fun q₁ q₂ ↦ by simp [ofMul_mul, ofAdd_add] }

/-- For any $g \in \mathrm{unitSubgroup}\,F$, its integer exponent vector under
`unitSubgroupModTorsionEquiv F` agrees with the coordinates of `(unitSubgroupEquiv F).symm g` in
`NumberField.Units.basisModTorsion F`. -/
theorem latticeExp_unitSubgroupModTorsionEquiv (g : unitSubgroup F) :
    latticeExp (unitSubgroupModTorsionEquiv F) g =
      (NumberField.Units.basisModTorsion F).equivFun
        (Additive.ofMul (QuotientGroup.mk ((unitSubgroupEquiv F).symm g))) := by
  rw [latticeExp_def]
  change Multiplicative.toAdd (Multiplicative.ofAdd _) = _
  rfl

end UnitRankAndEquiv

/-! ### Linear-equivalence cube sandwich and integer-box counting helpers -/

section LatticeCubeHelpers

private def intCube (n B : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)

private lemma mem_intCube_iff {n B : ℕ} {z : Fin n → ℤ} :
    z ∈ intCube n B ↔ ∀ j, |(z j : ℝ)| ≤ (B : ℝ) := by
  rw [intCube, Fintype.mem_piFinset]
  refine forall_congr' fun j ↦ ?_
  rw [Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : ((-(B : ℤ) : ℤ) : ℝ) ≤ ((z j : ℤ) : ℝ) := by
      push_cast
      exact hlo
    have hhi' : ((z j : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) := by
      push_cast
      exact hhi
    exact ⟨Int.cast_le.mp hlo', Int.cast_le.mp hhi'⟩

private lemma card_intCube (n B : ℕ) : (intCube n B).card = (2 * B + 1) ^ n := by
  rw [intCube, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

private lemma mem_intCube_floor_of_abs_le {n : ℕ} {t : ℝ} {z : Fin n → ℤ}
    (hz : ∀ j, |(z j : ℝ)| ≤ t) :
    z ∈ intCube n ⌊t⌋₊ := by
  rw [mem_intCube_iff]
  intro j
  rw [abs_le]
  have hj := abs_le.mp (hz j)
  have hup : ((z j : ℤ) : ℝ) < ((⌊t⌋₊ + 1 : ℤ) : ℝ) := by
    push_cast
    exact hj.2.trans_lt (Nat.lt_floor_add_one t)
  have hlo : ((-z j : ℤ) : ℝ) < ((⌊t⌋₊ + 1 : ℤ) : ℝ) := by
    push_cast
    exact (neg_le.mp hj.1).trans_lt (Nat.lt_floor_add_one t)
  have h1 : z j < (⌊t⌋₊ : ℤ) + 1 := Int.cast_lt.mp hup
  have h2 : -z j < (⌊t⌋₊ : ℤ) + 1 := Int.cast_lt.mp hlo
  exact ⟨by exact_mod_cast (by omega : -(⌊t⌋₊ : ℤ) ≤ z j),
    by exact_mod_cast (by omega : z j ≤ (⌊t⌋₊ : ℤ))⟩

private lemma pow_le_card_intCube_floor (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ n ≤ ((intCube n ⌊t⌋₊).card : ℝ) := by
  rw [card_intCube, Nat.cast_pow]
  refine pow_le_pow_left₀ ht ?_ n
  have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have hnn : (0 : ℝ) ≤ (⌊t⌋₊ : ℝ) := Nat.cast_nonneg _
  push_cast
  linarith

private lemma card_intCube_floor_le_pow (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((intCube n ⌊t⌋₊).card : ℝ) ≤ (2 * t + 1) ^ n := by
  rw [card_intCube, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n
  have hle : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  push_cast
  linarith

private lemma exists_sup_apply_le_of_linearEquiv {n : ℕ} {ι : Type*} [Finite ι]
    (L : (Fin n → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    ∃ K₁ ≥ (1 : ℝ), ∀ (x : Fin n → ℝ) {R : ℝ}, 0 ≤ R →
      (∀ j, |x j| ≤ R) → ∀ i, |L x i| ≤ K₁ * R := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let K₁ : ℝ := 1 + ∑ i : ι, ∑ j : Fin n, |L (Pi.single j 1) i|
  have hK₁ : 1 ≤ K₁ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨K₁, hK₁, fun x {R} hR hx i ↦ ?_⟩
  have hx_eq : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hLx : L x i = ∑ j : Fin n, x j * L (Pi.single j 1) i := by
    conv_lhs => rw [hx_eq]
    simp [map_sum, Finset.sum_apply]
  have hrow : ∑ j : Fin n, |L (Pi.single j 1) i| ≤ K₁ := by
    have hle : ∑ j : Fin n, |L (Pi.single j 1) i| ≤
        ∑ i' : ι, ∑ j : Fin n, |L (Pi.single j 1) i'| :=
      Finset.single_le_sum (f := fun i' : ι ↦ ∑ j : Fin n, |L (Pi.single j 1) i'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  calc |L x i|
      = |∑ j : Fin n, x j * L (Pi.single j 1) i| := by rw [hLx]
    _ ≤ ∑ j : Fin n, |x j * L (Pi.single j 1) i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |x j| * |L (Pi.single j 1) i| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin n, R * |L (Pi.single j 1) i| := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)
    _ = (∑ j : Fin n, |L (Pi.single j 1) i|) * R := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ K₁ * R := mul_le_mul_of_nonneg_right hrow hR

private lemma exists_coord_le_of_linearEquiv {n : ℕ} {ι : Type*} [Finite ι]
    (L : (Fin n → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    ∃ K₂ ≥ (1 : ℝ), ∀ (x : Fin n → ℝ) {R : ℝ}, 0 ≤ R →
      (∀ i, |L x i| ≤ R) → ∀ j, |x j| ≤ K₂ * R := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let K₂ : ℝ := 1 + ∑ j : Fin n, ∑ i : ι, |L.symm (Pi.single i 1) j|
  have hK₂ : 1 ≤ K₂ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨K₂, hK₂, fun x {R} hR hLx j ↦ ?_⟩
  have hy_eq : L x = ∑ i : ι, (L x i) • Pi.single i (1 : ℝ) := by
    ext i'
    simp [Finset.sum_apply, Pi.single_apply]
  have hxj : x j = ∑ i : ι, L x i * L.symm (Pi.single i 1) j := by
    have hsymm : x = L.symm (L x) := (L.symm_apply_apply x).symm
    conv_lhs => rw [hsymm, hy_eq]
    simp [map_sum, Finset.sum_apply]
  have hrow : ∑ i : ι, |L.symm (Pi.single i 1) j| ≤ K₂ := by
    have hle : ∑ i : ι, |L.symm (Pi.single i 1) j| ≤
        ∑ j' : Fin n, ∑ i : ι, |L.symm (Pi.single i 1) j'| :=
      Finset.single_le_sum (f := fun j' : Fin n ↦ ∑ i : ι, |L.symm (Pi.single i 1) j'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    linarith
  calc |x j|
      = |∑ i : ι, L x i * L.symm (Pi.single i 1) j| := by rw [hxj]
    _ ≤ ∑ i : ι, |L x i * L.symm (Pi.single i 1) j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |L x i| * |L.symm (Pi.single i 1) j| := by
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : ι, R * |L.symm (Pi.single i 1) j| := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hLx i) (abs_nonneg _)
    _ = (∑ i : ι, |L.symm (Pi.single i 1) j|) * R := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ K₂ * R := mul_le_mul_of_nonneg_right hrow hR

end LatticeCubeHelpers

/-! ### Additive box size bounds and coefficient admissibility -/

section AdditiveAdmissibility

variable {F : Type*} [Field F] [NumberField F] [IsTotallyReal F]

/-- Canonical bijection between real embeddings $F \hookrightarrow \mathbb{R}$ and complex
embeddings $F \hookrightarrow \mathbb{C}$ when $F$ is totally real. -/
private noncomputable def realEmbeddingEquivComplexEmbedding : (F →+* ℝ) ≃ (F →+* ℂ) where
  toFun σ := Complex.ofRealHom.comp σ
  invFun φ := (IsTotallyReal.complexEmbedding_isReal φ).embedding
  left_inv σ := by
    ext x
    apply Complex.ofReal_injective
    exact (IsTotallyReal.complexEmbedding_isReal (Complex.ofRealHom.comp σ)).coe_embedding_apply x
  right_inv φ := by
    ext x
    exact (IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply x

private lemma card_realEmbedding_eq_finrank :
    Fintype.card (F →+* ℝ) = Module.finrank ℚ F := by
  rw [Fintype.card_congr (realEmbeddingEquivComplexEmbedding (F := F)),
    NumberField.Embeddings.card F ℂ]

private noncomputable def ringOfIntegersFinBasis :
    Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F) :=
  (RingOfIntegers.basis F).reindex <|
    Fintype.equivOfCardEq <| by
      rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, Fintype.card_fin]

private noncomputable def realMinkowskiLinearMap :
    (Fin (Module.finrank ℚ F) → ℝ) →ₗ[ℝ] ((F →+* ℝ) → ℝ) where
  toFun x σ := ∑ j : Fin (Module.finrank ℚ F), x j * σ ((ringOfIntegersFinBasis (F := F) j : F))
  map_add' x y := by
    ext σ
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext σ
    simp [Finset.mul_sum, mul_assoc]

private noncomputable def realMinkowskiEquiv :
    (Fin (Module.finrank ℚ F) → ℝ) ≃ₗ[ℝ] ((F →+* ℝ) → ℝ) := by
  refine LinearEquiv.ofInjectiveOfFinrankEq (realMinkowskiLinearMap (F := F)) ?_ ?_
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin (Module.finrank ℚ F) :=
      Fintype.equivOfCardEq <| by
        rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, Fintype.card_fin]
    let bC : Module.Basis (Fin (Module.finrank ℚ F)) ℂ ((F →+* ℂ) → ℂ) :=
      (NumberField.canonicalEmbedding.latticeBasis F).reindex eIdx
    have hsumC : ∑ j : Fin (Module.finrank ℚ F), (x j : ℂ) • bC j = 0 := by
      ext φ
      have hφ := IsTotallyReal.complexEmbedding_isReal φ
      have hreal : realMinkowskiLinearMap (F := F) x hφ.embedding = 0 :=
        congrFun hx hφ.embedding
      have hcast : ((realMinkowskiLinearMap (F := F) x hφ.embedding : ℝ) : ℂ) = 0 := by
        rw [hreal, Complex.ofReal_zero]
      simpa [realMinkowskiLinearMap, ringOfIntegersFinBasis, bC, eIdx, Finset.sum_apply,
        Complex.real_smul, hφ.coe_embedding_apply] using hcast
    ext j
    have hxj : (x j : ℂ) = 0 := by
      have hrepr := congrArg (fun v ↦ bC.equivFun v j) hsumC
      rw [map_zero, Pi.zero_apply, ← bC.equivFun_symm_apply, bC.equivFun.apply_symm_apply] at hrepr
      exact hrepr
    exact Complex.ofReal_eq_zero.mp hxj
  · rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, card_realEmbedding_eq_finrank]

/-- Two-sided lattice-point count for the additive box $B_F^+(R)$ at every nonnegative scale
$R \ge 0$: there exist constants $c_0 > 0$ and $C_0 > 0$ depending only on $F$ such that
$c_0 R^d \le |B_F^+(R)| \le (C_0 R + 1)^d$ for all $R \ge 0$. -/
theorem exists_bsszAddBox_ncard_bounds :
    ∃ c₀ > 0, ∃ C₀ > 0, ∀ {R : ℝ}, 0 ≤ R →
      c₀ * R ^ (Module.finrank ℚ F) ≤ ((bsszAddBox F R).ncard : ℝ) ∧
        ((bsszAddBox F R).ncard : ℝ) ≤ (C₀ * R + 1) ^ (Module.finrank ℚ F) := by
  classical
  set d := Module.finrank ℚ F
  let L := realMinkowskiEquiv (F := F)
  obtain ⟨K₁, hK₁, hsup⟩ := exists_sup_apply_le_of_linearEquiv L
  obtain ⟨K₂, hK₂, hcoord⟩ := exists_coord_le_of_linearEquiv L
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁
  let ω := ringOfIntegersFinBasis (F := F)
  let decode : (Fin d → ℤ) → F := fun z ↦ ((ω.equivFun.symm z : 𝓞 F) : F)
  have hdecode_inj : Function.Injective decode :=
    RingOfIntegers.coe_injective.comp ω.equivFun.symm.injective
  have hdecode_sigma : ∀ (z : Fin d → ℤ) (σ : F →+* ℝ),
      σ (decode z) = L (fun j ↦ (z j : ℝ)) σ := by
    intro z σ
    change σ (((ω.equivFun.symm z : 𝓞 F) : F)) = realMinkowskiLinearMap (F := F) _ σ
    rw [ω.equivFun_symm_apply]
    simp [realMinkowskiLinearMap, ω, RingOfIntegers.coe_eq_algebraMap]
  refine ⟨(1 / K₁) ^ d, by positivity, 2 * K₂, by positivity, fun {R} hR ↦ ?_⟩
  constructor
  · set t : ℝ := R / K₁
    have ht : 0 ≤ t := div_nonneg hR hK₁_pos.le
    have hsub : (decode '' (intCube d ⌊t⌋₊ : Set (Fin d → ℤ))) ⊆ bsszAddBox F R := by
      rintro _ ⟨z, hz, rfl⟩
      rw [Finset.mem_coe, mem_intCube_iff] at hz
      rw [mem_bsszAddBox_iff]
      refine ⟨(ω.equivFun.symm z).2, fun σ ↦ ?_⟩
      rw [hdecode_sigma]
      have hz_le : ∀ j, |(z j : ℝ)| ≤ t := fun j ↦ (hz j).trans (Nat.floor_le ht)
      calc |L (fun j ↦ (z j : ℝ)) σ|
          ≤ K₁ * t := hsup _ ht hz_le σ
        _ = R := mul_div_cancel₀ R hK₁_pos.ne'
    have hcard_le : (intCube d ⌊t⌋₊).card ≤ (bsszAddBox F R).ncard := by
      calc (intCube d ⌊t⌋₊).card
          = ((intCube d ⌊t⌋₊ : Set (Fin d → ℤ))).ncard := (Set.ncard_coe_finset _).symm
        _ = (decode '' (intCube d ⌊t⌋₊ : Set (Fin d → ℤ))).ncard :=
            (Set.ncard_image_of_injective _ hdecode_inj).symm
        _ ≤ (bsszAddBox F R).ncard := Set.ncard_le_ncard hsub (finite_bsszAddBox R)
    calc (1 / K₁) ^ d * R ^ d
        = t ^ d := by rw [← mul_pow, one_div_mul_eq_div]
      _ ≤ ((intCube d ⌊t⌋₊).card : ℝ) := pow_le_card_intCube_floor d ht
      _ ≤ ((bsszAddBox F R).ncard : ℝ) := by exact_mod_cast hcard_le
  · set t : ℝ := K₂ * R
    have ht : 0 ≤ t := by positivity
    have hsub : bsszAddBox F R ⊆ decode '' (intCube d ⌊t⌋₊ : Set (Fin d → ℤ)) := by
      intro x hx
      rw [mem_bsszAddBox_iff] at hx
      let α : 𝓞 F := ⟨x, hx.1⟩
      let z : Fin d → ℤ := ω.equivFun α
      have hdz : decode z = x := by
        change ((ω.equivFun.symm (ω.equivFun α) : 𝓞 F) : F) = x
        rw [LinearEquiv.symm_apply_apply]
        rfl
      refine ⟨z, ?_, hdz⟩
      rw [Finset.mem_coe]
      refine mem_intCube_floor_of_abs_le fun j ↦ ?_
      refine hcoord (fun k ↦ (z k : ℝ)) hR (fun σ ↦ ?_) j
      rw [← hdecode_sigma, hdz]
      exact hx.2 σ
    have hcard_le : (bsszAddBox F R).ncard ≤ (intCube d ⌊t⌋₊).card := by
      calc (bsszAddBox F R).ncard
          ≤ (decode '' (intCube d ⌊t⌋₊ : Set (Fin d → ℤ))).ncard :=
            Set.ncard_le_ncard hsub ((Finset.finite_toSet _).image decode)
        _ = ((intCube d ⌊t⌋₊ : Set (Fin d → ℤ))).ncard :=
            Set.ncard_image_of_injective _ hdecode_inj
        _ = (intCube d ⌊t⌋₊).card := Set.ncard_coe_finset _
    calc ((bsszAddBox F R).ncard : ℝ)
        ≤ ((intCube d ⌊t⌋₊).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (2 * t + 1) ^ d := card_intCube_floor_le_pow d ht
      _ = (2 * K₂ * R + 1) ^ d := by dsimp [t]; ring

/-- **Two-sided size bounds for the shifted additive box**: for every $\varepsilon > 0$, there exist
constants $c_+ > 0$ and $C_+ > 0$ depending only on $F$ and $\varepsilon$ such that
$c_+ X^{[F : \mathbb{Q}]} \le |P_X| \le C_+ X^{[F : \mathbb{Q}]}$ for every integer $X \ge 1$. -/
theorem exists_bsszCoeffSet_ncard_bounds {ε : ℝ} (hε0 : 0 < ε) :
    ∃ c_pos > 0, ∃ C_pos > 0, ∀ X : ℕ, 1 ≤ X →
      c_pos * (X : ℝ) ^ (Module.finrank ℚ F) ≤ ((bsszCoeffSet F ε X).ncard : ℝ) ∧
        ((bsszCoeffSet F ε X).ncard : ℝ) ≤ C_pos * (X : ℝ) ^ (Module.finrank ℚ F) := by
  set d := Module.finrank ℚ F
  obtain ⟨c₀, hc₀, C₀, hC₀, hbox⟩ := exists_bsszAddBox_ncard_bounds (F := F)
  refine ⟨c₀ * ε ^ d, by positivity, (C₀ * ε + 1) ^ d, by positivity, fun X hX ↦ ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
  have hεX : 0 ≤ ε * (X : ℝ) := by positivity
  obtain ⟨hlo, hhi⟩ := hbox hεX
  rw [ncard_bsszCoeffSet]
  refine ⟨?_, ?_⟩
  · calc c₀ * ε ^ d * (X : ℝ) ^ d
        = c₀ * (ε * (X : ℝ)) ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ ((bsszAddBox F (ε * (X : ℝ))).ncard : ℝ) := hlo
  · calc ((bsszAddBox F (ε * (X : ℝ))).ncard : ℝ)
        ≤ (C₀ * (ε * (X : ℝ)) + 1) ^ d := hhi
      _ ≤ (C₀ * (ε * (X : ℝ)) + (X : ℝ)) ^ d := by gcongr
      _ = (C₀ * ε + 1) ^ d * (X : ℝ) ^ d := by rw [← mul_pow]; ring_nf

/-- For $\varepsilon < 1$ and $X \ge 1$, zero does not belong to $P_X = X + B_F^+(\varepsilon X)$,
since $\sigma(p) \ge (1 - \varepsilon) X > 0$ at every real embedding $\sigma$. -/
theorem zero_notMem_bsszCoeffSet {ε : ℝ} {X : ℕ} (hε1 : ε < 1) (hX : 1 ≤ X) :
    (0 : F) ∉ bsszCoeffSet F ε X := by
  obtain ⟨σ⟩ := IsTotallyReal.nonempty_ringHom_real (K := F)
  rw [mem_bsszCoeffSet_iff]
  rintro ⟨α, hα, hsum⟩
  rw [mem_bsszAddBox_iff] at hα
  have hσ0 : (X : ℝ) + σ α = 0 := by
    simpa using congrArg σ hsum
  have habs : |σ α| ≤ ε * (X : ℝ) := hα.2 σ
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hα_eq : σ α = -(X : ℝ) := by linarith
  rw [hα_eq, abs_neg, abs_of_pos hX_pos] at habs
  nlinarith

/-- Explicit unrescaled ($w = 1$) integrality and complex-conjugate bound for $P_X$: for
$\varepsilon \in (0, 1)$, there exists $C_P \ge 1$ depending only on $F$ and $\varepsilon$ such that
for every $X \ge 1$ and every $p \in P_X$, $p \in \mathcal{O}_F$ and
$|\sigma(p)| \le C_P \max(2, |P_X \setminus \{0\}|)^{1 / [F : \mathbb{Q}]}$ at every complex
embedding $\sigma : F \hookrightarrow \mathbb{C}$. -/
theorem exists_bsszCoeffSet_integral_and_norm_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_P ≥ 1, ∀ X : ℕ, 1 ≤ X → ∀ p ∈ bsszCoeffSet F ε X,
      IsIntegral ℤ p ∧
        ∀ φ : F →+* ℂ, ‖φ p‖ ≤ C_P *
          (max 2 (bsszCoeffSet F ε X \ {0}).ncard : ℝ) ^ (1 / (Module.finrank ℚ F : ℝ)) := by
  set d := Module.finrank ℚ F
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨c_pos, hc_pos, _, -, hbounds⟩ := exists_bsszCoeffSet_ncard_bounds (F := F) hε0
  let C_P : ℝ := max 1 ((1 + ε) / c_pos ^ (1 / (d : ℝ)))
  have hCP : 1 ≤ C_P := le_max_left _ _
  refine ⟨C_P, hCP, fun X hX p hp ↦ ?_⟩
  have h0_notMem : (0 : F) ∉ bsszCoeffSet F ε X := zero_notMem_bsszCoeffSet hε1 hX
  have hsdiff : bsszCoeffSet F ε X \ {0} = bsszCoeffSet F ε X :=
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h0_notMem)
  obtain ⟨α, hα, rfl⟩ := mem_bsszCoeffSet_iff.mp hp
  rw [mem_bsszAddBox_iff] at hα
  have hintX : IsIntegral ℤ (X : F) := by
    simpa only [map_natCast] using (X : 𝓞 F).isIntegral_coe
  refine ⟨hintX.add hα.1, fun φ ↦ ?_⟩
  have hφ := IsTotallyReal.complexEmbedding_isReal φ
  have hnorm : ‖φ ((X : F) + α)‖ = |hφ.embedding ((X : F) + α)| := by
    rw [← hφ.coe_embedding_apply, Complex.norm_real, Real.norm_eq_abs]
  have hconj : |hφ.embedding ((X : F) + α)| ≤ (1 + ε) * (X : ℝ) := by
    rw [map_add, map_natCast]
    calc |(X : ℝ) + hφ.embedding α|
        ≤ |(X : ℝ)| + |hφ.embedding α| := abs_add_le _ _
      _ ≤ (X : ℝ) + ε * (X : ℝ) := by
          rw [abs_of_nonneg (Nat.cast_nonneg X)]
          linarith [hα.2 hφ.embedding]
      _ = (1 + ε) * (X : ℝ) := by ring
  have hM_ge : c_pos * (X : ℝ) ^ d ≤ (max 2 (bsszCoeffSet F ε X \ {0}).ncard : ℝ) := by
    rw [hsdiff]
    exact (hbounds X hX).1.trans (by exact_mod_cast le_max_right 2 _)
  have hX_le : c_pos ^ (1 / (d : ℝ)) * (X : ℝ) ≤
      (max 2 (bsszCoeffSet F ε X \ {0}).ncard : ℝ) ^ (1 / (d : ℝ)) := by
    have hrpow := Real.rpow_le_rpow (by positivity) hM_ge (show 0 ≤ 1 / (d : ℝ) by positivity)
    rwa [Real.mul_rpow hc_pos.le (by positivity), ← Real.rpow_natCast (X : ℝ) d,
      ← Real.rpow_mul (Nat.cast_nonneg X), mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrpow
  have hc_rpow_pos : 0 < c_pos ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hc_pos _
  rw [hnorm]
  calc |hφ.embedding ((X : F) + α)|
      ≤ (1 + ε) * (X : ℝ) := hconj
    _ = ((1 + ε) / c_pos ^ (1 / (d : ℝ))) * (c_pos ^ (1 / (d : ℝ)) * (X : ℝ)) := by
        field_simp
    _ ≤ C_P * (max 2 (bsszCoeffSet F ε X \ {0}).ncard : ℝ) ^ (1 / (d : ℝ)) := by
        refine mul_le_mul (le_max_right _ _) hX_le (by positivity) (by positivity)

/-- **Coefficient admissibility of the shifted additive boxes**: for $\varepsilon \in (0, 1)$,
there exists $C_P \ge 1$ depending only on $F$ and $\varepsilon$ such that for every integer
$X \ge 1$, $P_X = X + B_F^+(\varepsilon X)$ satisfies
`IsAdmissibleCoeffSet C_P (1 / [F : ℚ]) (bsszCoeffSet F ε X)` (witnessed by $w = 1$). -/
theorem exists_isAdmissibleCoeffSet_bsszCoeffSet {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_P ≥ 1, ∀ X : ℕ, 1 ≤ X →
      IsAdmissibleCoeffSet C_P (1 / (Module.finrank ℚ F : ℝ)) (bsszCoeffSet F ε X) := by
  obtain ⟨C_P, hCP, hnorm⟩ := exists_bsszCoeffSet_integral_and_norm_le (F := F) hε0 hε1
  refine ⟨C_P, hCP, fun X hX ↦ ?_⟩
  rw [isAdmissibleCoeffSet_iff]
  have hfin : (bsszCoeffSet F ε X).Finite := finite_bsszCoeffSet ε X
  have hX_in : (X : F) ∈ bsszCoeffSet F ε X :=
    mem_bsszCoeffSet_iff.mpr ⟨0, zero_mem_bsszAddBox (by positivity), add_zero _⟩
  have hX_mem : (X : F) ∈ bsszCoeffSet F ε X \ {0} :=
    ⟨hX_in, fun hX0 ↦ zero_notMem_bsszCoeffSet hε1 hX (Set.mem_singleton_iff.mp hX0 ▸ hX_in)⟩
  refine ⟨hfin, (Set.ncard_pos hfin.sdiff).mpr ⟨(X : F), hX_mem⟩, 1, fun p hp ↦ ?_⟩
  simpa using hnorm X hX p hp.1

/-- Along any sequence of positive integer scales $X_n \ge 1$, the shifted additive boxes
$P_{X_n} = X_n + B_F^+(\varepsilon X_n)$ ($\varepsilon \in (0, 1)$) form an admissible coefficient
family. -/
theorem isAdmissibleCoeffFamily_bsszCoeffSet {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {X : ℕ → ℕ}
    (hX : ∀ n, 1 ≤ X n) :
    IsAdmissibleCoeffFamily (fun n ↦ bsszCoeffSet F ε (X n)) := by
  rw [isAdmissibleCoeffFamily_iff]
  obtain ⟨C_P, hCP, hadm⟩ := exists_isAdmissibleCoeffSet_bsszCoeffSet (F := F) hε0 hε1
  have hd_pos : 0 < 1 / (Module.finrank ℚ F : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  exact ⟨C_P, hCP, 1 / (Module.finrank ℚ F : ℝ), hd_pos, fun n ↦ hadm (X n) (hX n)⟩

end AdditiveAdmissibility

/-! ### Multiplicative unit box bounds and lattice admissibility -/

section MultiplicativeAdmissibility

variable {F : Type*} [Field F]

/-- In a totally real field $F$, bounding $|\log|\sigma(x)|| \le Y$ over all real embeddings
$\sigma : F \hookrightarrow \mathbb{R}$ is equivalent to bounding $|\log(w(x))| \le Y$ over all
infinite places $w$ of $F$. -/
private lemma forall_realEmbedding_abs_log_le_iff [IsTotallyReal F] {x : F} {Y : ℝ} :
    (∀ σ : F →+* ℝ, |Real.log (|σ x|)| ≤ Y) ↔
      ∀ w : InfinitePlace F, |Real.log (w x)| ≤ Y := by
  constructor
  · intro hσ w
    have hw := IsTotallyReal.isReal w
    have hnorm := InfinitePlace.norm_embedding_of_isReal hw x
    rw [Real.norm_eq_abs] at hnorm
    rw [← hnorm]
    exact hσ (InfinitePlace.embedding_of_isReal hw)
  · intro hw σ
    let φ : F →+* ℂ := Complex.ofRealHom.comp σ
    have happly : (InfinitePlace.mk φ) x = |σ x| := by
      rw [InfinitePlace.apply]
      simp [φ]
    rw [← happly]
    exact hw (InfinitePlace.mk φ)

variable [NumberField F]

private noncomputable def unitLogSpaceLinearMap :
    (Fin (NumberField.Units.rank F) → ℝ) →ₗ[ℝ]
      NumberField.Units.dirichletUnitTheorem.logSpace F where
  toFun x w :=
    ∑ i : Fin (NumberField.Units.rank F),
      x i * (NumberField.Units.basisUnitLattice F i :
        NumberField.Units.dirichletUnitTheorem.logSpace F) w
  map_add' x y := by
    ext w
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext w
    simp [Finset.mul_sum, mul_assoc]

/-- The $\mathbb{R}$-linear equivalence $(\mathrm{Fin}(\mathrm{rank}\,F) \to \mathbb{R})
\simeq_{\mathbb{R}} \mathrm{logSpace}\,F$ extending `NumberField.Units.basisUnitLattice F`. -/
private noncomputable def unitLogSpaceEquiv :
    (Fin (NumberField.Units.rank F) → ℝ) ≃ₗ[ℝ]
      NumberField.Units.dirichletUnitTheorem.logSpace F := by
  classical
  let f := unitLogSpaceLinearMap (F := F)
  have hrange : LinearMap.range f = ⊤ := by
    refine top_unique ?_
    rw [← NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top F, Submodule.span_le]
    intro v hv
    let v' : NumberField.Units.unitLattice F := ⟨v, hv⟩
    let z : Fin (NumberField.Units.rank F) → ℤ :=
      (NumberField.Units.basisUnitLattice F).equivFun v'
    refine ⟨fun i ↦ (z i : ℝ), ?_⟩
    have hv_sum : v' = ∑ i, z i • NumberField.Units.basisUnitLattice F i :=
      ((NumberField.Units.basisUnitLattice F).sum_equivFun v').symm
    have hv_val : v = ∑ i, (z i : ℝ) •
        (NumberField.Units.basisUnitLattice F i :
          NumberField.Units.dirichletUnitTheorem.logSpace F) := by
      have h1 := congrArg Subtype.val hv_sum
      simpa [Int.cast_smul_eq_zsmul] using h1
    ext w
    simp [f, unitLogSpaceLinearMap, hv_val, Finset.sum_apply]
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp hrange
  have hrank : Module.finrank ℝ (NumberField.Units.dirichletUnitTheorem.logSpace F) =
      Module.finrank ℝ (Fin (NumberField.Units.rank F) → ℝ) :=
    (NumberField.Units.finrank_eq_rank F).trans (Module.finrank_fin_fun ℝ).symm
  let e₀ : NumberField.Units.dirichletUnitTheorem.logSpace F ≃ₗ[ℝ]
      (Fin (NumberField.Units.rank F) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ hrank
  have hinj_comp : Function.Injective (e₀.toLinearMap ∘ₗ f) :=
    LinearMap.injective_iff_surjective.mpr (e₀.surjective.comp hsurj)
  have hinj : Function.Injective f := fun x y hxy ↦
    hinj_comp (by simp [hxy])
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

private lemma unitLogSpaceEquiv_latticeExp (g : unitSubgroup F) :
    unitLogSpaceEquiv (F := F)
      (fun i ↦ (latticeExp (unitSubgroupModTorsionEquiv F) g i : ℝ)) =
      NumberField.Units.logEmbedding F
        (Additive.ofMul ((unitSubgroupEquiv F).symm g)) := by
  let u : (𝓞 F)ˣ := (unitSubgroupEquiv F).symm g
  let v : NumberField.Units.unitLattice F :=
    NumberField.Units.logEmbeddingEquiv F (Additive.ofMul (QuotientGroup.mk u))
  have hcoord : latticeExp (unitSubgroupModTorsionEquiv F) g =
      (NumberField.Units.basisUnitLattice F).equivFun v := by
    ext i
    rw [latticeExp_unitSubgroupModTorsionEquiv, NumberField.Units.basisUnitLattice,
      Module.Basis.map_equivFun, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have hv_sum : v = ∑ i, latticeExp (unitSubgroupModTorsionEquiv F) g i •
      NumberField.Units.basisUnitLattice F i := by
    rw [hcoord]
    exact ((NumberField.Units.basisUnitLattice F).sum_equivFun v).symm
  have hv_log : (v : NumberField.Units.dirichletUnitTheorem.logSpace F) =
      NumberField.Units.logEmbedding F (Additive.ofMul u) :=
    NumberField.Units.logEmbeddingEquiv_apply F u
  ext w
  change unitLogSpaceLinearMap (F := F) _ w = _
  rw [← hv_log]
  have hval := congrArg (fun x : NumberField.Units.unitLattice F ↦
    (x : NumberField.Units.dirichletUnitTheorem.logSpace F) w) hv_sum
  simpa [unitLogSpaceLinearMap, Finset.sum_apply, Int.cast_smul_eq_zsmul] using hval.symm

private lemma unitLogSpaceEquiv_intCast (z : Fin (NumberField.Units.rank F) → ℤ) :
    unitLogSpaceEquiv (F := F) (fun i ↦ (z i : ℝ)) =
      NumberField.Units.logEmbedding F
        (Additive.ofMul (∏ i, NumberField.Units.fundSystem F i ^ z i)) := by
  ext w
  change unitLogSpaceLinearMap (F := F) (fun i ↦ (z i : ℝ)) w = _
  rw [ofMul_prod, map_sum]
  simp [unitLogSpaceLinearMap, Finset.sum_apply, ofMul_zpow,
    NumberField.Units.logEmbedding_fundSystem]

variable [IsTotallyReal F]

/-- **Two-sided size bounds and full-dimensional lattice admissibility for the unit box**: there
exist constants $c_G > 0$, $C'_G > 0$, and $C_G \ge 1$ depending only on $F$ such that for every
real $Y \ge 2$:
1. $c_G Y^{[F : \mathbb{Q}] - 1} \le |B_F^\times(Y)| \le C'_G Y^{[F : \mathbb{Q}] - 1}$, and
2. `IsMulLatticeSetAt (unitSubgroupModTorsionEquiv F) c_G C_G Y (bsszUnitGroupBox F Y)`. -/
theorem exists_bsszUnitBox_bounds_and_isMulLatticeSetAt :
    ∃ c_G > 0, ∃ C'_G > 0, ∃ C_G ≥ 1, ∀ Y : ℝ, 2 ≤ Y →
      (c_G * Y ^ (Module.finrank ℚ F - 1) ≤ ((bsszUnitBox F Y).ncard : ℝ) ∧
        ((bsszUnitBox F Y).ncard : ℝ) ≤ C'_G * Y ^ (Module.finrank ℚ F - 1)) ∧
      IsMulLatticeSetAt (unitSubgroupModTorsionEquiv F) c_G C_G Y (bsszUnitGroupBox F Y) := by
  classical
  set r := NumberField.Units.rank F
  set d := Module.finrank ℚ F
  have hr_eq : r = d - 1 := units_rank_eq_of_isTotallyReal (F := F)
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  let L := unitLogSpaceEquiv (F := F)
  obtain ⟨K₁, hK₁, hsup⟩ := exists_sup_apply_le_of_linearEquiv L
  obtain ⟨K₂, hK₂, hcoord⟩ := exists_coord_le_of_linearEquiv L
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁
  let c₀ : ℝ := 1 / ((d : ℝ) * K₁)
  have hc₀_pos : 0 < c₀ := by positivity
  let c_G : ℝ := c₀ ^ r
  have hc_G_pos : 0 < c_G := by positivity
  have _ : Finite (CommGroup.torsion (unitSubgroup F)) :=
    finite_torsion_subgroup (unitSubgroup F)
  have htor_pos : 0 < (Nat.card (CommGroup.torsion (unitSubgroup F)) : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  let C'_G : ℝ := (Nat.card (CommGroup.torsion (unitSubgroup F)) : ℝ) * (3 * K₂) ^ r
  have hC'_G_pos : 0 < C'_G := by positivity
  let decode : (Fin r → ℤ) → unitSubgroup F := fun z ↦
    unitSubgroupEquiv F (∏ i : Fin r, NumberField.Units.fundSystem F i ^ z i)
  have hdecode_inj : Function.Injective decode := by
    intro z₁ z₂ hz
    have hu : (∏ i : Fin r, NumberField.Units.fundSystem F i ^ z₁ i) =
        ∏ i : Fin r, NumberField.Units.fundSystem F i ^ z₂ i :=
      (unitSubgroupEquiv F).injective hz
    have h1 := NumberField.Units.fun_eq_repr F (Subgroup.one_mem _)
      (x := ∏ i : Fin r, NumberField.Units.fundSystem F i ^ z₁ i) (f := z₁) (one_mul _).symm
    have h2 := NumberField.Units.fun_eq_repr F (Subgroup.one_mem _)
      (x := ∏ i : Fin r, NumberField.Units.fundSystem F i ^ z₁ i) (f := z₂)
      (by rw [one_mul, hu])
    exact h1.trans h2.symm
  refine ⟨c_G, hc_G_pos, C'_G, hC'_G_pos, K₂, hK₂, fun Y hY ↦ ?_⟩
  have hY0 : 0 ≤ Y := by linarith
  have hexp_le : ∀ g ∈ bsszUnitGroupBox F Y, ∀ i : Fin r,
      |(latticeExp (unitSubgroupModTorsionEquiv F) g i : ℝ)| ≤ K₂ * Y := by
    intro g hg i
    rw [mem_bsszUnitGroupBox_iff, forall_realEmbedding_abs_log_le_iff] at hg
    refine hcoord (fun j ↦ (latticeExp (unitSubgroupModTorsionEquiv F) g j : ℝ)) hY0
      (fun w ↦ ?_) i
    rw [unitLogSpaceEquiv_latticeExp,
      NumberField.Units.dirichletUnitTheorem.logEmbedding_component,
      IsTotallyReal.mult_eq w.val, Nat.cast_one, one_mul, ← NumberField.Units.coe_coe,
      coe_unitSubgroupEquiv_symm_apply]
    exact hg w.val
  have hlb : c_G * Y ^ r ≤ ((bsszUnitGroupBox F Y).ncard : ℝ) := by
    set t : ℝ := c₀ * Y
    have ht : 0 ≤ t := by positivity
    have hsub : decode '' (intCube r ⌊t⌋₊ : Set (Fin r → ℤ)) ⊆ bsszUnitGroupBox F Y := by
      rintro _ ⟨z, hz, rfl⟩
      rw [Finset.mem_coe, mem_intCube_iff] at hz
      rw [mem_bsszUnitGroupBox_iff, forall_realEmbedding_abs_log_le_iff]
      set u : (𝓞 F)ˣ := ∏ i : Fin r, NumberField.Units.fundSystem F i ^ z i
      have hcoe : (((decode z : unitSubgroup F) : Fˣ) : F) = (u : F) :=
        coe_unitSubgroupEquiv_apply u
      rw [hcoe]
      have hz_le : ∀ j, |(z j : ℝ)| ≤ t := fun j ↦ (hz j).trans (Nat.floor_le ht)
      have hlog_comp : ∀ w : {w : InfinitePlace F // w ≠ NumberField.Units.dirichletUnitTheorem.w₀},
          |NumberField.Units.logEmbedding F (Additive.ofMul u) w| ≤ K₁ * t := by
        intro w
        rw [← unitLogSpaceEquiv_intCast]
        exact hsup _ ht hz_le w
      intro w
      by_cases hw : w = NumberField.Units.dirichletUnitTheorem.w₀
      · subst hw
        have hsum := NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component u
        rw [IsTotallyReal.mult_eq (NumberField.Units.dirichletUnitTheorem.w₀ : InfinitePlace F),
          Nat.cast_one, neg_one_mul] at hsum
        have hneg : Real.log (NumberField.Units.dirichletUnitTheorem.w₀ (u : F)) =
            -∑ w', NumberField.Units.logEmbedding F (Additive.ofMul u) w' :=
          by linarith
        have hcard_le : (Fintype.card
            {w' : InfinitePlace F // w' ≠ NumberField.Units.dirichletUnitTheorem.w₀} : ℝ) ≤
            (d : ℝ) := by
          have hsub_le : Fintype.card
              {w' : InfinitePlace F // w' ≠ NumberField.Units.dirichletUnitTheorem.w₀} ≤
              Fintype.card (InfinitePlace F) := Fintype.card_subtype_le _
          rw [card_infinitePlace_eq_finrank_of_isTotallyReal] at hsub_le
          exact_mod_cast hsub_le
        calc |Real.log (NumberField.Units.dirichletUnitTheorem.w₀ (u : F))|
            = |∑ w', NumberField.Units.logEmbedding F (Additive.ofMul u) w'| := by
                rw [hneg, abs_neg]
          _ ≤ ∑ w', |NumberField.Units.logEmbedding F (Additive.ofMul u) w'| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _w', K₁ * t := Finset.sum_le_sum fun w' _ ↦ hlog_comp w'
          _ = (Fintype.card
                {w' : InfinitePlace F // w' ≠ NumberField.Units.dirichletUnitTheorem.w₀} : ℝ) *
              (K₁ * t) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (K₁ * t) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = Y := by
              dsimp [t, c₀]
              field_simp
      · have hw' := hlog_comp ⟨w, hw⟩
        rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component,
          IsTotallyReal.mult_eq w, Nat.cast_one, one_mul] at hw'
        calc |Real.log (w (u : F))|
            ≤ K₁ * t := hw'
          _ = 1 * (K₁ * t) := (one_mul _).symm
          _ ≤ (d : ℝ) * (K₁ * t) := mul_le_mul_of_nonneg_right hd1 (by positivity)
          _ = Y := by
              dsimp [t, c₀]
              field_simp
    have hcard_le : (intCube r ⌊t⌋₊).card ≤ (bsszUnitGroupBox F Y).ncard := by
      calc (intCube r ⌊t⌋₊).card
          = ((intCube r ⌊t⌋₊ : Set (Fin r → ℤ))).ncard := (Set.ncard_coe_finset _).symm
        _ = (decode '' (intCube r ⌊t⌋₊ : Set (Fin r → ℤ))).ncard :=
            (Set.ncard_image_of_injective _ hdecode_inj).symm
        _ ≤ (bsszUnitGroupBox F Y).ncard :=
            Set.ncard_le_ncard hsub (finite_bsszUnitGroupBox Y)
    calc c_G * Y ^ r
        = t ^ r := by dsimp [c_G, t]; rw [mul_pow]
      _ ≤ ((intCube r ⌊t⌋₊).card : ℝ) := pow_le_card_intCube_floor r ht
      _ ≤ ((bsszUnitGroupBox F Y).ncard : ℝ) := by exact_mod_cast hcard_le
  have hmulLat : IsMulLatticeSetAt (unitSubgroupModTorsionEquiv F) c_G K₂ Y
      (bsszUnitGroupBox F Y) :=
    (isMulLatticeSetAt_iff (unitSubgroupModTorsionEquiv F)).mpr
      ⟨finite_bsszUnitGroupBox Y, hexp_le, hlb⟩
  have hncard_eq : (bsszUnitBox F Y).ncard = (bsszUnitGroupBox F Y).ncard := by
    rw [bsszUnitBox_def, ncard_mulLatticeSet]
  have hub : ((bsszUnitBox F Y).ncard : ℝ) ≤ C'_G * Y ^ (d - 1) := by
    rw [hncard_eq, ← hr_eq]
    calc ((bsszUnitGroupBox F Y).ncard : ℝ)
        ≤ (Nat.card (CommGroup.torsion (unitSubgroup F)) : ℝ) * (3 * K₂ * Y) ^ r :=
          ncard_le_of_isMulLatticeSetAt (unitSubgroupModTorsionEquiv F) hK₂ hY hmulLat
      _ = C'_G * Y ^ r := by
          dsimp [C'_G]
          rw [mul_pow, mul_assoc]
  have hlb_box : c_G * Y ^ (d - 1) ≤ ((bsszUnitBox F Y).ncard : ℝ) := by
    rw [hncard_eq, ← hr_eq]
    exact hlb
  exact ⟨⟨hlb_box, hub⟩, hmulLat⟩

/-- Along any sequence of real scales $Y_n \ge 2$, the multiplicative unit boxes
`bsszUnitGroupBox F (Y n)` form a full-dimensional multiplicative lattice family in
`unitSubgroup F`. -/
theorem isFullDimMulLatticeFamily_bsszUnitGroupBox {Y : ℕ → ℝ} (hY : ∀ n, 2 ≤ Y n) :
    IsFullDimMulLatticeFamily (unitSubgroupModTorsionEquiv F) Y
      (fun n ↦ bsszUnitGroupBox F (Y n)) := by
  rw [isFullDimMulLatticeFamily_iff]
  obtain ⟨c_G, hc_G, _, -, C_G, hCG, hunit⟩ :=
    exists_bsszUnitBox_bounds_and_isMulLatticeSetAt (F := F)
  exact ⟨hY, c_G, hc_G, C_G, hCG, fun n ↦ (hunit (Y n) (hY n)).2⟩

end MultiplicativeAdmissibility

/-! ### Fixed-$Y$ non-maximal sumset regime -/

section FixedUnitScale

/-- Every element of $A_{X, Y} = (X + B_F^+(\varepsilon X)) B_F^\times(Y)$ is an algebraic integer
whose real conjugates have absolute value at most $(1 + \varepsilon) e^Y X$. -/
theorem bsszSet_subset_bsszAddBox {F : Type*} [Field F] (ε : ℝ) (X : ℕ) (Y : ℝ) :
    bsszSet F ε X Y ⊆ bsszAddBox F ((1 + ε) * Real.exp Y * (X : ℝ)) := by
  rintro _ ⟨p, hp, u, hu, rfl⟩
  obtain ⟨α, hα, rfl⟩ := mem_bsszCoeffSet_iff.mp hp
  rw [mem_bsszAddBox_iff] at hα
  have hu_box : u ∈ bsszAddBox F (Real.exp Y) := bsszUnitBox_subset_bsszAddBox_exp Y hu
  rw [mem_bsszAddBox_iff] at hu_box
  rw [mem_bsszAddBox_iff]
  have hintX : IsIntegral ℤ (X : F) := by
    simpa only [map_natCast] using (X : 𝓞 F).isIntegral_coe
  refine ⟨(hintX.add hα.1).mul hu_box.1, fun σ ↦ ?_⟩
  rw [map_mul, map_add, map_natCast, abs_mul]
  have hp_le : |(X : ℝ) + σ α| ≤ (1 + ε) * (X : ℝ) := by
    calc |(X : ℝ) + σ α|
        ≤ |(X : ℝ)| + |σ α| := abs_add_le _ _
      _ ≤ (X : ℝ) + ε * (X : ℝ) := by
          rw [abs_of_nonneg (Nat.cast_nonneg X)]
          linarith [hα.2 σ]
      _ = (1 + ε) * (X : ℝ) := by ring
  calc |(X : ℝ) + σ α| * |σ u|
      ≤ ((1 + ε) * (X : ℝ)) * Real.exp Y :=
        mul_le_mul hp_le (hu_box.2 σ) (abs_nonneg _) ((abs_nonneg _).trans hp_le)
    _ = (1 + ε) * Real.exp Y * (X : ℝ) := by ring

/-- **Sumset containment at fixed unit scale**:
$A_{X, Y} + A_{X, Y} \subseteq B_F^+\bigl(2 (1 + \varepsilon) e^Y X\bigr)$. -/
theorem bsszSet_add_self_subset_bsszAddBox {F : Type*} [Field F] (ε : ℝ) (X : ℕ) (Y : ℝ) :
    bsszSet F ε X Y + bsszSet F ε X Y ⊆
      bsszAddBox F (2 * (1 + ε) * Real.exp Y * (X : ℝ)) := by
  calc bsszSet F ε X Y + bsszSet F ε X Y
      ⊆ bsszAddBox F ((1 + ε) * Real.exp Y * (X : ℝ)) +
          bsszAddBox F ((1 + ε) * Real.exp Y * (X : ℝ)) :=
        Set.add_subset_add (bsszSet_subset_bsszAddBox ε X Y) (bsszSet_subset_bsszAddBox ε X Y)
    _ ⊆ bsszAddBox F
          ((1 + ε) * Real.exp Y * (X : ℝ) + (1 + ε) * Real.exp Y * (X : ℝ)) :=
        bsszAddBox_add_subset _ _
    _ = bsszAddBox F (2 * (1 + ε) * Real.exp Y * (X : ℝ)) := by
        congr 1
        ring

/-- **Linear sumset bound at fixed unit scale**: in a totally real number field $F$, for fixed
$\varepsilon > 0$ and $Y \ge 0$, there exists $C > 0$ depending only on $F$, $\varepsilon$, and $Y$
such that $|A_{X, Y} + A_{X, Y}| \le C |A_{X, Y}|$ for every integer $X \ge 1$. -/
theorem exists_bsszSet_add_self_ncard_le_mul {F : Type*} [Field F] [NumberField F]
    [IsTotallyReal F] {ε Y : ℝ} (hε0 : 0 < ε) (hY : 0 ≤ Y) :
    ∃ C > 0, ∀ X : ℕ, 1 ≤ X →
      ((bsszSet F ε X Y + bsszSet F ε X Y).ncard : ℝ) ≤ C * ((bsszSet F ε X Y).ncard : ℝ) := by
  set d := Module.finrank ℚ F
  obtain ⟨_, -, C₀, hC₀, hbox⟩ := exists_bsszAddBox_ncard_bounds (F := F)
  obtain ⟨c_pos, hc_pos, _, -, hcoeff⟩ := exists_bsszCoeffSet_ncard_bounds (F := F) hε0
  let B : ℝ := 2 * (1 + ε) * Real.exp Y
  have hB_pos : 0 < B := by positivity
  let C : ℝ := (C₀ * B + 1) ^ d / c_pos
  refine ⟨C, by positivity, fun X hX ↦ ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
  have hBX_nonneg : 0 ≤ B * (X : ℝ) := by positivity
  have hcoeff_sub : bsszCoeffSet F ε X ⊆ bsszSet F ε X Y := by
    intro p hp
    rw [bsszSet_def]
    simpa using Set.mul_mem_mul hp (one_mem_bsszUnitBox (F := F) hY)
  have hP_le_A : ((bsszCoeffSet F ε X).ncard : ℝ) ≤ ((bsszSet F ε X Y).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hcoeff_sub (finite_bsszSet ε X Y)
  have hXd_le_A : (X : ℝ) ^ d ≤ (1 / c_pos) * ((bsszSet F ε X Y).ncard : ℝ) := by
    have h1 : c_pos * (X : ℝ) ^ d ≤ ((bsszSet F ε X Y).ncard : ℝ) :=
      (hcoeff X hX).1.trans hP_le_A
    rw [one_div_mul_eq_div, le_div_iff₀' hc_pos]
    exact h1
  have hsum_le_box : (bsszSet F ε X Y + bsszSet F ε X Y).ncard ≤
      (bsszAddBox F (B * (X : ℝ))).ncard :=
    Set.ncard_le_ncard (bsszSet_add_self_subset_bsszAddBox ε X Y) (finite_bsszAddBox (B * (X : ℝ)))
  calc ((bsszSet F ε X Y + bsszSet F ε X Y).ncard : ℝ)
      ≤ ((bsszAddBox F (B * (X : ℝ))).ncard : ℝ) := by exact_mod_cast hsum_le_box
    _ ≤ (C₀ * (B * (X : ℝ)) + 1) ^ d := (hbox hBX_nonneg).2
    _ ≤ (C₀ * (B * (X : ℝ)) + (X : ℝ)) ^ d := by gcongr
    _ = (C₀ * B + 1) ^ d * (X : ℝ) ^ d := by rw [← mul_pow]; ring_nf
    _ ≤ (C₀ * B + 1) ^ d * ((1 / c_pos) * ((bsszSet F ε X Y).ncard : ℝ)) :=
        mul_le_mul_of_nonneg_left hXd_le_A (by positivity)
    _ = C * ((bsszSet F ε X Y).ncard : ℝ) := by
        dsimp [C]
        ring

end FixedUnitScale

end Papers.arxiv_2610_26737
