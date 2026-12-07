module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prateek Prateek, Giuseppe Capobianco, Kai
   Partmann, Kerstin Weinberg, Michael Ortiz, Sigrid Leyendecker, "A variational framework for
   bond-based peridynamics with spatially varying horizons and its asynchronous time
   integration", arXiv:2608.23121 (v2), https://arxiv.org/abs/2608.23121. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Bond-Based Peridynamics with Spatially Varying Horizons: Core Definitions

Core spatial discretisation, horizon and dual-horizon neighbourhood families, bond vectors,
energies, internal force densities, linear and angular momenta, and the non-uniform 1D bar
witness from Section 2 of Prateek et al. (`arXiv:2608.23121v2`).

## Main declarations
- Bond geometry and neighbourhoods: `refBond`, `defBond`, `horizonFamily`, `properHorizonFamily`,
  `dualHorizonFamily`, `mem_dualHorizonFamily_iff`, `dualHorizonFamily_eq_horizonFamily_of_const`.
- Energies and forces: `kineticEnergy`, `localPotentialEnergy`, `internalPotentialEnergy`,
  `dualHorizonInternalForce`, `singleHorizonInternalForce`,
  `sum_dualHorizonInternalForce_eq_zero`, `dualHorizonInternalForce_eq_singleHorizon_of_const`.
- Momenta and 3D cross product: `cross3`, `linearMomentum`, `angularMomentum`,
  `sum_cross_dualHorizonInternalForce_eq_zero`.
- Non-uniform bar witness: `barRefPos`, `barHorizon`, `barAsymmetric_mem`,
  `barAsymmetric_not_mem`, `barAsymmetric_mem_dual`.

## Source correspondence
- `chapter/bbpd.tex`
  (`\label{sec:bond_based_pd_with_variable_horizons}`,
  `\label{subsec:eqn_motion_and_DH_equivalence}`, `\label{sec:wave_prop_in_a_bar}`):
  Equations (1)–(11), (13)–(16), (18)–(20), Remarks 1–2, and Figure 5
  (`\label{fig:homogeneous_and_non_homogeneous_diagrams}`).
-/

public section

namespace Papers.arxiv_2608_23121

open scoped BigOperators

section BondGeometry

variable {ι : Type*} {d : ℕ}

/-- Reference bond vector $\mathbf{X}_{ij} = \mathbf{X}_j - \mathbf{X}_i$ between material points
`i` and `j` in `EuclideanSpace ℝ (Fin d)`. -/
def refBond (X : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) : EuclideanSpace ℝ (Fin d) :=
  X j - X i

lemma refBond_def (X : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    refBond X i j = X j - X i := by
  unfold refBond; rfl

@[simp, grind =]
lemma refBond_self (X : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    refBond X i i = 0 := by
  rw [refBond_def, sub_self]

lemma refBond_swap (X : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    refBond X j i = -refBond X i j := by
  rw [refBond_def, refBond_def, neg_sub]

/-- Deformed bond vector $\mathbf{x}_{ij} = \mathbf{x}_j - \mathbf{x}_i$ between material points
`i` and `j` in `EuclideanSpace ℝ (Fin d)`. -/
def defBond (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) : EuclideanSpace ℝ (Fin d) :=
  x j - x i

lemma defBond_def (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    defBond x i j = x j - x i := by
  unfold defBond; rfl

@[simp, grind =]
lemma defBond_self (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    defBond x i i = 0 := by
  rw [defBond_def, sub_self]

lemma defBond_swap (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    defBond x j i = -defBond x i j := by
  rw [defBond_def, defBond_def, neg_sub]

lemma defBond_add (x y : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    defBond (x + y) i j = defBond x i j + defBond y i j := by
  rw [defBond_def, defBond_def, defBond_def, Pi.add_apply, Pi.add_apply]
  exact (sub_add_sub_comm (x j) (x i) (y j) (y i)).symm

lemma defBond_smul (c : ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    defBond (c • x) i j = c • defBond x i j := by
  rw [defBond_def, defBond_def, Pi.smul_apply, Pi.smul_apply]
  exact (smul_sub c (x j) (x i)).symm

section Families

variable [Fintype ι]

/-- Primary horizon family
$\mathscr{H}_i = \{ j \mid \|\mathbf{X}_j - \mathbf{X}_i\| \le \delta_i \}$
of material point `i` under spatially varying horizon `δ : ι → ℝ`. -/
noncomputable def horizonFamily (X : ι → EuclideanSpace ℝ (Fin d)) (δ : ι → ℝ) (i : ι) :
    Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ ‖refBond X i j‖ ≤ δ i

@[simp, grind =]
lemma mem_horizonFamily_iff {X : ι → EuclideanSpace ℝ (Fin d)} {δ : ι → ℝ} {i j : ι} :
    j ∈ horizonFamily X δ i ↔ ‖refBond X i j‖ ≤ δ i := by
  classical
  unfold horizonFamily
  simp

/-- Proper horizon family $\mathscr{H}_i \setminus \{i\}$ excluding the degenerate self-bond
`j = i`. -/
noncomputable def properHorizonFamily (X : ι → EuclideanSpace ℝ (Fin d)) (δ : ι → ℝ) (i : ι) :
    Finset ι := by
  classical
  exact (horizonFamily X δ i).erase i

lemma properHorizonFamily_def (X : ι → EuclideanSpace ℝ (Fin d)) (δ : ι → ℝ) (i : ι) :
    properHorizonFamily X δ i = by
      classical
      exact (horizonFamily X δ i).erase i := by
  unfold properHorizonFamily; rfl

@[simp, grind =]
lemma mem_properHorizonFamily_iff {X : ι → EuclideanSpace ℝ (Fin d)} {δ : ι → ℝ} {i j : ι} :
    j ∈ properHorizonFamily X δ i ↔ j ≠ i ∧ ‖refBond X i j‖ ≤ δ i := by
  classical
  unfold properHorizonFamily
  simp

/-- Dual-horizon family $\mathscr{H}'_i = \{ j \mid i \in \mathscr{H}_j \}$ collecting all points
`j` whose horizon contains `i`. -/
noncomputable def dualHorizonFamily (X : ι → EuclideanSpace ℝ (Fin d)) (δ : ι → ℝ) (i : ι) :
    Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ i ∈ horizonFamily X δ j

@[simp, grind =]
lemma mem_dualHorizonFamily_iff {X : ι → EuclideanSpace ℝ (Fin d)} {δ : ι → ℝ} {i j : ι} :
    j ∈ dualHorizonFamily X δ i ↔ i ∈ horizonFamily X δ j := by
  classical
  unfold dualHorizonFamily
  simp

/-- When the horizon is spatially uniform (`δ i = δ₀` for all `i`), the primary and dual horizon
families coincide: $\mathscr{H}'_i = \mathscr{H}_i$. -/
theorem dualHorizonFamily_eq_horizonFamily_of_const {X : ι → EuclideanSpace ℝ (Fin d)}
    {δ : ι → ℝ} {δ₀ : ℝ} (hδ : ∀ i, δ i = δ₀) (i : ι) :
    dualHorizonFamily X δ i = horizonFamily X δ i := by
  ext j
  rw [mem_dualHorizonFamily_iff, mem_horizonFamily_iff, mem_horizonFamily_iff,
    hδ i, hδ j, refBond_swap, norm_neg]

end Families

end BondGeometry

section EnergiesAndForces

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Total kinetic energy
$T(\dot{\mathbf{x}}) = \frac{1}{2} \sum_i \varrho_i V_i \|\dot{\mathbf{x}}_i\|^2$
of the discrete peridynamic body. -/
noncomputable def kineticEnergy (ϱ V : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, ϱ i * V i * ‖v i‖ ^ 2

lemma kineticEnergy_def (ϱ V : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) :
    kineticEnergy ϱ V v = (1 / 2 : ℝ) * ∑ i : ι, ϱ i * V i * ‖v i‖ ^ 2 := by
  unfold kineticEnergy; rfl

/-- Local internal potential energy density
$\pi^{\mathrm{int}}_i(\mathbf{x}) =
  \sum_{j \in \mathscr{H}_i} \pi^{\mathrm{int}}_{ij}(\mathbf{x}_{ij}, \mathbf{X}_{ij}) V_j$
contributed by the horizon family of point `i`. -/
noncomputable def localPotentialEnergy (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : ι) (x : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ horizonFamily X δ i, π i j (defBond x i j) (refBond X i j) * V j

lemma localPotentialEnergy_def (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    localPotentialEnergy X V δ π i x =
      ∑ j ∈ horizonFamily X δ i, π i j (defBond x i j) (refBond X i j) * V j := by
  unfold localPotentialEnergy; rfl

/-- Total internal potential energy
$\Pi^{\mathrm{int}}(\mathbf{x}) = \sum_i \pi^{\mathrm{int}}_i(\mathbf{x}) V_i$ of the discrete
peridynamic body. -/
noncomputable def internalPotentialEnergy (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ι, localPotentialEnergy X V δ π i x * V i

lemma internalPotentialEnergy_def (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    internalPotentialEnergy X V δ π x =
      ∑ i : ι, ∑ j ∈ horizonFamily X δ i, π i j (defBond x i j) (refBond X i j) * V j * V i := by
  unfold internalPotentialEnergy
  simp only [localPotentialEnergy_def, Finset.sum_mul]

/-- Net internal force density at material point `i` in dual-horizon bond-based peridynamics:
$\sum_{j \in \mathscr{H}_i} \mathbf{f}_{ij}(\mathbf{x}_{ij}, \mathbf{X}_{ij}) V_j -
  \sum_{j \in \mathscr{H}'_i} \mathbf{f}_{ji}(\mathbf{x}_{ji}, \mathbf{X}_{ji}) V_j$. -/
noncomputable def dualHorizonInternalForce (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) : EuclideanSpace ℝ (Fin d) :=
  (∑ j ∈ horizonFamily X δ i, V j • f i j (defBond x i j) (refBond X i j)) -
    (∑ j ∈ dualHorizonFamily X δ i, V j • f j i (defBond x j i) (refBond X j i))

lemma dualHorizonInternalForce_def (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    dualHorizonInternalForce X V δ f x i =
      (∑ j ∈ horizonFamily X δ i, V j • f i j (defBond x i j) (refBond X i j)) -
        (∑ j ∈ dualHorizonFamily X δ i, V j • f j i (defBond x j i) (refBond X j i)) := by
  unfold dualHorizonInternalForce; rfl

/-- Classical single-horizon bond-based peridynamic internal force density
$2 \sum_{j \in \mathscr{H}_i} \mathbf{f}_{ij}(\mathbf{x}_{ij}, \mathbf{X}_{ij}) V_j$. -/
noncomputable def singleHorizonInternalForce (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) : EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ) • ∑ j ∈ horizonFamily X δ i, V j • f i j (defBond x i j) (refBond X i j)

lemma singleHorizonInternalForce_def (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    singleHorizonInternalForce X V δ f x i =
      (2 : ℝ) • ∑ j ∈ horizonFamily X δ i, V j • f i j (defBond x i j) (refBond X i j) := by
  unfold singleHorizonInternalForce; rfl

/-- Helper identity swapping the double sum over primary horizon families $\mathscr{H}_i$ and
dual horizon families $\mathscr{H}'_i$. -/
theorem sum_dualHorizon_swap {M : Type*} [AddCommMonoid M]
    (X : ι → EuclideanSpace ℝ (Fin d)) (δ : ι → ℝ) (g : ι → ι → M) :
    (∑ i : ι, ∑ j ∈ dualHorizonFamily X δ i, g j i) =
      ∑ i : ι, ∑ j ∈ horizonFamily X δ i, g i j := by
  classical
  have h1 : (∑ i : ι, ∑ j ∈ dualHorizonFamily X δ i, g j i) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (ι × ι)).filter
        (fun p ↦ p.1 ∈ horizonFamily X δ p.2), g p.2 p.1 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ ↦ rfl
    ext j
    simp [mem_dualHorizonFamily_iff]
  have h2 : (∑ i : ι, ∑ j ∈ horizonFamily X δ i, g i j) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (ι × ι)).filter
        (fun p ↦ p.2 ∈ horizonFamily X δ p.1), g p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ ↦ rfl
    ext j
    simp
  rw [h1, h2]
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
    exact hq
  · intro _ _; rfl

/-- Total internal force balance in dual-horizon bond-based peridynamics: for arbitrary spatially
varying horizons `δ : ι → ℝ` and any pairwise force field `f`, the volume-weighted sum of all
internal forces vanishes identically:
$\sum_i V_i \mathbf{F}^{\mathrm{int,DH}}_i = \mathbf{0}$. -/
theorem sum_dualHorizonInternalForce_eq_zero (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ i : ι, V i • dualHorizonInternalForce X V δ f x i) = 0 := by
  simp only [dualHorizonInternalForce_def, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
    smul_smul]
  have hswap :
      (∑ i : ι, ∑ j ∈ dualHorizonFamily X δ i,
        (V i * V j) • f j i (defBond x j i) (refBond X j i)) =
      ∑ i : ι, ∑ j ∈ horizonFamily X δ i,
        (V i * V j) • f i j (defBond x i j) (refBond X i j) := by
    have h := sum_dualHorizon_swap X δ
      (fun a b ↦ (V b * V a) • f a b (defBond x a b) (refBond X a b))
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    ring_nf
  rw [hswap, sub_self]

/-- Reduction to single-horizon BB-PD in the uniform-horizon case (Remark 2): when `δ i = δ₀` for
all `i` and `f` is antisymmetric under bond reversal (`f j i (-u) (-Y) = -f i j u Y`),
the dual-horizon internal force equals the factor-of-2 single-horizon internal force. -/
theorem dualHorizonInternalForce_eq_singleHorizon_of_const {X : ι → EuclideanSpace ℝ (Fin d)}
    {V δ : ι → ℝ} {δ₀ : ℝ} (hδ : ∀ i, δ i = δ₀)
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hanti : ∀ i j u Y, f j i (-u) (-Y) = -f i j u Y)
    (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    dualHorizonInternalForce X V δ f x i = singleHorizonInternalForce X V δ f x i := by
  rw [dualHorizonInternalForce_def, singleHorizonInternalForce_def,
    dualHorizonFamily_eq_horizonFamily_of_const hδ i]
  have hterm :
      (∑ j ∈ horizonFamily X δ i, V j • f j i (defBond x j i) (refBond X j i)) =
      -∑ j ∈ horizonFamily X δ i, V j • f i j (defBond x i j) (refBond X i j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [defBond_swap, refBond_swap, hanti, smul_neg]
  rw [hterm, sub_neg_eq_add, two_smul]

end EnergiesAndForces

section Momenta

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)` lifted from
Mathlib's `crossProduct` on `Fin 3 → ℝ`. -/
def cross3 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 3) where
  toFun u :=
    { toFun := fun v ↦ WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))
      map_add' := fun v₁ v₂ ↦ by
        apply WithLp.ofLp_injective
        exact (crossProduct (WithLp.ofLp u)).map_add (WithLp.ofLp v₁) (WithLp.ofLp v₂)
      map_smul' := fun c v ↦ by
        apply WithLp.ofLp_injective
        exact (crossProduct (WithLp.ofLp u)).map_smul c (WithLp.ofLp v) }
  map_add' u₁ u₂ := by
    ext v i
    exact congrFun (congrArg (fun f ↦ f (WithLp.ofLp v))
      (crossProduct.map_add (WithLp.ofLp u₁) (WithLp.ofLp u₂))) i
  map_smul' c u := by
    ext v i
    exact congrFun (congrArg (fun f ↦ f (WithLp.ofLp v))
      (crossProduct.map_smul c (WithLp.ofLp u))) i

lemma cross3_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by
  unfold cross3; rfl

@[simp, grind =]
lemma cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i
  fin_cases i <;> simp [cross3_apply, crossProduct] <;> ring

lemma cross3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) : cross3 v u = -cross3 u v := by
  ext i
  fin_cases i <;> simp [cross3_apply, crossProduct] <;> ring

lemma cross3_sub_self_eq_zero (xᵢ xⱼ : EuclideanSpace ℝ (Fin 3)) :
    cross3 xᵢ (xⱼ - xᵢ) - cross3 xⱼ (xⱼ - xᵢ) = 0 := by
  rw [← LinearMap.sub_apply, ← map_sub]
  have h : xᵢ - xⱼ = -(xⱼ - xᵢ) := (neg_sub xⱼ xᵢ).symm
  rw [h, map_neg, LinearMap.neg_apply, cross3_self, neg_zero]

/-- Total discrete linear momentum $\mathbf{P} = \sum_i \varrho_i V_i \mathbf{v}_i$. -/
def linearMomentum (ϱ V : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : ι, (ϱ i * V i) • v i

lemma linearMomentum_def (ϱ V : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) :
    linearMomentum ϱ V v = ∑ i : ι, (ϱ i * V i) • v i := by
  unfold linearMomentum; rfl

/-- Total discrete angular momentum
$\mathbf{J} = \sum_i \varrho_i V_i (\mathbf{x}_i \times \mathbf{v}_i)$ in 3D. -/
def angularMomentum (ϱ V : ι → ℝ) (x v : ι → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ i : ι, (ϱ i * V i) • cross3 (x i) (v i)

lemma angularMomentum_def (ϱ V : ι → ℝ) (x v : ι → EuclideanSpace ℝ (Fin 3)) :
    angularMomentum ϱ V x v = ∑ i : ι, (ϱ i * V i) • cross3 (x i) (v i) := by
  unfold angularMomentum; rfl

/-- Total internal torque balance in 3D dual-horizon bond-based peridynamics: whenever the
pairwise force density `f i j (x_ij) (X_ij)` is central (collinear with `x_ij = x_j - x_i`),
the total volume-weighted internal torque
$\sum_i V_i (\mathbf{x}_i \times \mathbf{F}^{\mathrm{int,DH}}_i)$
vanishes identically for arbitrary spatially varying horizons. -/
theorem sum_cross_dualHorizonInternalForce_eq_zero (X : ι → EuclideanSpace ℝ (Fin 3)) (V δ : ι → ℝ)
    {f : ι → ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (x : ι → EuclideanSpace ℝ (Fin 3))
    (hcentral : ∀ i j, ∃ φ : ℝ, f i j (defBond x i j) (refBond X i j) = φ • defBond x i j) :
    (∑ i : ι, V i • cross3 (x i) (dualHorizonInternalForce X V δ f x i)) = 0 := by
  simp only [dualHorizonInternalForce_def, map_sub, map_sum, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, LinearMap.map_smul, smul_smul]
  have hswap :
      (∑ i : ι, ∑ j ∈ dualHorizonFamily X δ i,
        (V i * V j) • cross3 (x i) (f j i (defBond x j i) (refBond X j i))) =
      ∑ i : ι, ∑ j ∈ horizonFamily X δ i,
        (V i * V j) • cross3 (x j) (f i j (defBond x i j) (refBond X i j)) := by
    have h := sum_dualHorizon_swap X δ
      (fun a b ↦ (V b * V a) • cross3 (x b) (f a b (defBond x a b) (refBond X a b)))
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    ring_nf
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨φ, hφ⟩ := hcentral i j
  rw [hφ, LinearMap.map_smul, LinearMap.map_smul, smul_smul, smul_smul,
    ← smul_sub (V i * V j * φ) (cross3 (x i) (defBond x i j)) (cross3 (x j) (defBond x i j)),
    defBond_def, cross3_sub_self_eq_zero, smul_zero]

end Momenta

section NonUniformBarWitness

/-- Concrete 8-point non-uniform 1D bar reference positions embedded along the first axis of
`EuclideanSpace ℝ (Fin 3)` (Figure 5(B)–(C) of `arXiv:2608.23121v2`):
coarse spacing `Δ₁ = 2` for indices `0, 1, 2` (`0, 2, 4`) and fine spacing `Δ₂ = 1` for
indices `3, 4, 5, 6, 7` (`5, 6, 7, 8, 9`). -/
def barRefPos (i : Fin 8) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![if i.1 < 3 then (2 : ℝ) * (i.1 : ℝ) else (i.1 : ℝ) + 2, 0, 0]

/-- Spatially varying horizon `δ = 2 Δx` on the 8-point non-uniform bar: `δ = 4` in the coarse
left region (`i < 3`) and `δ = 2` in the fine right region (`3 ≤ i`). -/
def barHorizon (i : Fin 8) : ℝ :=
  if i.1 < 3 then 4 else 2

private lemma norm_barRefPos_two_five : ‖refBond barRefPos 2 5‖ = 3 := by
  have hvec : refBond barRefPos 2 5 = WithLp.toLp 2 ![3, 0, 0] := by
    ext k
    fin_cases k
    · simp only [refBond_def, barRefPos, PiLp.sub_apply]
      norm_num
    · simp [refBond_def, barRefPos]
    · simp [refBond_def, barRefPos]
  rw [hvec, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

/-- In the non-uniform 8-point bar, point `5` (`X₆` in 1-based indexing) lies inside the primary
horizon family of point `2` (`X₃`), since `‖X₆ - X₃‖ = 3 ≤ δ₃ = 4`. -/
theorem barAsymmetric_mem : (5 : Fin 8) ∈ horizonFamily barRefPos barHorizon 2 := by
  rw [mem_horizonFamily_iff, norm_barRefPos_two_five]
  norm_num [barHorizon]

/-- Conversely, point `2` (`X₃`) does NOT lie in the primary horizon family of point `5` (`X₆`),
since `‖X₃ - X₆‖ = 3 > δ₆ = 2`. -/
theorem barAsymmetric_not_mem : (2 : Fin 8) ∉ horizonFamily barRefPos barHorizon 5 := by
  rw [mem_horizonFamily_iff, refBond_swap, norm_neg, norm_barRefPos_two_five]
  norm_num [barHorizon]

/-- Under dual-horizon bond-based peridynamics, point `2` (`X₃`) belongs to the dual-horizon
family $\mathscr{H}'_6$ of point `5` (`X₆`), restoring the reciprocal interaction. -/
theorem barAsymmetric_mem_dual : (2 : Fin 8) ∈ dualHorizonFamily barRefPos barHorizon 5 := by
  rw [mem_dualHorizonFamily_iff]
  exact barAsymmetric_mem

end NonUniformBarWitness

end Papers.arxiv_2608_23121
