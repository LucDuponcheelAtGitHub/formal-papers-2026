module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21870.BacklundTransform

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Special Isothermic Surfaces and the Discretization Principle

This module formalizes Sections 2.2 (`Discrete surfaces`) and 2.3 (`Main result`) of
Cho, Pember, and Rossman (`arXiv:2603.21870`):

1. **Discrete quad-domains and discrete isothermic surfaces (Section 2.2)**:
   - `IsElemQuad D m n`, `IsQuadDomain D`, `unitQuad`, and `natQuadGrid`.
   - `discreteConn B F edgeLabel q p t := Γ_{F_p}^{F_q}(1 - t / m_{pq})` and
     `DiscreteIsothermicSurface B D`.
2. **Discrete polynomial conserved quantities and special isothermic surfaces
   (Definitions 2.7–2.8)**:
   - `DiscretePolynomialConservedQuantity B D F edgeLabel d`, `HasDegreeDEdgeProperty`, and
     `IsDiscreteSpecialIsothermic B D F d`.
3. **Lemma 2.9, Bianchi propagation ([BS12, Theorem 3.6]), and
   Theorem 2.10**:
   - `backlundTransformWith_iff_degreeDEdgeProperty` and
     `backlundTransform_iff_degreeDEdgeProperty`.
   - `bianchiQuad_ortho_jk_lk` and `bianchiQuad_construct_p_k` ([BS12, Theorem 3.6]).
   - `DarbouxBianchiLattice`, `BacklundBoundaryData`, `BacklundLattice`, and
     `backlundLattice_discreteSpecialIsothermic` (Theorem 2.10).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

section DiscreteSurfaces

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Predicate asserting that the elementary quadrilateral `i = (m, n)`, `j = (m + 1, n)`,
`k = (m + 1, n + 1)`, `ℓ = (m, n + 1)` is contained in `D ⊆ ℤ²`. -/
def IsElemQuad (D : Set (ℤ × ℤ)) (m n : ℤ) : Prop :=
  (m, n) ∈ D ∧ (m + 1, n) ∈ D ∧ (m + 1, n + 1) ∈ D ∧ (m, n + 1) ∈ D

theorem isElemQuad_def (D : Set (ℤ × ℤ)) (m n : ℤ) :
    IsElemQuad D m n ↔
      (m, n) ∈ D ∧ (m + 1, n) ∈ D ∧ (m + 1, n + 1) ∈ D ∧ (m, n + 1) ∈ D := Iff.rfl

/-- A discrete domain `D ⊆ ℤ²` formed by the vertices of unit squares. -/
def IsQuadDomain (D : Set (ℤ × ℤ)) : Prop :=
  ∀ p ∈ D, ∃ m n : ℤ, IsElemQuad D m n ∧
    (p = (m, n) ∨ p = (m + 1, n) ∨ p = (m + 1, n + 1) ∨ p = (m, n + 1))

/-- Single unit square `{0, 1}² ⊆ ℤ²` for an elementary Bianchi quadrilateral `(ijkℓ)`. -/
def unitQuad : Set (ℤ × ℤ) := {(0, 0), (1, 0), (1, 1), (0, 1)}

/-- `unitQuad` is a quad domain. -/
theorem unitQuad_isQuadDomain : IsQuadDomain unitQuad := by
  intro p hp; refine ⟨0, 0, ?_, ?_⟩
  · simp [IsElemQuad, unitQuad]
  · simpa [unitQuad] using hp

/-- The nonnegative quadrant lattice `(ℤ⁺ ∪ {0})² ⊆ ℤ²` from Section 1 (`Figure 1`). -/
def natQuadGrid : Set (ℤ × ℤ) := {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2}

theorem mem_natQuadGrid (p : ℤ × ℤ) : p ∈ natQuadGrid ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := Iff.rfl

/-- `natQuadGrid` is a quad domain. -/
theorem natQuadGrid_isQuadDomain : IsQuadDomain natQuadGrid := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨x, y, ⟨⟨hx, hy⟩, ⟨by omega, hy⟩, ⟨by omega, by omega⟩, ⟨hx, by omega⟩⟩, Or.inl rfl⟩

/-- Discrete connection parallel transport `Γ(t)_{ji} := Γ_{F_i}^{F_j}(1 - t / m_{ij})` along a
directed edge from `p = i` to `q = j`. -/
@[expose] def discreteConn (B : LinearMap.BilinForm ℝ V)
    (F : ℤ × ℤ → Projectivization ℝ V) (edgeLabel : (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (q p : ℤ × ℤ) (t : ℝ) : V →ₗ[ℝ] V :=
  B.lorentzBoost (F p) (F q) (1 - t / edgeLabel p q)

theorem discreteConn_def (B : LinearMap.BilinForm ℝ V)
    (F : ℤ × ℤ → Projectivization ℝ V) (edgeLabel : (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (q p : ℤ × ℤ) (t : ℝ) :
    discreteConn B F edgeLabel q p t = B.lorentzBoost (F p) (F q) (1 - t / edgeLabel p q) := rfl

/-- **Discrete isothermic surface** `F : D² → ℙ(ℒ)` (Section 2.2): a null-line congruence on a
quad domain `D² ⊆ ℤ²` equipped with a real-valued non-vanishing symmetric edge labeling `m_{ij}`
equal on opposite edges of every elementary quadrilateral `(ijkℓ)` (`m_{ij} = m_{ℓk}` and
`m_{iℓ} = m_{jk}`), non-orthogonality of adjacent lines, and flatness
`Γ(t)_{kj} ∘ Γ(t)_{ji} = Γ(t)_{kℓ} ∘ Γ(t)_{ℓi}` for all `t`. -/
structure DiscreteIsothermicSurface (B : LinearMap.BilinForm ℝ V) (D : Set (ℤ × ℤ)) where
  /-- Discrete null-line congruence `F : D² → ℙ(ℒ)`. -/
  F : ℤ × ℤ → Projectivization ℝ V
  /-- Every vertex `F p` (`p ∈ D`) is a `B`-null line. -/
  null_line : ∀ p ∈ D, B.IsNullLine (F p)
  /-- Real-valued edge labeling `m_{ij}` on unoriented edges. -/
  edgeLabel : (ℤ × ℤ) → (ℤ × ℤ) → ℝ
  /-- Symmetry `m_{ij} = m_{ji}` (edge labeling depends on the unoriented edge). -/
  edgeLabel_symm : ∀ p q : ℤ × ℤ, edgeLabel p q = edgeLabel q p
  /-- Non-vanishing of horizontal edge labels `m_{ij} ≠ 0`. -/
  edgeLabel_ne_zero_horiz : ∀ m n : ℤ, IsElemQuad D m n → edgeLabel (m, n) (m + 1, n) ≠ 0
  /-- Non-vanishing of vertical edge labels `m_{iℓ} ≠ 0`. -/
  edgeLabel_ne_zero_vert : ∀ m n : ℤ, IsElemQuad D m n → edgeLabel (m, n) (m, n + 1) ≠ 0
  /-- Opposite horizontal edges carry equal labels (`m_{ij} = m_{ℓk}`). -/
  edgeLabel_quad_horiz : ∀ m n : ℤ, IsElemQuad D m n →
    edgeLabel (m, n) (m + 1, n) = edgeLabel (m, n + 1) (m + 1, n + 1)
  /-- Opposite vertical edges carry equal labels (`m_{iℓ} = m_{jk}`). -/
  edgeLabel_quad_vert : ∀ m n : ℤ, IsElemQuad D m n →
    edgeLabel (m, n) (m, n + 1) = edgeLabel (m + 1, n) (m + 1, n + 1)
  /-- Adjacent horizontal vertices are non-orthogonal (`(F_i, F_j) ≠ 0`, `(F_ℓ, F_k) ≠ 0`). -/
  adj_not_ortho_horiz : ∀ m n : ℤ, IsElemQuad D m n →
    B.NotOrthoLines (F (m, n)) (F (m + 1, n)) ∧
    B.NotOrthoLines (F (m, n + 1)) (F (m + 1, n + 1))
  /-- Adjacent vertical vertices are non-orthogonal (`(F_i, F_ℓ) ≠ 0`, `(F_j, F_k) ≠ 0`). -/
  adj_not_ortho_vert : ∀ m n : ℤ, IsElemQuad D m n →
    B.NotOrthoLines (F (m, n)) (F (m, n + 1)) ∧
    B.NotOrthoLines (F (m + 1, n)) (F (m + 1, n + 1))
  /-- Flatness `Γ(t)_{kj} ∘ Γ(t)_{ji} = Γ(t)_{kℓ} ∘ Γ(t)_{ℓi}` on every elementary quad. -/
  flat : ∀ m n : ℤ, IsElemQuad D m n →
    ∀ t : ℝ, t ≠ edgeLabel (m, n) (m + 1, n) → t ≠ edgeLabel (m, n) (m, n + 1) →
      discreteConn B F edgeLabel (m + 1, n + 1) (m + 1, n) t ∘ₗ
          discreteConn B F edgeLabel (m + 1, n) (m, n) t =
        discreteConn B F edgeLabel (m + 1, n + 1) (m, n + 1) t ∘ₗ
          discreteConn B F edgeLabel (m, n + 1) (m, n) t

/-- **Definition 2.7 (Discrete polynomial conserved quantity)**: a polynomial
`P(t)_p = ∑_{ι=0}^d t^ι P^{(ι)}_p` of degree at most `d` with pointwise nonzero coefficients
(`∃ ι, P^{(ι)}_p ≠ 0`) satisfying the **degree `d` edge property** `Γ(t)_{ji} P(t)_i = P(t)_j`
(Equation `(2.2)`, `discPrinciple-new.tex:453`) on every horizontal and vertical edge of `D²`. -/
structure DiscretePolynomialConservedQuantity (B : LinearMap.BilinForm ℝ V)
    (D : Set (ℤ × ℤ)) (F : ℤ × ℤ → Projectivization ℝ V)
    (edgeLabel : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (d : ℕ) where
  /-- Polynomial coefficients `P^{(0)}, …, P^{(d)} : D² → V`. -/
  coeff : Fin (d + 1) → (ℤ × ℤ) → V
  /-- Pointwise non-vanishing of the polynomial `P(t)_p` for all `p ∈ D`. -/
  nonzero : ∀ p ∈ D, ∃ ι : Fin (d + 1), coeff ι p ≠ 0
  /-- Degree `d` edge property on horizontal edges `(ij)` and `(ℓk)`. -/
  edge_horiz : ∀ m n : ℤ, IsElemQuad D m n →
    ∀ t : ℝ, t ≠ edgeLabel (m, n) (m + 1, n) →
      discreteConn B F edgeLabel (m + 1, n) (m, n) t
          (∑ ι : Fin (d + 1), (t ^ ι.1) • coeff ι (m, n)) =
        ∑ ι : Fin (d + 1), (t ^ ι.1) • coeff ι (m + 1, n) ∧
      discreteConn B F edgeLabel (m + 1, n + 1) (m, n + 1) t
          (∑ ι : Fin (d + 1), (t ^ ι.1) • coeff ι (m, n + 1)) =
        ∑ ι : Fin (d + 1), (t ^ ι.1) • coeff ι (m + 1, n + 1)
  /-- Degree `d` edge property on vertical edges `(iℓ)` and `(jk)`. -/
  edge_vert : ∀ m n : ℤ, IsElemQuad D m n →
    ∀ t : ℝ, t ≠ edgeLabel (m, n) (m, n + 1) →
      discreteConn B F edgeLabel (m, n + 1) (m, n) t
          (∑ ι : Fin (d + 1), (t ^ ι.1) • coeff ι (m, n)) =
        ∑ ι : Fin (d + 1), (t ^ ι.1) • coeff ι (m, n + 1) ∧
      discreteConn B F edgeLabel (m + 1, n + 1) (m + 1, n) t
          (∑ ι : Fin (d + 1), (t ^ ι.1) • coeff ι (m + 1, n)) =
        ∑ ι : Fin (d + 1), (t ^ ι.1) • coeff ι (m + 1, n + 1)

/-- Evaluation `P(t)_p = ∑_{ι=0}^d t^ι P^{(ι)}_p` of a discrete polynomial conserved quantity. -/
@[expose] def DiscretePolynomialConservedQuantity.eval {B : LinearMap.BilinForm ℝ V}
    {D : Set (ℤ × ℤ)} {F : ℤ × ℤ → Projectivization ℝ V}
    {edgeLabel : (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {d : ℕ}
    (P : DiscretePolynomialConservedQuantity B D F edgeLabel d) (t : ℝ) (p : ℤ × ℤ) : V :=
  ∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι p

theorem DiscretePolynomialConservedQuantity.eval_apply {B : LinearMap.BilinForm ℝ V}
    {D : Set (ℤ × ℤ)} {F : ℤ × ℤ → Projectivization ℝ V}
    {edgeLabel : (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {d : ℕ}
    (P : DiscretePolynomialConservedQuantity B D F edgeLabel d) (t : ℝ) (p : ℤ × ℤ) :
    P.eval t p = ∑ ι : Fin (d + 1), (t ^ ι.1) • P.coeff ι p := rfl

/-- **Definition 2.8 (Discrete special isothermic surface of type `d`)**: a discrete isothermic
surface admitting a discrete polynomial conserved quantity of degree at most `d`. -/
def IsDiscreteSpecialIsothermic (B : LinearMap.BilinForm ℝ V)
    (D : Set (ℤ × ℤ)) (F : DiscreteIsothermicSurface B D) (d : ℕ) : Prop :=
  Nonempty (DiscretePolynomialConservedQuantity B D F.F F.edgeLabel d)

theorem isDiscreteSpecialIsothermic_def (B : LinearMap.BilinForm ℝ V)
    (D : Set (ℤ × ℤ)) (F : DiscreteIsothermicSurface B D) (d : ℕ) :
    IsDiscreteSpecialIsothermic B D F d ↔
      Nonempty (DiscretePolynomialConservedQuantity B D F.F F.edgeLabel d) := by rfl

/-- **Degree `d` edge property** (Equation `(2.2)`, `discPrinciple-new.tex:453`) on a single edge
`(ij)` with label `m_ij ≠ 0` between non-orthogonal null lines `L_i, L_j`: both `P_i(t)` and
`P_j(t)` are pointwise nonzero polynomials of degree at most `d` satisfying
`Γ_{L_i}^{L_j}(1 - t / m_ij) P_i(t) = P_j(t)` for all `t ≠ m_ij`. -/
def HasDegreeDEdgeProperty (B : LinearMap.BilinForm ℝ V)
    (L_i L_j : Projectivization ℝ V) (m_ij : ℝ) (d : ℕ)
    (P_i P_j : Fin (d + 1) → V) : Prop :=
  m_ij ≠ 0 ∧ B.NotOrthoLines L_i L_j ∧
  (∃ ι : Fin (d + 1), P_i ι ≠ 0) ∧ (∃ ι : Fin (d + 1), P_j ι ≠ 0) ∧
  ∀ (t : ℝ), t ≠ m_ij →
    B.lorentzBoost L_i L_j (1 - t / m_ij) (∑ ι : Fin (d + 1), (t ^ ι.1) • P_i ι) =
      ∑ ι : Fin (d + 1), (t ^ ι.1) • P_j ι

end DiscreteSurfaces

section MainResults

variable {E H M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Lemma 2.9 (`discPrinciple-new.tex:468-470`, witnessed form)**: for a Darboux pair
`(S, SHat)` with parameter `μ` and a pointwise nonzero degree-`d` polynomial conserved quantity
`p` of `S`, `IsBacklundTransformWith hB S SHat μ p` holds if and only if there exists a degree-`d`
polynomial conserved quantity `pHat` of `SHat` satisfying the degree-`d` edge property between
`S.f x` and `SHat.f x` at every point `x ∈ M`. -/
theorem backlundTransformWith_iff_degreeDEdgeProperty {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ}
    (hD : IsDarbouxPair hB S SHat μ) {d : ℕ}
    (p : PolynomialConservedQuantity I M S.eta d)
    (hp_nz : ∀ x : M, ∃ ι : Fin (d + 1), p.coeff ι x ≠ 0) :
    IsBacklundTransformWith hB S SHat μ p ↔
      ∃ pHat : PolynomialConservedQuantity I M SHat.eta d,
        ∀ x : M, HasDegreeDEdgeProperty B (S.f x) (SHat.f x) μ d
          (fun ι ↦ p.coeff ι x) (fun ι ↦ pHat.coeff ι x) := by
  constructor
  · rintro ⟨_, _, hortho⟩
    refine ⟨backlundPoly hB hD p hortho, fun x ↦ ⟨hD.μ_ne_zero, hD.not_ortho x, hp_nz x,
      backlundPoly_nonzero hB hD p hortho x (hp_nz x), fun t ht ↦ ?_⟩⟩
    simpa [PolynomialConservedQuantity.eval_apply] using
      (backlundPoly_eval_eq_pHatRaw hB hD p hortho t ht x).symm
  · rintro ⟨pHat, hedge⟩
    refine ⟨hD, hp_nz, fun x ↦ backlundTransform_ortho_of_poly S SHat hD.μ_ne_zero hD.not_ortho p x
      (fun ι ↦ pHat.coeff ι x) fun t ht ↦ ?_⟩
    simpa [pHatRaw_apply, PolynomialConservedQuantity.eval_apply] using (hedge x).2.2.2.2 t ht

omit [FiniteDimensional ℝ V] in
/-- **Lemma 2.9 (`discPrinciple-new.tex:468-470`, paired form)**: a Darboux transform `SHat` of a
smooth special isothermic surface `S` of type `d` with spectral parameter `μ` (carrying pointwise
nonzero polynomial conserved quantities `p` of `S` and `pHat` of `SHat`) satisfies the Bäcklund
orthogonality and transport relations if and only if it satisfies the degree-`d` edge property
between `S.f x` and `SHat.f x` for all `x ∈ M`. -/
theorem backlundTransform_iff_degreeDEdgeProperty {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ}
    (hD : IsDarbouxPair hB S SHat μ) {d : ℕ}
    (p : PolynomialConservedQuantity I M S.eta d)
    (pHat : PolynomialConservedQuantity I M SHat.eta d)
    (hp_nz : ∀ x : M, ∃ ι : Fin (d + 1), p.coeff ι x ≠ 0)
    (hpHat_nz : ∀ x : M, ∃ ι : Fin (d + 1), pHat.coeff ι x ≠ 0) :
    ((∀ x : M, B (p.eval μ x) (SHat.f x).rep = 0) ∧
      ∀ (t : ℝ), t ≠ μ → ∀ (x : M),
        pHat.eval t x = B.lorentzBoost (S.f x) (SHat.f x) (1 - t / μ) (p.eval t x)) ↔
    ∀ x : M, HasDegreeDEdgeProperty B (S.f x) (SHat.f x) μ d
      (fun ι ↦ p.coeff ι x) (fun ι ↦ pHat.coeff ι x) := by
  constructor
  · rintro ⟨_, htrans⟩ x
    refine ⟨hD.μ_ne_zero, hD.not_ortho x, hp_nz x, hpHat_nz x, fun t ht ↦ ?_⟩
    simpa [PolynomialConservedQuantity.eval_apply] using (htrans t ht x).symm
  · intro hedge
    refine ⟨fun x ↦ backlundTransform_ortho_of_poly S SHat hD.μ_ne_zero hD.not_ortho p x
      (fun ι ↦ pHat.coeff ι x) (fun t ht ↦ ?_), fun t ht x ↦ ?_⟩
    · simpa [pHatRaw_apply, PolynomialConservedQuantity.eval_apply] using (hedge x).2.2.2.2 t ht
    · simpa [PolynomialConservedQuantity.eval_apply] using ((hedge x).2.2.2.2 t ht).symm

/-- **Lemma 2.9 (`discPrinciple-new.tex:468-470`, existential form)**: for a Darboux pair
`(S, SHat)` with parameter `μ`, `IsBacklundTransform hB S SHat μ d` holds if and only if `S` and
`SHat` admit degree-`d` polynomial conserved quantities `p, pHat` satisfying the degree-`d` edge
property pointwise on `M`. -/
theorem isBacklundTransform_iff_exists_degreeDEdgeProperty
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ}
    (hD : IsDarbouxPair hB S SHat μ) (d : ℕ) :
    IsBacklundTransform hB S SHat μ d ↔
      ∃ (p : PolynomialConservedQuantity I M S.eta d)
        (pHat : PolynomialConservedQuantity I M SHat.eta d),
        ∀ x : M, HasDegreeDEdgeProperty B (S.f x) (SHat.f x) μ d
          (fun ι ↦ p.coeff ι x) (fun ι ↦ pHat.coeff ι x) := by
  constructor
  · rintro ⟨p, hBck⟩
    obtain ⟨pHat, hedge⟩ := (backlundTransformWith_iff_degreeDEdgeProperty hB hD p hBck.2.1).mp hBck
    exact ⟨p, pHat, hedge⟩
  · rintro ⟨p, pHat, hedge⟩
    exact ⟨p, (backlundTransformWith_iff_degreeDEdgeProperty hB hD p
      (fun x ↦ (hedge x).2.2.1)).mpr ⟨pHat, hedge⟩⟩

/-- An elementary Bianchi quadrilateral `(S_i, S_j, S_l, S_k)` of Darboux transforms with
distinct horizontal and vertical spectral parameters `m_ij ≠ m_il` satisfying Bianchi
permutability. -/
structure IsDarbouxBianchiQuad {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (S_i S_j S_l S_k : SmoothIsothermicSurface B I M) (m_ij m_il : ℝ) : Prop where
  /-- Distinct spectral parameters `m_{ij} ≠ m_{iℓ}`. -/
  m_ne : m_ij ≠ m_il
  /-- Horizontal Darboux pair `(S_i, S_j)` with parameter `m_ij`. -/
  darboux_ij : IsDarbouxPair hB S_i S_j m_ij
  /-- Vertical Darboux pair `(S_i, S_l)` with parameter `m_il`. -/
  darboux_il : IsDarbouxPair hB S_i S_l m_il
  /-- Opposite horizontal Darboux pair `(S_l, S_k)` with parameter `m_ij`. -/
  darboux_lk : IsDarbouxPair hB S_l S_k m_ij
  /-- Opposite vertical Darboux pair `(S_j, S_k)` with parameter `m_il`. -/
  darboux_jk : IsDarbouxPair hB S_j S_k m_il
  /-- Non-orthogonality of the two intermediate transforms `S_j` and `S_l`. -/
  not_ortho_jl : ∀ x : M, B.NotOrthoLines (S_j.f x) (S_l.f x)
  /-- Bianchi permutability construction: `S_k` is the image of `S_l` under
  `Γ_{S_i}^{S_j}(1 - m_il / m_ij)`. -/
  perm_k : ∀ x : M,
    B.lorentzBoost (S_i.f x) (S_j.f x) (1 - m_il / m_ij) (S_l.f x).rep ∈ (S_k.f x).submodule

private theorem eq_mapLine_of_mem_submodule {W : Type*} [AddCommGroup W] [Module ℝ W]
    {T : W →ₗ[ℝ] W} {L L' : Projectivization ℝ W} {hT : T L.rep ≠ 0}
    (hmem : T L.rep ∈ L'.submodule) :
    L' = LinearMap.BilinForm.mapLine T L hT := by
  rw [LinearMap.BilinForm.mapLine_eq_mk (rep_mem_line L) hT, ← Projectivization.mk_rep L']
  symm
  rw [Projectivization.mk_eq_mk_iff]
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨a, ha⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact hT (by simpa using ha.symm)
  exact ⟨Units.mk0 a ha0, ha⟩

omit [FiniteDimensional ℝ V] in
/-- Bianchi permutability holonomy closure
`Γ_{f_j}^{f_k}(1 - t / m_il) ∘ Γ_{f_i}^{f_j}(1 - t / m_ij) =
 Γ_{f_l}^{f_k}(1 - t / m_ij) ∘ Γ_{f_i}^{f_l}(1 - t / m_il)` derived from the geometric
Bianchi permutability construction. -/
theorem IsDarbouxBianchiQuad.bianchi_flat {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {S_i S_j S_l S_k : SmoothIsothermicSurface B I M} {m_ij m_il : ℝ}
    (hq : IsDarbouxBianchiQuad hB S_i S_j S_l S_k m_ij m_il)
    (x : M) (t : ℝ) (ht_ij : t ≠ m_ij) (ht_il : t ≠ m_il) :
    B.lorentzBoost (S_j.f x) (S_k.f x) (1 - t / m_il) ∘ₗ
        B.lorentzBoost (S_i.f x) (S_j.f x) (1 - t / m_ij) =
      B.lorentzBoost (S_l.f x) (S_k.f x) (1 - t / m_ij) ∘ₗ
        B.lorentzBoost (S_i.f x) (S_l.f x) (1 - t / m_il) := by
  have hhol := B.bianchiFourPoint_holonomy hB (S_i.null_line x) (S_j.null_line x)
    (S_l.null_line x) (hq.darboux_ij.not_ortho x) (hq.darboux_il.not_ortho x)
    (hq.not_ortho_jl x) hq.darboux_ij.μ_ne_zero hq.darboux_il.μ_ne_zero hq.m_ne
  dsimp only at hhol
  rw [eq_mapLine_of_mem_submodule (hq.perm_k x)]
  exact hhol.2.2.2.2.2 t ht_ij ht_il

omit [FiniteDimensional ℝ V] in
/-- Symmetry of the Bianchi permutability construction: `S_k` is also the image of `S_j`
under `Γ_{S_i}^{S_l}(1 - m_ij / m_il)`. -/
theorem IsDarbouxBianchiQuad.perm_k_symm {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {S_i S_j S_l S_k : SmoothIsothermicSurface B I M} {m_ij m_il : ℝ}
    (hq : IsDarbouxBianchiQuad hB S_i S_j S_l S_k m_ij m_il) (x : M) :
    B.lorentzBoost (S_i.f x) (S_l.f x) (1 - m_ij / m_il) (S_j.f x).rep ∈
      (S_k.f x).submodule := by
  have hhol := B.bianchiFourPoint_holonomy hB (S_i.null_line x) (S_j.null_line x)
    (S_l.null_line x) (hq.darboux_ij.not_ortho x) (hq.darboux_il.not_ortho x)
    (hq.not_ortho_jl x) hq.darboux_ij.μ_ne_zero hq.darboux_il.μ_ne_zero hq.m_ne
  dsimp only at hhol
  rcases hhol.2.2.2.2.1 with ⟨hT₂₁, hsymm⟩
  have hSk : S_k.f x = LinearMap.BilinForm.mapLine
      (B.lorentzBoost (S_i.f x) (S_l.f x) (1 - m_ij / m_il)) (S_j.f x) hT₂₁ :=
    (eq_mapLine_of_mem_submodule (hq.perm_k x)).trans hsymm
  rw [LinearMap.BilinForm.mapLine_eq_mk (rep_mem_line (S_j.f x)) hT₂₁,
    ← Projectivization.mk_rep (S_k.f x)] at hSk
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ hT₂₁ (S_k.f x).rep_ne_zero).mp hSk.symm
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton]
  exact ⟨(a : ℝ), ha⟩

omit [FiniteDimensional ℝ V] in
private theorem eq_zero_of_isElemQuad_unitQuad {m n : ℤ} (h : IsElemQuad unitQuad m n) :
    m = 0 ∧ n = 0 := by
  rcases h with ⟨h00, _, h11, _⟩
  simp only [unitQuad, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h00 h11
  omega

omit [FiniteDimensional ℝ V] in
/-- Sampled discrete isothermic surface on `unitQuad` obtained by evaluating an elementary
Darboux Bianchi quadrilateral `(S_i, S_j, S_l, S_k)` at a point `x ∈ M`. -/
@[expose] def IsDarbouxBianchiQuad.sampleSurface {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {S_i S_j S_l S_k : SmoothIsothermicSurface B I M} {m_ij m_il : ℝ}
    (hq : IsDarbouxBianchiQuad hB S_i S_j S_l S_k m_ij m_il) (x : M) :
    DiscreteIsothermicSurface B unitQuad where
  F q := if q = (0, 0) then S_i.f x else if q = (1, 0) then S_j.f x
    else if q = (0, 1) then S_l.f x else S_k.f x
  null_line q hmem := by
    simp only [unitQuad, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      simp [S_i.null_line x, S_j.null_line x, S_k.null_line x, S_l.null_line x]
  edgeLabel q r := if q.2 = r.2 then m_ij else m_il
  edgeLabel_symm q r := by simp only [eq_comm]
  edgeLabel_ne_zero_horiz m n hmn := by
    obtain ⟨rfl, rfl⟩ := eq_zero_of_isElemQuad_unitQuad hmn; simpa using hq.darboux_ij.μ_ne_zero
  edgeLabel_ne_zero_vert m n hmn := by
    obtain ⟨rfl, rfl⟩ := eq_zero_of_isElemQuad_unitQuad hmn; simpa using hq.darboux_il.μ_ne_zero
  edgeLabel_quad_horiz m n hmn := by obtain ⟨rfl, rfl⟩ := eq_zero_of_isElemQuad_unitQuad hmn; simp
  edgeLabel_quad_vert m n hmn := by obtain ⟨rfl, rfl⟩ := eq_zero_of_isElemQuad_unitQuad hmn; simp
  adj_not_ortho_horiz m n hmn := by
    obtain ⟨rfl, rfl⟩ := eq_zero_of_isElemQuad_unitQuad hmn
    simpa using ⟨hq.darboux_ij.not_ortho x, hq.darboux_lk.not_ortho x⟩
  adj_not_ortho_vert m n hmn := by
    obtain ⟨rfl, rfl⟩ := eq_zero_of_isElemQuad_unitQuad hmn
    simpa using ⟨hq.darboux_il.not_ortho x, hq.darboux_jk.not_ortho x⟩
  flat m n hmn t ht_ij ht_il := by
    obtain ⟨rfl, rfl⟩ := eq_zero_of_isElemQuad_unitQuad hmn
    simp only [discreteConn, ↓reduceIte, zero_add] at ht_ij ht_il ⊢
    exact hq.bianchi_flat x t ht_ij ht_il

private noncomputable def finPoly {d : ℕ} (g : Fin (d + 1) → ℝ) : Polynomial ℝ :=
  ∑ ι : Fin (d + 1), Polynomial.C (g ι) * Polynomial.X ^ ι.1

private theorem finPoly_eval {d : ℕ} (g : Fin (d + 1) → ℝ) (t : ℝ) :
    (finPoly g).eval t = ∑ ι : Fin (d + 1), t ^ ι.1 * g ι := by
  simp only [finPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

omit [FiniteDimensional ℝ V] in
private theorem bianchiQuad_ortho_aux {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S_i S_j S_l S_k : SmoothIsothermicSurface B I M} {m_ij m_il : ℝ}
    (hq : IsDarbouxBianchiQuad hB S_i S_j S_l S_k m_ij m_il) {d : ℕ}
    (p_i : PolynomialConservedQuantity I M S_i.eta d)
    (p_j : PolynomialConservedQuantity I M S_j.eta d)
    (p_l : PolynomialConservedQuantity I M S_l.eta d)
    (htrans_ij : ∀ (t : ℝ), t ≠ m_ij → ∀ (x : M),
      p_j.eval t x = B.lorentzBoost (S_i.f x) (S_j.f x) (1 - t / m_ij) (p_i.eval t x))
    (htrans_il : ∀ (t : ℝ), t ≠ m_il → ∀ (x : M),
      p_l.eval t x = B.lorentzBoost (S_i.f x) (S_l.f x) (1 - t / m_il) (p_i.eval t x))
    (x : M) : B (p_j.eval m_il x) (S_k.f x).rep = 0 := by
  have hm_ij := hq.darboux_ij.μ_ne_zero; have hm_il := hq.darboux_il.μ_ne_zero
  set u_j := (S_j.f x).rep; set u_l := (S_l.f x).rep; set u_k := (S_k.f x).rep
  have hj_mem := rep_mem_line (S_j.f x); have hl_mem := rep_mem_line (S_l.f x)
  have hk_mem := rep_mem_line (S_k.f x)
  have hj0 := (S_j.f x).rep_ne_zero; have hl0 := (S_l.f x).rep_ne_zero
  have hk0 := (S_k.f x).rep_ne_zero
  set den_jk := B u_j u_k; set den_lk := B u_l u_k
  have hden_jk : den_jk ≠ 0 :=
    (B.notOrthoLines_iff_of_mem hj_mem hj0 hk_mem hk0).mp (hq.darboux_jk.not_ortho x)
  have hden_lk : den_lk ≠ 0 :=
    (B.notOrthoLines_iff_of_mem hl_mem hl0 hk_mem hk0).mp (hq.darboux_lk.not_ortho x)
  have hcleared : ∀ t : ℝ, t ≠ m_ij → t ≠ m_il →
      ((1 - t / m_il) * (1 - t / m_ij)) • p_j.eval t x +
        ((1 - t / m_ij) * (t / m_il) * (B (p_j.eval t x) u_k / den_jk)) • u_j -
        ((1 - t / m_il) * (1 - t / m_ij) * (t / m_il) * (B (p_j.eval t x) u_j / den_jk)) • u_k =
      ((1 - t / m_il) * (1 - t / m_ij)) • p_l.eval t x +
        ((1 - t / m_il) * (t / m_ij) * (B (p_l.eval t x) u_k / den_lk)) • u_l -
        ((1 - t / m_il) * (1 - t / m_ij) * (t / m_ij) *
          (B (p_l.eval t x) u_l / den_lk)) • u_k := fun t ht_ij ht_il ↦ by
    have h1_ij : 1 - t / m_ij ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ ht_ij ((div_eq_one_iff_eq hm_ij).mp h.symm)
    have h1_il : 1 - t / m_il ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ ht_il ((div_eq_one_iff_eq hm_il).mp h.symm)
    have hcomm : B.lorentzBoost (S_j.f x) (S_k.f x) (1 - t / m_il) (p_j.eval t x) =
        B.lorentzBoost (S_l.f x) (S_k.f x) (1 - t / m_ij) (p_l.eval t x) := by
      rw [htrans_ij t ht_ij x, htrans_il t ht_il x]
      exact LinearMap.congr_fun (hq.bianchi_flat x t ht_ij ht_il) (p_i.eval t x)
    have hboost := congrArg (((1 - t / m_il) * (1 - t / m_ij)) • ·) hcomm
    rw [B.lorentzBoost_apply_of_reps hj_mem hj0 hk_mem hk0 (1 - t / m_il) (p_j.eval t x),
      B.lorentzBoost_apply_of_reps hl_mem hl0 hk_mem hk0 (1 - t / m_ij) (p_l.eval t x)] at hboost
    simp only [smul_add, ← smul_assoc, smul_eq_mul] at hboost
    have hL1 : ((1 - t / m_il) * (1 - t / m_ij)) * (((1 - t / m_il)⁻¹ - 1) *
        (B (p_j.eval t x) u_k / den_jk)) =
        (1 - t / m_ij) * (t / m_il) * (B (p_j.eval t x) u_k / den_jk) := by
      field_simp [hm_il, h1_il, hden_jk]; ring
    have hR1 : ((1 - t / m_il) * (1 - t / m_ij)) * (((1 - t / m_ij)⁻¹ - 1) *
        (B (p_l.eval t x) u_k / den_lk)) =
        (1 - t / m_il) * (t / m_ij) * (B (p_l.eval t x) u_k / den_lk) := by
      field_simp [hm_ij, h1_ij, hden_lk]; ring
    rw [hL1, hR1] at hboost; convert hboost using 1 <;> module
  have hvec : ((1 - m_il / m_ij) * (B (p_j.eval m_il x) u_k / den_jk)) • u_j = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ]; intro φ
    let lin (c : ℝ) : Polynomial ℝ := Polynomial.C 1 - Polynomial.C c⁻¹ * Polynomial.X
    let tlin (c : ℝ) : Polynomial ℝ := Polynomial.C c⁻¹ * Polynomial.X
    let LHS : Polynomial ℝ := lin m_il * lin m_ij * finPoly (fun ι ↦ φ (p_j.coeff ι x)) +
      Polynomial.C (φ u_j) *
        (lin m_ij * tlin m_il * finPoly (fun ι ↦ B (p_j.coeff ι x) u_k / den_jk)) -
      Polynomial.C (φ u_k) *
        (lin m_il * lin m_ij * tlin m_il * finPoly (fun ι ↦ B (p_j.coeff ι x) u_j / den_jk))
    let RHS : Polynomial ℝ := lin m_il * lin m_ij * finPoly (fun ι ↦ φ (p_l.coeff ι x)) +
      Polynomial.C (φ u_l) *
        (lin m_il * tlin m_ij * finPoly (fun ι ↦ B (p_l.coeff ι x) u_k / den_lk)) -
      Polynomial.C (φ u_k) *
        (lin m_il * lin m_ij * tlin m_ij * finPoly (fun ι ↦ B (p_l.coeff ι x) u_l / den_lk))
    have hlin (c t : ℝ) : (lin c).eval t = 1 - t / c := by simp [lin, div_eq_mul_inv]; ring
    have htlin (c t : ℝ) : (tlin c).eval t = t / c := by simp [tlin, div_eq_mul_inv]; ring
    have hB_eval {S' : SmoothIsothermicSurface B I M}
        (p' : PolynomialConservedQuantity I M S'.eta d) (w : V) (den t : ℝ) :
        ∑ ι : Fin (d + 1), t ^ ι.1 * (B (p'.coeff ι x) w / den) = B (p'.eval t x) w / den := by
      simp only [PolynomialConservedQuantity.eval_apply, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    have hφ_eval {S' : SmoothIsothermicSurface B I M}
        (p' : PolynomialConservedQuantity I M S'.eta d) (t : ℝ) :
        ∑ ι : Fin (d + 1), t ^ ι.1 * φ (p'.coeff ι x) = φ (p'.eval t x) := by
      simp only [PolynomialConservedQuantity.eval_apply, map_sum, map_smul, smul_eq_mul]
    have hat := real_poly_eval_eq_of_ne_two LHS RHS (fun t ht1 ht2 ↦ by
      have hφ := congrArg φ (hcleared t ht1 ht2)
      simp only [map_sub, map_add, map_smul, smul_eq_mul] at hφ
      simp only [LHS, RHS, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, hlin, htlin, finPoly_eval, hB_eval, hφ_eval]
      linarith) m_il
    simp only [LHS, RHS, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, hlin, htlin, finPoly_eval, hB_eval, hφ_eval, div_self hm_il] at hat
    simpa [map_smul, smul_eq_mul] using
      (by linarith : ((1 - m_il / m_ij) * (B (p_j.eval m_il x) u_k / den_jk)) * φ u_j = 0)
  rcases smul_eq_zero.mp hvec with hsc | hu0
  · have h1m : 1 - m_il / m_ij ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hq.m_ne ((div_eq_one_iff_eq hm_ij).mp h.symm).symm
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hsc).resolve_left h1m)).resolve_right hden_jk
  · exact (hj0 hu0).elim

omit [FiniteDimensional ℝ V] in
/-- **Pole-cancellation orthogonality in Bianchi quadrilaterals ([BS12, Theorem 3.6])**:
given an elementary Darboux Bianchi quadrilateral `(S_i, S_j, S_l, S_k)` with `m_{ij} ≠ m_{iℓ}`
and conserved quantities `(p_i, p_j, p_l)` satisfying the transport equations on `(ij)` and `(iℓ)`,
the opposite edges `(jk)` and `(ℓk)` satisfy `p_j(m_{iℓ}) ⊥ f_k` and `p_l(m_{ij}) ⊥ f_k`. -/
theorem bianchiQuad_ortho_jk_lk {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S_i S_j S_l S_k : SmoothIsothermicSurface B I M} {m_ij m_il : ℝ}
    (hq : IsDarbouxBianchiQuad hB S_i S_j S_l S_k m_ij m_il) {d : ℕ}
    (p_i : PolynomialConservedQuantity I M S_i.eta d)
    (p_j : PolynomialConservedQuantity I M S_j.eta d)
    (p_l : PolynomialConservedQuantity I M S_l.eta d)
    (htrans_ij : ∀ (t : ℝ), t ≠ m_ij → ∀ (x : M),
      p_j.eval t x = B.lorentzBoost (S_i.f x) (S_j.f x) (1 - t / m_ij) (p_i.eval t x))
    (htrans_il : ∀ (t : ℝ), t ≠ m_il → ∀ (x : M),
      p_l.eval t x = B.lorentzBoost (S_i.f x) (S_l.f x) (1 - t / m_il) (p_i.eval t x)) :
    (∀ x : M, B (p_j.eval m_il x) (S_k.f x).rep = 0) ∧
      (∀ x : M, B (p_l.eval m_ij x) (S_k.f x).rep = 0) :=
  ⟨fun x ↦ bianchiQuad_ortho_aux hB hq p_i p_j p_l htrans_ij htrans_il x,
   fun x ↦ bianchiQuad_ortho_aux hB
     { m_ne := hq.m_ne.symm, darboux_ij := hq.darboux_il, darboux_il := hq.darboux_ij,
       darboux_lk := hq.darboux_jk, darboux_jk := hq.darboux_lk,
       not_ortho_jl := fun y ↦ (hq.not_ortho_jl y).symm hB,
       perm_k := hq.perm_k_symm }
     p_i p_l p_j htrans_il htrans_ij x⟩

omit [FiniteDimensional ℝ V] in
private theorem nonzero_of_backlund_trans {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S SHat : SmoothIsothermicSurface B I M} {μ : ℝ} (hD : IsDarbouxPair hB S SHat μ)
    {d : ℕ} (p : PolynomialConservedQuantity I M S.eta d)
    (pHat : PolynomialConservedQuantity I M SHat.eta d)
    (htrans : ∀ (t : ℝ), t ≠ μ → ∀ (x : M),
      pHat.eval t x = B.lorentzBoost (S.f x) (SHat.f x) (1 - t / μ) (p.eval t x))
    (hp_nz : ∀ x : M, ∃ ι : Fin (d + 1), p.coeff ι x ≠ 0) :
    ∀ x : M, ∃ ι : Fin (d + 1), pHat.coeff ι x ≠ 0 := by
  intro x; by_contra hzero; push Not at hzero
  have hp0 : (fun ι : Fin (d + 1) ↦ p.coeff ι x) = fun _ ↦ 0 :=
    fin_poly_eq_of_ne (fun ι ↦ p.coeff ι x) (fun _ ↦ 0) (μ := μ) fun t ht ↦ by
      have hlam : 1 - t / μ ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq hD.μ_ne_zero).mp h.symm)
      let G := lorentzBoostEquiv B hB (S.null_line x) (SHat.null_line x)
        (hD.not_ortho x) (1 - t / μ) hlam
      have hGt : G (p.eval t x) = 0 := by
        change B.lorentzBoost (S.f x) (SHat.f x) (1 - t / μ) (p.eval t x) = 0
        rw [← htrans t ht x, PolynomialConservedQuantity.eval_apply]; simp [hzero]
      simpa [PolynomialConservedQuantity.eval_apply] using G.injective (hGt.trans (map_zero G).symm)
  rcases hp_nz x with ⟨ι, hι⟩; exact hι (congrFun hp0 ι)

/-- Constructed degree-`d` polynomial conserved quantity `p_k` on the fourth vertex `S_k` of an
elementary Darboux Bianchi quadrilateral ([BS12, Theorem 3.6]). -/
def bianchiQuadPoly {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S_i S_j S_l S_k : SmoothIsothermicSurface B I M} {m_ij m_il : ℝ}
    (hq : IsDarbouxBianchiQuad hB S_i S_j S_l S_k m_ij m_il) {d : ℕ}
    (p_i : PolynomialConservedQuantity I M S_i.eta d)
    (p_j : PolynomialConservedQuantity I M S_j.eta d)
    (p_l : PolynomialConservedQuantity I M S_l.eta d)
    (htrans_ij : ∀ (t : ℝ), t ≠ m_ij → ∀ (x : M),
      p_j.eval t x = B.lorentzBoost (S_i.f x) (S_j.f x) (1 - t / m_ij) (p_i.eval t x))
    (htrans_il : ∀ (t : ℝ), t ≠ m_il → ∀ (x : M),
      p_l.eval t x = B.lorentzBoost (S_i.f x) (S_l.f x) (1 - t / m_il) (p_i.eval t x)) :
    PolynomialConservedQuantity I M S_k.eta d :=
  backlundPoly hB hq.darboux_jk p_j
    (bianchiQuad_ortho_jk_lk hB hq p_i p_j p_l htrans_ij htrans_il).1

private theorem bianchiQuadPoly_spec {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S_i S_j S_l S_k : SmoothIsothermicSurface B I M} {m_ij m_il : ℝ}
    (hq : IsDarbouxBianchiQuad hB S_i S_j S_l S_k m_ij m_il) {d : ℕ}
    (p_i : PolynomialConservedQuantity I M S_i.eta d)
    (p_j : PolynomialConservedQuantity I M S_j.eta d)
    (p_l : PolynomialConservedQuantity I M S_l.eta d)
    (htrans_ij : ∀ (t : ℝ), t ≠ m_ij → ∀ (x : M),
      p_j.eval t x = B.lorentzBoost (S_i.f x) (S_j.f x) (1 - t / m_ij) (p_i.eval t x))
    (htrans_il : ∀ (t : ℝ), t ≠ m_il → ∀ (x : M),
      p_l.eval t x = B.lorentzBoost (S_i.f x) (S_l.f x) (1 - t / m_il) (p_i.eval t x)) :
    let p_k := bianchiQuadPoly hB hq p_i p_j p_l htrans_ij htrans_il
    (∀ (t : ℝ), t ≠ m_il → ∀ (x : M),
      p_k.eval t x = B.lorentzBoost (S_j.f x) (S_k.f x) (1 - t / m_il) (p_j.eval t x)) ∧
    (∀ (t : ℝ), t ≠ m_ij → ∀ (x : M),
      p_k.eval t x = B.lorentzBoost (S_l.f x) (S_k.f x) (1 - t / m_ij) (p_l.eval t x)) ∧
    ((∀ x : M, ∃ ι : Fin (d + 1), p_i.coeff ι x ≠ 0) →
      ∀ x : M, ∃ ι : Fin (d + 1), p_k.coeff ι x ≠ 0) := by
  have hortho := bianchiQuad_ortho_jk_lk hB hq p_i p_j p_l htrans_ij htrans_il
  let p_k := bianchiQuadPoly hB hq p_i p_j p_l htrans_ij htrans_il
  have hjk : ∀ (t : ℝ), t ≠ m_il → ∀ (x : M),
      p_k.eval t x = B.lorentzBoost (S_j.f x) (S_k.f x) (1 - t / m_il) (p_j.eval t x) :=
    fun t ht x ↦ backlundPoly_eval_eq_pHatRaw hB hq.darboux_jk p_j hortho.1 t ht x
  refine ⟨hjk, fun t ht x ↦ ?_, fun hp_i x ↦ backlundPoly_nonzero hB hq.darboux_jk p_j
      hortho.1 x (nonzero_of_backlund_trans hB hq.darboux_ij p_i p_j htrans_ij hp_i x)⟩
  let p_k' := backlundPoly hB hq.darboux_lk p_l hortho.2
  have hcoeff : (fun ι : Fin (d + 1) ↦ p_k.coeff ι x) = fun ι ↦ p_k'.coeff ι x :=
    fin_poly_eq_of_ne_two (fun ι ↦ p_k.coeff ι x) (fun ι ↦ p_k'.coeff ι x)
      (μ₁ := m_ij) (μ₂ := m_il) fun s hs1 hs2 ↦ by
        change p_k.eval s x = p_k'.eval s x
        rw [hjk s hs2 x, backlundPoly_eval_eq_pHatRaw hB hq.darboux_lk p_l hortho.2 s hs1 x,
          htrans_ij s hs1 x, htrans_il s hs2 x]
        exact LinearMap.congr_fun (hq.bianchi_flat x s hs1 hs2) (p_i.eval s x)
  have heval : p_k.eval t x = p_k'.eval t x := by
    simp only [PolynomialConservedQuantity.eval_apply, congrFun hcoeff]
  exact heval.trans (backlundPoly_eval_eq_pHatRaw hB hq.darboux_lk p_l hortho.2 t ht x)

/-- **[BS12, Theorem 3.6] (Conserved quantity propagation across a Bianchi quadrilateral)**:
given an elementary Darboux Bianchi quadrilateral `(S_i, S_j, S_l, S_k)` with `m_{ij} ≠ m_{iℓ}`
and conserved quantities `(p_i, p_j, p_l)` satisfying the transport equations along `(ij)` and
`(iℓ)`, we have `p_j(m_{iℓ}) ⊥ f_k` and `p_l(m_{ij}) ⊥ f_k`, and there exists a degree-`d`
polynomial conserved quantity `p_k` on `S_k` simultaneously satisfying the Bäcklund transport
equations along `(jk)` and `(ℓk)` and preserving pointwise non-vanishing. -/
theorem bianchiQuad_construct_p_k {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S_i S_j S_l S_k : SmoothIsothermicSurface B I M} {m_ij m_il : ℝ}
    (hq : IsDarbouxBianchiQuad hB S_i S_j S_l S_k m_ij m_il) {d : ℕ}
    (p_i : PolynomialConservedQuantity I M S_i.eta d)
    (p_j : PolynomialConservedQuantity I M S_j.eta d)
    (p_l : PolynomialConservedQuantity I M S_l.eta d)
    (htrans_ij : ∀ (t : ℝ), t ≠ m_ij → ∀ (x : M),
      p_j.eval t x = B.lorentzBoost (S_i.f x) (S_j.f x) (1 - t / m_ij) (p_i.eval t x))
    (htrans_il : ∀ (t : ℝ), t ≠ m_il → ∀ (x : M),
      p_l.eval t x = B.lorentzBoost (S_i.f x) (S_l.f x) (1 - t / m_il) (p_i.eval t x)) :
    ∃ p_k : PolynomialConservedQuantity I M S_k.eta d,
      (∀ x : M, B (p_j.eval m_il x) (S_k.f x).rep = 0) ∧
      (∀ x : M, B (p_l.eval m_ij x) (S_k.f x).rep = 0) ∧
      (∀ (t : ℝ), t ≠ m_il → ∀ (x : M),
        p_k.eval t x = B.lorentzBoost (S_j.f x) (S_k.f x) (1 - t / m_il) (p_j.eval t x)) ∧
      (∀ (t : ℝ), t ≠ m_ij → ∀ (x : M),
        p_k.eval t x = B.lorentzBoost (S_l.f x) (S_k.f x) (1 - t / m_ij) (p_l.eval t x)) ∧
      ((∀ x : M, ∃ ι : Fin (d + 1), p_i.coeff ι x ≠ 0) →
        ∀ x : M, ∃ ι : Fin (d + 1), p_k.coeff ι x ≠ 0) :=
  have hortho := bianchiQuad_ortho_jk_lk hB hq p_i p_j p_l htrans_ij htrans_il
  have hspec := bianchiQuadPoly_spec hB hq p_i p_j p_l htrans_ij htrans_il
  ⟨bianchiQuadPoly hB hq p_i p_j p_l htrans_ij htrans_il,
    hortho.1, hortho.2, hspec.1, hspec.2.1, hspec.2.2⟩

/-- Sampling a single elementary Darboux Bianchi quadrilateral `(S_i, S_j, S_l, S_k)` with
Bäcklund initial conserved quantity `p_i` at a point `x ∈ M` produces a discrete special
isothermic surface of type `d` on `unitQuad`. -/
theorem bianchiQuad_discreteSpecialIsothermic {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {S_i S_j S_l S_k : SmoothIsothermicSurface B I M} {m_ij m_il : ℝ}
    (hq : IsDarbouxBianchiQuad hB S_i S_j S_l S_k m_ij m_il) {d : ℕ}
    (p_i : PolynomialConservedQuantity I M S_i.eta d)
    (hp_nz : ∀ x : M, ∃ ι : Fin (d + 1), p_i.coeff ι x ≠ 0)
    (hortho_ij : ∀ x : M, B (p_i.eval m_ij x) (S_j.f x).rep = 0)
    (hortho_il : ∀ x : M, B (p_i.eval m_il x) (S_l.f x).rep = 0) (x : M) :
    IsDiscreteSpecialIsothermic B unitQuad (hq.sampleSurface x) d := by
  let p_j := backlundPoly hB hq.darboux_ij p_i hortho_ij
  let p_l := backlundPoly hB hq.darboux_il p_i hortho_il
  have htrans_ij : ∀ t ≠ m_ij, ∀ y,
      p_j.eval t y = B.lorentzBoost (S_i.f y) (S_j.f y) (1 - t / m_ij) (p_i.eval t y) :=
    fun t ht y ↦ backlundPoly_eval_eq_pHatRaw hB hq.darboux_ij p_i hortho_ij t ht y
  have htrans_il : ∀ t ≠ m_il, ∀ y,
      p_l.eval t y = B.lorentzBoost (S_i.f y) (S_l.f y) (1 - t / m_il) (p_i.eval t y) :=
    fun t ht y ↦ backlundPoly_eval_eq_pHatRaw hB hq.darboux_il p_i hortho_il t ht y
  let p_k := bianchiQuadPoly hB hq p_i p_j p_l htrans_ij htrans_il
  have hspec := bianchiQuadPoly_spec hB hq p_i p_j p_l htrans_ij htrans_il
  refine ⟨⟨fun ι q ↦ if q = (0, 0) then p_i.coeff ι x else if q = (1, 0) then p_j.coeff ι x
      else if q = (0, 1) then p_l.coeff ι x else p_k.coeff ι x, ?_, ?_, ?_⟩⟩
  · intro q hmem
    simp only [unitQuad, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · simpa using hp_nz x
    · simpa using backlundPoly_nonzero hB hq.darboux_ij p_i hortho_ij x (hp_nz x)
    · simpa using hspec.2.2 hp_nz x
    · simpa using backlundPoly_nonzero hB hq.darboux_il p_i hortho_il x (hp_nz x)
  · intro m n hmn t ht
    obtain ⟨rfl, rfl⟩ := eq_zero_of_isElemQuad_unitQuad hmn
    simp only [IsDarbouxBianchiQuad.sampleSurface, discreteConn, ↓reduceIte] at ht ⊢
    exact ⟨by simpa [PolynomialConservedQuantity.eval_apply] using (htrans_ij t ht x).symm,
      by simpa [PolynomialConservedQuantity.eval_apply] using (hspec.2.1 t ht x).symm⟩
  · intro m n hmn t ht
    obtain ⟨rfl, rfl⟩ := eq_zero_of_isElemQuad_unitQuad hmn
    simp only [IsDarbouxBianchiQuad.sampleSurface, discreteConn, ↓reduceIte, zero_add] at ht ⊢
    exact ⟨by simpa [PolynomialConservedQuantity.eval_apply] using (htrans_il t ht x).symm,
      by simpa [PolynomialConservedQuantity.eval_apply] using (hspec.1 t ht x).symm⟩

end MainResults

section LatticeResults

variable {E H M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- An `ℕ²`-indexed lattice of smooth isothermic surfaces linked by Darboux transformations in
both lattice directions satisfying Bianchi permutability on every elementary quadrilateral. -/
structure DarbouxBianchiLattice {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] where
  /-- Family of smooth isothermic surfaces `f_{m, n}` (`m, n ∈ ℕ`). -/
  S : ℕ → ℕ → SmoothIsothermicSurface B I M
  /-- Horizontal spectral parameters `m_{m, m+1}` (`m ∈ ℕ`). -/
  mHoriz : ℕ → ℝ
  /-- Vertical spectral parameters `m_{n, n+1}` (`n ∈ ℕ`). -/
  mVert : ℕ → ℝ
  /-- Distinct horizontal and vertical spectral parameters `m_m ≠ n_n`. -/
  m_ne : ∀ m n : ℕ, mHoriz m ≠ mVert n
  /-- Horizontal Darboux pairs `(S_{m, n}, S_{m+1, n})` with parameter `mHoriz m`. -/
  darboux_horiz : ∀ m n : ℕ, IsDarbouxPair hB (S m n) (S (m + 1) n) (mHoriz m)
  /-- Vertical Darboux pairs `(S_{m, n}, S_{m, n+1})` with parameter `mVert n`. -/
  darboux_vert : ∀ m n : ℕ, IsDarbouxPair hB (S m n) (S m (n + 1)) (mVert n)
  /-- Non-orthogonality of diagonal neighbors `(m + 1, n)` and `(m, n + 1)` on each quad. -/
  not_ortho_diag : ∀ (m n : ℕ) (x : M),
    B.NotOrthoLines ((S (m + 1) n).f x) ((S m (n + 1)).f x)
  /-- Bianchi permutability construction on each elementary quad `(m, n)`:
  `S (m + 1) (n + 1)` is the image of `S m (n + 1)` under
  `Γ_{S m n}^{S (m + 1) n}(1 - mVert n / mHoriz m)`. -/
  perm_k : ∀ (m n : ℕ) (x : M),
    B.lorentzBoost ((S m n).f x) ((S (m + 1) n).f x) (1 - mVert n / mHoriz m)
      ((S m (n + 1)).f x).rep ∈ ((S (m + 1) (n + 1)).f x).submodule

/-- Boundary conserved quantities for a `DarbouxBianchiLattice` of type `d`: an initial degree-`d`
polynomial conserved quantity `p_{0, 0}` together with compatible Bäcklund chains
`pRow m = p_{m, 0}` along the horizontal boundary and `pCol n = p_{0, n}` along the vertical
boundary. All interior conserved quantities `p_{m, n}` (`m, n ≥ 1`) are constructed inductively
from `(pRow, pCol)` via `[BS12, Theorem 3.6]`. -/
structure BacklundBoundaryData {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (L : DarbouxBianchiLattice hB I M) (d : ℕ) where
  /-- Horizontal boundary conserved quantities `p_{m, 0}` (`m ∈ ℕ`). -/
  pRow : ∀ m : ℕ, PolynomialConservedQuantity I M (L.S m 0).eta d
  /-- Vertical boundary conserved quantities `p_{0, n}` (`n ∈ ℕ`). -/
  pCol : ∀ n : ℕ, PolynomialConservedQuantity I M (L.S 0 n).eta d
  /-- Origin compatibility `pRow 0 = pCol 0`. -/
  p_origin_eq : pRow 0 = pCol 0
  /-- Pointwise non-vanishing of the initial conserved quantity `p_{0, 0}`. -/
  p00_nonzero : ∀ x : M, ∃ ι : Fin (d + 1), (pRow 0).coeff ι x ≠ 0
  /-- Horizontal boundary Bäcklund orthogonality `p_{m, 0}(m_m) ⊥ f_{m+1, 0}`. -/
  ortho_row : ∀ (m : ℕ) (x : M),
    B ((pRow m).eval (L.mHoriz m) x) ((L.S (m + 1) 0).f x).rep = 0
  /-- Horizontal boundary transport
  `p_{m+1, 0}(t) = Γ_{f_{m, 0}}^{f_{m+1, 0}}(1 - t / m_m) p_{m, 0}(t)`. -/
  trans_row : ∀ (m : ℕ) (t : ℝ), t ≠ L.mHoriz m → ∀ (x : M),
    (pRow (m + 1)).eval t x =
      B.lorentzBoost ((L.S m 0).f x) ((L.S (m + 1) 0).f x) (1 - t / L.mHoriz m)
        ((pRow m).eval t x)
  /-- Vertical boundary Bäcklund orthogonality `p_{0, n}(n_n) ⊥ f_{0, n+1}`. -/
  ortho_col : ∀ (n : ℕ) (x : M),
    B ((pCol n).eval (L.mVert n) x) ((L.S 0 (n + 1)).f x).rep = 0
  /-- Vertical boundary transport
  `p_{0, n+1}(t) = Γ_{f_{0, n}}^{f_{0, n+1}}(1 - t / n_n) p_{0, n}(t)`. -/
  trans_col : ∀ (n : ℕ) (t : ℝ), t ≠ L.mVert n → ∀ (x : M),
    (pCol (n + 1)).eval t x =
      B.lorentzBoost ((L.S 0 n).f x) ((L.S 0 (n + 1)).f x) (1 - t / L.mVert n)
        ((pCol n).eval t x)

/-- An `ℕ²`-indexed lattice of smooth special isothermic surfaces of type `d` formed by a
`DarbouxBianchiLattice` together with boundary Bäcklund chains `BacklundBoundaryData`. -/
structure BacklundLattice {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] (d : ℕ) where
  /-- Underlying `DarbouxBianchiLattice` of smooth isothermic surfaces and Darboux pairs. -/
  base : DarbouxBianchiLattice hB I M
  /-- Boundary conserved quantity chains `(pRow, pCol)` generating all interior vertices. -/
  bdry : BacklundBoundaryData base d

variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

omit [FiniteDimensional ℝ V] in
private theorem int_add_one_toNat {k : ℤ} (hk : 0 ≤ k) : (k + 1).toNat = k.toNat + 1 := by
  omega

omit [FiniteDimensional ℝ V] in
/-- Every unit square `(m, n)` of a `DarbouxBianchiLattice` forms an `IsDarbouxBianchiQuad`. -/
theorem DarbouxBianchiLattice.quad {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    (L : DarbouxBianchiLattice hB I M) (m n : ℕ) :
    IsDarbouxBianchiQuad hB (L.S m n) (L.S (m + 1) n) (L.S m (n + 1)) (L.S (m + 1) (n + 1))
      (L.mHoriz m) (L.mVert n) :=
  ⟨L.m_ne m n, L.darboux_horiz m n, L.darboux_vert m n,
    L.darboux_horiz m (n + 1), L.darboux_vert (m + 1) n,
    L.not_ortho_diag m n, L.perm_k m n⟩

omit [FiniteDimensional ℝ V] in
/-- Bianchi permutability holonomy closure on every elementary quadrilateral `(m, n)` of a
`DarbouxBianchiLattice`. -/
theorem DarbouxBianchiLattice.bianchi_flat {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    (L : DarbouxBianchiLattice hB I M) (m n : ℕ) (x : M) (t : ℝ)
    (ht_ij : t ≠ L.mHoriz m) (ht_il : t ≠ L.mVert n) :
    B.lorentzBoost ((L.S (m + 1) n).f x) ((L.S (m + 1) (n + 1)).f x) (1 - t / L.mVert n) ∘ₗ
        B.lorentzBoost ((L.S m n).f x) ((L.S (m + 1) n).f x) (1 - t / L.mHoriz m) =
      B.lorentzBoost ((L.S m (n + 1)).f x) ((L.S (m + 1) (n + 1)).f x) (1 - t / L.mHoriz m) ∘ₗ
        B.lorentzBoost ((L.S m n).f x) ((L.S m (n + 1)).f x) (1 - t / L.mVert n) :=
  (L.quad m n).bianchi_flat x t ht_ij ht_il

omit [FiniteDimensional ℝ V] in
/-- Symmetry of the Bianchi permutability construction on every elementary quadrilateral `(m, n)`
of a `DarbouxBianchiLattice`. -/
theorem DarbouxBianchiLattice.perm_k_symm {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    (L : DarbouxBianchiLattice hB I M) (m n : ℕ) (x : M) :
    B.lorentzBoost ((L.S m n).f x) ((L.S m (n + 1)).f x) (1 - L.mHoriz m / L.mVert n)
      ((L.S (m + 1) n).f x).rep ∈ ((L.S (m + 1) (n + 1)).f x).submodule :=
  (L.quad m n).perm_k_symm x

omit [FiniteDimensional ℝ V] in
/-- Sampled discrete surface `F(m, n) := f_{m, n}(x)` on `natQuadGrid` obtained by evaluating a
`DarbouxBianchiLattice` at a fixed point `x ∈ M`. -/
@[expose] def DarbouxBianchiLattice.sampleSurface {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    (L : DarbouxBianchiLattice hB I M) (x : M) :
    DiscreteIsothermicSurface B natQuadGrid where
  F q := (L.S q.1.toNat q.2.toNat).f x
  null_line q _ := (L.S q.1.toNat q.2.toNat).null_line x
  edgeLabel q r :=
    if q.2 = r.2 then if q.1 ≤ r.1 then L.mHoriz q.1.toNat else L.mHoriz r.1.toNat
    else if q.2 ≤ r.2 then L.mVert q.2.toNat else L.mVert r.2.toNat
  edgeLabel_symm q r := by
    by_cases hy : q.2 = r.2
    · simp only [hy, ↓reduceIte]
      by_cases hx : q.1 ≤ r.1
      · by_cases hxr : r.1 ≤ q.1
        · simp [le_antisymm hx hxr]
        · simp [hx, hxr]
      · simp [hx, le_of_not_ge hx]
    · have hyr : r.2 ≠ q.2 := Ne.symm hy
      simp only [hy, hyr, ↓reduceIte]
      by_cases hy_le : q.2 ≤ r.2
      · simp [hy_le, show ¬ r.2 ≤ q.2 from fun h ↦ hy (le_antisymm hy_le h)]
      · simp [hy_le, le_of_not_ge hy_le]
  edgeLabel_ne_zero_horiz m n _ := by
    have hm1 : m ≤ m + 1 := by omega
    simpa [hm1] using (L.darboux_horiz m.toNat n.toNat).μ_ne_zero
  edgeLabel_ne_zero_vert m n _ := by
    have hn_ne : n ≠ n + 1 := by omega
    have hn1 : n ≤ n + 1 := by omega
    simpa [hn_ne, hn1] using (L.darboux_vert m.toNat n.toNat).μ_ne_zero
  edgeLabel_quad_horiz m n _ := by simp [show m ≤ m + 1 by omega]
  edgeLabel_quad_vert m n _ := by simp [show n ≠ n + 1 by omega, show n ≤ n + 1 by omega]
  adj_not_ortho_horiz m n hq := by
    rcases hq with ⟨⟨hm, hn⟩, _⟩
    rw [int_add_one_toNat hm, int_add_one_toNat hn]
    exact ⟨(L.darboux_horiz m.toNat n.toNat).not_ortho x,
      (L.darboux_horiz m.toNat (n.toNat + 1)).not_ortho x⟩
  adj_not_ortho_vert m n hq := by
    rcases hq with ⟨⟨hm, hn⟩, _⟩
    rw [int_add_one_toNat hm, int_add_one_toNat hn]
    exact ⟨(L.darboux_vert m.toNat n.toNat).not_ortho x,
      (L.darboux_vert (m.toNat + 1) n.toNat).not_ortho x⟩
  flat m n hq t ht_ij ht_il := by
    rcases hq with ⟨⟨hm, hn⟩, _⟩
    have hm1 : m ≤ m + 1 := by omega
    have hn_ne : n ≠ n + 1 := by omega
    have hn1 : n ≤ n + 1 := by omega
    simp only [hm1, hn_ne, hn1, ↓reduceIte] at ht_ij ht_il
    simp only [discreteConn, int_add_one_toNat hm, int_add_one_toNat hn, hm1, hn_ne, hn1,
      ↓reduceIte]
    exact L.bianchi_flat m.toNat n.toNat x t ht_ij ht_il

omit [FiniteDimensional ℝ V] in
theorem DarbouxBianchiLattice.sampleSurface_F {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    (L : DarbouxBianchiLattice hB I M) (x : M) (q : ℤ × ℤ) :
    (L.sampleSurface x).F q = (L.S q.1.toNat q.2.toNat).f x := rfl

omit [FiniteDimensional ℝ V] in
theorem DarbouxBianchiLattice.sampleSurface_edgeLabel {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    (L : DarbouxBianchiLattice hB I M) (x : M) (q r : ℤ × ℤ) :
    (L.sampleSurface x).edgeLabel q r =
      if q.2 = r.2 then if q.1 ≤ r.1 then L.mHoriz q.1.toNat else L.mHoriz r.1.toNat
      else if q.2 ≤ r.2 then L.mVert q.2.toNat else L.mVert r.2.toNat := rfl

private structure LatticeRowData {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d) (n : ℕ) where
  p : ∀ m : ℕ, PolynomialConservedQuantity I M (L.S m n).eta d
  p_zero : p 0 = bd.pCol n
  p_nonzero : ∀ (m : ℕ) (x : M), ∃ ι : Fin (d + 1), (p m).coeff ι x ≠ 0
  p_ortho_horiz : ∀ (m : ℕ) (x : M),
    B ((p m).eval (L.mHoriz m) x) ((L.S (m + 1) n).f x).rep = 0
  p_trans_horiz : ∀ (m : ℕ) (t : ℝ), t ≠ L.mHoriz m → ∀ (x : M),
    (p (m + 1)).eval t x =
      B.lorentzBoost ((L.S m n).f x) ((L.S (m + 1) n).f x) (1 - t / L.mHoriz m) ((p m).eval t x)

private structure LatticeCellData {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d)
    {n : ℕ} (prev : LatticeRowData bd n) (m : ℕ) where
  p : PolynomialConservedQuantity I M (L.S m (n + 1)).eta d
  ortho_vert : ∀ x : M, B ((prev.p m).eval (L.mVert n) x) ((L.S m (n + 1)).f x).rep = 0
  trans_vert : ∀ (t : ℝ), t ≠ L.mVert n → ∀ (x : M),
    p.eval t x = B.lorentzBoost ((L.S m n).f x) ((L.S m (n + 1)).f x) (1 - t / L.mVert n)
      ((prev.p m).eval t x)

private def buildLatticeCell {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d)
    {n : ℕ} (prev : LatticeRowData bd n) : ∀ m : ℕ, LatticeCellData bd prev m
  | 0 =>
    { p := bd.pCol (n + 1)
      ortho_vert := fun x ↦ by rw [prev.p_zero]; exact bd.ortho_col n x
      trans_vert := fun t ht x ↦ by rw [prev.p_zero]; exact bd.trans_col n t ht x }
  | m + 1 =>
    let left := buildLatticeCell bd prev m
    let hq := L.quad m n
    let hortho := bianchiQuad_ortho_jk_lk hB hq (prev.p m) (prev.p (m + 1)) left.p
      (prev.p_trans_horiz m) left.trans_vert
    let hspec := bianchiQuadPoly_spec hB hq (prev.p m) (prev.p (m + 1)) left.p
      (prev.p_trans_horiz m) left.trans_vert
    { p := bianchiQuadPoly hB hq (prev.p m) (prev.p (m + 1)) left.p
        (prev.p_trans_horiz m) left.trans_vert
      ortho_vert := hortho.1
      trans_vert := hspec.1 }

private def buildLatticeRow {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d) :
    ∀ n : ℕ, LatticeRowData bd n
  | 0 =>
    { p := bd.pRow
      p_zero := bd.p_origin_eq
      p_nonzero := fun m ↦ by
        induction m with
        | zero => exact bd.p00_nonzero
        | succ m ih =>
          exact nonzero_of_backlund_trans hB (L.darboux_horiz m 0) (bd.pRow m)
            (bd.pRow (m + 1)) (bd.trans_row m) ih
      p_ortho_horiz := bd.ortho_row
      p_trans_horiz := bd.trans_row }
  | n + 1 =>
    let prev := buildLatticeRow bd n
    let cell := buildLatticeCell bd prev
    { p := fun m ↦ (cell m).p
      p_zero := rfl
      p_nonzero := fun m ↦
        nonzero_of_backlund_trans hB (L.darboux_vert m n) (prev.p m) (cell m).p
          (cell m).trans_vert (prev.p_nonzero m)
      p_ortho_horiz := fun m ↦
        (bianchiQuad_ortho_jk_lk hB (L.quad m n) (prev.p m) (prev.p (m + 1)) (cell m).p
          (prev.p_trans_horiz m) (cell m).trans_vert).2
      p_trans_horiz := fun m ↦
        (bianchiQuadPoly_spec hB (L.quad m n) (prev.p m) (prev.p (m + 1)) (cell m).p
          (prev.p_trans_horiz m) (cell m).trans_vert).2.1 }

/-- Construct all interior degree-`d` polynomial conserved quantities `p_{m, n}` (`m, n ∈ ℕ`) by
double induction from `BacklundBoundaryData` `(pRow, pCol)` via `[BS12, Theorem 3.6]`. -/
def BacklundBoundaryData.p {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d)
    (m n : ℕ) : PolynomialConservedQuantity I M (L.S m n).eta d :=
  (buildLatticeRow bd n).p m

@[simp] theorem BacklundBoundaryData.p_zero_zero {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d) :
    bd.p 0 0 = bd.pRow 0 := by rfl

theorem BacklundBoundaryData.p_row {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d) (m : ℕ) :
    bd.p m 0 = bd.pRow m := by rfl

theorem BacklundBoundaryData.p_col {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d) (n : ℕ) :
    bd.p 0 n = bd.pCol n := (buildLatticeRow bd n).p_zero

theorem BacklundBoundaryData.p_nonzero {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d)
    (m n : ℕ) (x : M) : ∃ ι : Fin (d + 1), (bd.p m n).coeff ι x ≠ 0 :=
  (buildLatticeRow bd n).p_nonzero m x

theorem BacklundBoundaryData.p_ortho_horiz {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d)
    (m n : ℕ) (x : M) :
    B ((bd.p m n).eval (L.mHoriz m) x) ((L.S (m + 1) n).f x).rep = 0 :=
  (buildLatticeRow bd n).p_ortho_horiz m x

theorem BacklundBoundaryData.p_trans_horiz {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d)
    (m n : ℕ) (t : ℝ) (ht : t ≠ L.mHoriz m) (x : M) :
    (bd.p (m + 1) n).eval t x =
      B.lorentzBoost ((L.S m n).f x) ((L.S (m + 1) n).f x) (1 - t / L.mHoriz m)
        ((bd.p m n).eval t x) :=
  (buildLatticeRow bd n).p_trans_horiz m t ht x

theorem BacklundBoundaryData.p_ortho_vert {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d)
    (m n : ℕ) (x : M) :
    B ((bd.p m n).eval (L.mVert n) x) ((L.S m (n + 1)).f x).rep = 0 :=
  (buildLatticeCell bd (buildLatticeRow bd n) m).ortho_vert x

theorem BacklundBoundaryData.p_trans_vert {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d)
    (m n : ℕ) (t : ℝ) (ht : t ≠ L.mVert n) (x : M) :
    (bd.p m (n + 1)).eval t x =
      B.lorentzBoost ((L.S m n).f x) ((L.S m (n + 1)).f x) (1 - t / L.mVert n)
        ((bd.p m n).eval t x) :=
  (buildLatticeCell bd (buildLatticeRow bd n) m).trans_vert t ht x

theorem BacklundBoundaryData.isBacklund_horiz {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d) (m n : ℕ) :
    IsBacklundTransformWith hB (L.S m n) (L.S (m + 1) n) (L.mHoriz m) (bd.p m n) :=
  ⟨L.darboux_horiz m n, bd.p_nonzero m n, bd.p_ortho_horiz m n⟩

theorem BacklundBoundaryData.isBacklund_vert {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {L : DarbouxBianchiLattice hB I M} {d : ℕ} (bd : BacklundBoundaryData L d) (m n : ℕ) :
    IsBacklundTransformWith hB (L.S m n) (L.S m (n + 1)) (L.mVert n) (bd.p m n) :=
  ⟨L.darboux_vert m n, bd.p_nonzero m n, bd.p_ortho_vert m n⟩

/-- The discrete polynomial conserved quantity induced on `L.sampleSurface x` by evaluating the
inductively constructed conserved quantities `bd.p m n` at `x ∈ M`. -/
@[expose] def BacklundBoundaryData.sampleConservedQuantity {B : LinearMap.BilinForm ℝ V}
    {hB : B.IsSymm} {L : DarbouxBianchiLattice hB I M} {d : ℕ}
    (bd : BacklundBoundaryData L d) (x : M) :
    DiscretePolynomialConservedQuantity B natQuadGrid
      (L.sampleSurface x).F (L.sampleSurface x).edgeLabel d where
  coeff ι q := (bd.p q.1.toNat q.2.toNat).coeff ι x
  nonzero q _ := bd.p_nonzero q.1.toNat q.2.toNat x
  edge_horiz m n hq t ht := by
    rcases hq with ⟨⟨hm, hn⟩, _⟩
    have hm1 : m ≤ m + 1 := by omega
    simp only [DarbouxBianchiLattice.sampleSurface, hm1, ↓reduceIte] at ht
    simp only [discreteConn, DarbouxBianchiLattice.sampleSurface, hm1, ↓reduceIte]
    rw [int_add_one_toNat hm, int_add_one_toNat hn]
    exact ⟨by simpa [PolynomialConservedQuantity.eval_apply] using
        (bd.p_trans_horiz m.toNat n.toNat t ht x).symm,
      by simpa [PolynomialConservedQuantity.eval_apply] using
        (bd.p_trans_horiz m.toNat (n.toNat + 1) t ht x).symm⟩
  edge_vert m n hq t ht := by
    rcases hq with ⟨⟨hm, hn⟩, _⟩
    have hn_ne : n ≠ n + 1 := by omega
    have hn1 : n ≤ n + 1 := by omega
    simp only [DarbouxBianchiLattice.sampleSurface, hn_ne, hn1, ↓reduceIte] at ht
    simp only [discreteConn, DarbouxBianchiLattice.sampleSurface, hn_ne, hn1, ↓reduceIte]
    rw [int_add_one_toNat hm, int_add_one_toNat hn]
    exact ⟨by simpa [PolynomialConservedQuantity.eval_apply] using
        (bd.p_trans_vert m.toNat n.toNat t ht x).symm,
      by simpa [PolynomialConservedQuantity.eval_apply] using
        (bd.p_trans_vert (m.toNat + 1) n.toNat t ht x).symm⟩

@[simp] theorem BacklundBoundaryData.sampleConservedQuantity_coeff {B : LinearMap.BilinForm ℝ V}
    {hB : B.IsSymm} {L : DarbouxBianchiLattice hB I M} {d : ℕ}
    (bd : BacklundBoundaryData L d) (x : M) (ι : Fin (d + 1)) (q : ℤ × ℤ) :
    (bd.sampleConservedQuantity x).coeff ι q = (bd.p q.1.toNat q.2.toNat).coeff ι x := rfl

/-- **Theorem 2.10 (`discPrinciple-new.tex:488-490`, boundary-data form)**: for a smooth special
isothermic surface of type `d`, evaluating a `DarbouxBianchiLattice` equipped with
`BacklundBoundaryData` at a single point `x ∈ M` yields a discrete special isothermic surface of
type `d`. -/
theorem BacklundBoundaryData.discreteSpecialIsothermic {B : LinearMap.BilinForm ℝ V}
    {hB : B.IsSymm} {L : DarbouxBianchiLattice hB I M} {d : ℕ}
    (bd : BacklundBoundaryData L d) (x : M) :
    IsDiscreteSpecialIsothermic B natQuadGrid (L.sampleSurface x) d :=
  ⟨bd.sampleConservedQuantity x⟩

/-- Family of smooth isothermic surfaces `f_{m, n}` (`m, n ∈ ℕ`) of a `BacklundLattice`. -/
@[expose] def BacklundLattice.S {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm} {d : ℕ}
    (L : BacklundLattice hB I M d) (m n : ℕ) : SmoothIsothermicSurface B I M := L.base.S m n

/-- Horizontal spectral parameters `m_{m, m+1}` (`m ∈ ℕ`) of a `BacklundLattice`. -/
@[expose] def BacklundLattice.mHoriz {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm} {d : ℕ}
    (L : BacklundLattice hB I M d) (m : ℕ) : ℝ := L.base.mHoriz m

/-- Vertical spectral parameters `m_{n, n+1}` (`n ∈ ℕ`) of a `BacklundLattice`. -/
@[expose] def BacklundLattice.mVert {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm} {d : ℕ}
    (L : BacklundLattice hB I M d) (n : ℕ) : ℝ := L.base.mVert n

/-- Initial degree-`d` polynomial conserved quantity `p_{0, 0}` of a `BacklundLattice`. -/
@[expose] def BacklundLattice.p00 {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm} {d : ℕ}
    (L : BacklundLattice hB I M d) : PolynomialConservedQuantity I M (L.S 0 0).eta d :=
  L.bdry.pRow 0

/-- Inductively constructed degree-`d` polynomial conserved quantity `p_{m, n}` of a
`BacklundLattice`. -/
@[expose] def BacklundLattice.p {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm} {d : ℕ}
    (L : BacklundLattice hB I M d) (m n : ℕ) :
    PolynomialConservedQuantity I M (L.S m n).eta d := L.bdry.p m n

/-- Sampled discrete surface `F(m, n) := f_{m, n}(x)` on `natQuadGrid` obtained by evaluating a
Bäcklund lattice at a fixed point `x ∈ M`. -/
@[expose] def BacklundLattice.sampleSurface {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {d : ℕ} (L : BacklundLattice hB I M d) (x : M) :
    DiscreteIsothermicSurface B natQuadGrid := L.base.sampleSurface x

omit [FiniteDimensional ℝ V] in
theorem BacklundLattice.sampleSurface_F {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {d : ℕ} (L : BacklundLattice hB I M d) (x : M) (q : ℤ × ℤ) :
    (L.sampleSurface x).F q = (L.S q.1.toNat q.2.toNat).f x := rfl

omit [FiniteDimensional ℝ V] in
theorem BacklundLattice.sampleSurface_edgeLabel {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {d : ℕ} (L : BacklundLattice hB I M d) (x : M) (q r : ℤ × ℤ) :
    (L.sampleSurface x).edgeLabel q r =
      if q.2 = r.2 then if q.1 ≤ r.1 then L.mHoriz q.1.toNat else L.mHoriz r.1.toNat
      else if q.2 ≤ r.2 then L.mVert q.2.toNat else L.mVert r.2.toNat := rfl

/-- The discrete polynomial conserved quantity induced on `L.sampleSurface x` by evaluating the
lattice conserved quantities `L.p m n` at `x ∈ M`. -/
@[expose] def BacklundLattice.sampleConservedQuantity {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {d : ℕ} (L : BacklundLattice hB I M d) (x : M) :
    DiscretePolynomialConservedQuantity B natQuadGrid
      (L.sampleSurface x).F (L.sampleSurface x).edgeLabel d :=
  L.bdry.sampleConservedQuantity x

@[simp] theorem BacklundLattice.sampleConservedQuantity_coeff {B : LinearMap.BilinForm ℝ V}
    {hB : B.IsSymm} {d : ℕ} (L : BacklundLattice hB I M d) (x : M)
    (ι : Fin (d + 1)) (q : ℤ × ℤ) :
    (L.sampleConservedQuantity x).coeff ι q = (L.p q.1.toNat q.2.toNat).coeff ι x := rfl

/-- **Theorem 2.10**: For a smooth special isothermic surface of type `d`,
the images of a single point `x ∈ M` through a lattice of Bäcklund transforms form a
**discrete special isothermic surface of type `d`**. -/
theorem backlundLattice_discreteSpecialIsothermic {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {d : ℕ} (L : BacklundLattice hB I M d) (x : M) :
    IsDiscreteSpecialIsothermic B natQuadGrid (L.sampleSurface x) d :=
  L.bdry.discreteSpecialIsothermic x

end LatticeResults

end Papers.arxiv_2603_21870
