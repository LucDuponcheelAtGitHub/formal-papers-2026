module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2603_10483.SnellLaw

/-!
# Domain Admissibility, Refracting Ovals, and Near-Field Refractor Definitions

This module defines the geometric cones, standing domain admissibility conditions, refracting
ovals $\Gamma(P, b)$ and $\mathcal{O}(P, b)$, near-field refractor predicates, refractor mappings
$\mathcal{N}_{\mathcal{R}}$, and trace mappings $\mathcal{T}_{\mathcal{R}}$ from Sections 1 and 3
of Feida Jiang and Haokun Sui, *Near Field Refraction Problem With Loss of Energy in Negative
Refractive Index Material*, `arXiv:2603.10483v1`.

## Main declarations

* `Papers.arxiv_2603_10483.truncatedCone`, `Papers.arxiv_2603_10483.radialSurface`,
  `Papers.arxiv_2603_10483.IsRayTargetUnique`,
  `Papers.arxiv_2603_10483.AdmissibleDomainsLtNegOne`,
  `Papers.arxiv_2603_10483.AdmissibleDomainsGtNegOne`,
  `Papers.arxiv_2603_10483.AdmissibleDomainsEqNegOne`: truncated cone $\mathcal{C}_{r_0}$, radial
  surfaces $\mathcal{R} = \{\rho(x)x : x \in \overline{\Omega}\}$, ray-target uniqueness, and the
  standing domain admissibility conditions for $\kappa < -1$, $-1 < \kappa < 0$, and $\kappa = -1$.
* `Papers.arxiv_2603_10483.ovalCapThreshold`,
  `Papers.arxiv_2603_10483.ovalProfileLtNegOne`,
  `Papers.arxiv_2603_10483.refractingOvalLtNegOne`,
  `Papers.arxiv_2603_10483.IsSupportingOvalLtNegOne`,
  `Papers.arxiv_2603_10483.IsNearFieldRefractorLtNegOne`,
  `Papers.arxiv_2603_10483.refractorMapLtNegOne`,
  `Papers.arxiv_2603_10483.traceMapLtNegOne`: refracting ovals $\Gamma(P, b)$, near-field
  refractors, refractor mapping $\mathcal{N}_{\mathcal{R}}$, and trace mapping
  $\mathcal{T}_{\mathcal{R}}$ for $\kappa < -1$.
* `Papers.arxiv_2603_10483.ovalProfileGtNegOne`,
  `Papers.arxiv_2603_10483.refractingOvalGtNegOne`,
  `Papers.arxiv_2603_10483.IsSupportingOvalGtNegOne`,
  `Papers.arxiv_2603_10483.IsNearFieldRefractorGtNegOne`,
  `Papers.arxiv_2603_10483.refractorMapGtNegOne`,
  `Papers.arxiv_2603_10483.traceMapGtNegOne`: refracting ovals $\mathcal{O}(P, b)$, near-field
  refractors, refractor mapping, and trace mapping for $-1 < \kappa < 0$.

## Source correspondence

* `Section 1` (standing conditions `(A0-1)`, `(A0-2)`, `(B0-1)`, `(B0-2)`):
  `truncatedCone`, `IsRayTargetUnique`, `AdmissibleDomainsLtNegOne`, `AdmissibleDomainsGtNegOne`.
* `(3.1)`, `Definition 3.1`, `(3.2)`, `(3.3)`, `Definition 3.2`:
  `ovalCapThreshold`, `ovalProfileLtNegOne`, `refractingOvalLtNegOne`, `IsSupportingOvalLtNegOne`,
  `IsNearFieldRefractorLtNegOne`, `refractorMapLtNegOne`, `traceMapLtNegOne`.
* `Definition 3.3`, `(3.4)`, `(3.5)`, `Definition 3.4`:
  `ovalProfileGtNegOne`, `refractingOvalGtNegOne`, `IsSupportingOvalGtNegOne`,
  `IsNearFieldRefractorGtNegOne`, `refractorMapGtNegOne`, `traceMapGtNegOne`.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### Cones, radial surfaces, and standing domain admissibility -/

/-- The truncated cone $\mathcal{C}_{r_0} = \{t x : x \in \overline{\Omega},\; 0 < t \le r_0\}$ in
$\mathbb{R}^n$ over $\overline{\Omega} \subseteq S^{n-1}$. -/
def truncatedCone {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (r₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ x ∈ closure Ω, ∃ t : ℝ, 0 < t ∧ t ≤ r₀ ∧ z = t • (x : EuclideanSpace ℝ (Fin n))}

theorem truncatedCone_def {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (r₀ : ℝ) :
    truncatedCone Ω r₀ =
      {z | ∃ x ∈ closure Ω, ∃ t : ℝ, 0 < t ∧ t ≤ r₀ ∧ z = t • (x : EuclideanSpace ℝ (Fin n))} := by
  rw [truncatedCone]

@[simp]
theorem mem_truncatedCone_iff {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} {r₀ : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ truncatedCone Ω r₀ ↔
      ∃ x ∈ closure Ω, ∃ t : ℝ, 0 < t ∧ t ≤ r₀ ∧ z = t • (x : EuclideanSpace ℝ (Fin n)) := by
  rw [truncatedCone]
  rfl

/-- The radial surface $\mathcal{R} = \{\rho(x) x : x \in \overline{\Omega}\} \subseteq
\mathbb{R}^n$ defined by a radial function $\rho : S^{n-1} \to \mathbb{R}$. -/
def radialSurface {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
    ρ x • (x : EuclideanSpace ℝ (Fin n))) '' closure Ω

theorem radialSurface_def {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    radialSurface Ω ρ =
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ρ x • (x : EuclideanSpace ℝ (Fin n))) '' closure Ω := by
  rw [radialSurface]

@[simp]
theorem mem_radialSurface_iff {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ radialSurface Ω ρ ↔
      ∃ x ∈ closure Ω, ρ x • (x : EuclideanSpace ℝ (Fin n)) = z := by
  rw [radialSurface]
  rfl

/-- A radial surface $\mathcal{R} = \{\rho(x)x : x \in \overline{\Omega}\}$ lies inside the
truncated cone $\mathcal{C}_{r_0}$ whenever $0 < \rho(x) \le r_0$ on $\overline{\Omega}$. -/
theorem radialSurface_subset_truncatedCone_iff {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} {r₀ : ℝ}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hpos : ∀ x ∈ closure Ω, 0 < ρ x) :
    radialSurface Ω ρ ⊆ truncatedCone Ω r₀ ↔ ∀ x ∈ closure Ω, ρ x ≤ r₀ := by
  constructor
  · intro hsub x hx
    obtain ⟨y, _, t, ht_pos, ht_le, heq⟩ :=
      mem_truncatedCone_iff.mp (hsub (mem_radialSurface_iff.mpr ⟨x, hx, rfl⟩))
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hpos x hx).le,
      Real.norm_of_nonneg ht_pos.le, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y,
      mul_one, mul_one] at hnorm
    exact hnorm ▸ ht_le
  · intro hle z hz
    rcases mem_radialSurface_iff.mp hz with ⟨x, hx, rfl⟩
    exact mem_truncatedCone_iff.mpr ⟨x, hx, ρ x, hpos x hx, hle x hx, rfl⟩

/-- Ray-target uniqueness condition: for every cone point $z \in \mathcal{C}_{r_0}$ and every unit
direction $m \in S^{n-1}$, the forward ray $\{z + t m : t \ge 0\}$ intersects $\overline{D}$ in at
most one point. -/
def IsRayTargetUnique {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n))) (r₀ : ℝ) : Prop :=
  ∀ z ∈ truncatedCone Ω r₀, ∀ m ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (closure D ∩ {w | ∃ t : ℝ, 0 ≤ t ∧ w = z + t • m}).Subsingleton

theorem isRayTargetUnique_def {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n))) (r₀ : ℝ) :
    IsRayTargetUnique Ω D r₀ ↔
      ∀ z ∈ truncatedCone Ω r₀, ∀ m ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (closure D ∩ {w | ∃ t : ℝ, 0 ≤ t ∧ w = z + t • m}).Subsingleton := by
  rw [IsRayTargetUnique]

/-- Standing domain and physical admissibility conditions for the case $\kappa < -1$: dimension
$n \ge 2$, open nonempty source domain $\Omega \subseteq S^{n-1}$ with null boundary, compact
nonempty target closure $\overline{D} \subseteq \mathbb{R}^n \setminus \{0\}$, angular separation
$\langle x, P / \|P\| \rangle \ge \tau + \kappa^{-1}$ with $0 < \tau < 1 - \kappa^{-1}$, cone
radius bound $0 < r_0 < \frac{\tau^2 \kappa^2}{(1 + \sqrt{2})^2 (1 - \kappa)^2} \inf_{P \in
\overline{D}} \|P\|$, and forward ray-target uniqueness. -/
def AdmissibleDomainsLtNegOne {n : ℕ} (κ τ r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  2 ≤ n ∧ κ < -1 ∧
    IsOpen Ω ∧ Ω.Nonempty ∧
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere (frontier Ω) = 0 ∧
    IsCompact (closure D) ∧ (closure D).Nonempty ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ closure D ∧
    0 < τ ∧ τ < 1 - κ⁻¹ ∧
    (∀ x ∈ closure Ω, ∀ P ∈ closure D,
      τ + κ⁻¹ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖P‖⁻¹ • P⟫_ℝ) ∧
    0 < r₀ ∧
    r₀ < τ ^ 2 * κ ^ 2 / ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2) * sInf (norm '' closure D) ∧
    IsRayTargetUnique Ω D r₀

theorem admissibleDomainsLtNegOne_def {n : ℕ} (κ τ r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    AdmissibleDomainsLtNegOne κ τ r₀ Ω D ↔
      2 ≤ n ∧ κ < -1 ∧
        IsOpen Ω ∧ Ω.Nonempty ∧
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere (frontier Ω) = 0 ∧
        IsCompact (closure D) ∧ (closure D).Nonempty ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ closure D ∧
        0 < τ ∧ τ < 1 - κ⁻¹ ∧
        (∀ x ∈ closure Ω, ∀ P ∈ closure D,
          τ + κ⁻¹ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖P‖⁻¹ • P⟫_ℝ) ∧
        0 < r₀ ∧
        r₀ < τ ^ 2 * κ ^ 2 / ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2) * sInf (norm '' closure D) ∧
        IsRayTargetUnique Ω D r₀ := by
  rw [AdmissibleDomainsLtNegOne]

/-- Standing domain and physical admissibility conditions for the case $-1 < \kappa < 0$: dimension
$n \ge 2$, open nonempty source domain $\Omega \subseteq S^{n-1}$ with null boundary, compact
nonempty target closure $\overline{D} \subseteq \mathbb{R}^n \setminus \{0\}$, angular separation
$\langle x, P \rangle \ge (\tau - \kappa) \|P\|$ with $0 < \tau < 1 + \kappa$, cone radius bound
$0 < r_0 < \frac{\tau}{1 - \kappa} \mathrm{dist}(0, \overline{D})$, and forward ray-target
uniqueness. -/
def AdmissibleDomainsGtNegOne {n : ℕ} (κ τ r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  2 ≤ n ∧ -1 < κ ∧ κ < 0 ∧
    IsOpen Ω ∧ Ω.Nonempty ∧
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere (frontier Ω) = 0 ∧
    IsCompact (closure D) ∧ (closure D).Nonempty ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ closure D ∧
    0 < τ ∧ τ < 1 + κ ∧
    (∀ x ∈ closure Ω, ∀ P ∈ closure D,
      (τ - κ) * ‖P‖ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ) ∧
    0 < r₀ ∧
    r₀ < τ / (1 - κ) * Metric.infDist 0 (closure D) ∧
    IsRayTargetUnique Ω D r₀

theorem admissibleDomainsGtNegOne_def {n : ℕ} (κ τ r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    AdmissibleDomainsGtNegOne κ τ r₀ Ω D ↔
      2 ≤ n ∧ -1 < κ ∧ κ < 0 ∧
        IsOpen Ω ∧ Ω.Nonempty ∧
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere (frontier Ω) = 0 ∧
        IsCompact (closure D) ∧ (closure D).Nonempty ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ closure D ∧
        0 < τ ∧ τ < 1 + κ ∧
        (∀ x ∈ closure Ω, ∀ P ∈ closure D,
          (τ - κ) * ‖P‖ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ) ∧
        0 < r₀ ∧
        r₀ < τ / (1 - κ) * Metric.infDist 0 (closure D) ∧
        IsRayTargetUnique Ω D r₀ := by
  rw [AdmissibleDomainsGtNegOne]

/-- Standing domain and cone separation conditions for the critical case $\kappa = -1$: dimension
$n \ge 2$, open nonempty source domain $\Omega \subseteq S^{n-1}$ with null boundary, compact
nonempty target closure $\overline{D} \subseteq \mathbb{R}^n \setminus \{0\}$, angular separation
$\langle x, P \rangle \ge (\tau - 1) \|P\|$ with $0 < \tau < 2$, and cone radius bound
$0 < r_0 < \frac{\tau}{2} \mathrm{dist}(0, \overline{D})$. -/
def AdmissibleDomainsEqNegOne {n : ℕ} (τ r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  2 ≤ n ∧
    IsOpen Ω ∧ Ω.Nonempty ∧
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere (frontier Ω) = 0 ∧
    IsCompact (closure D) ∧ (closure D).Nonempty ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ closure D ∧
    0 < τ ∧ τ < 2 ∧
    (∀ x ∈ closure Ω, ∀ P ∈ closure D,
      (τ - 1) * ‖P‖ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ) ∧
    0 < r₀ ∧
    r₀ < τ / 2 * Metric.infDist 0 (closure D)

theorem admissibleDomainsEqNegOne_def {n : ℕ} (τ r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    AdmissibleDomainsEqNegOne τ r₀ Ω D ↔
      2 ≤ n ∧
        IsOpen Ω ∧ Ω.Nonempty ∧
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere (frontier Ω) = 0 ∧
        IsCompact (closure D) ∧ (closure D).Nonempty ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ closure D ∧
        0 < τ ∧ τ < 2 ∧
        (∀ x ∈ closure Ω, ∀ P ∈ closure D,
          (τ - 1) * ‖P‖ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ) ∧
        0 < r₀ ∧
        r₀ < τ / 2 * Metric.infDist 0 (closure D) := by
  rw [AdmissibleDomainsEqNegOne]

/-! ### Refracting ovals and near-field refractors for $\kappa < -1$ -/

/-- The angular cap threshold
$$I_\kappa(P, b) = \frac{b + \sqrt{(\kappa^2 - 1)(\kappa^2 \|P\|^2 - b^2)}}{\kappa^2 \|P\|}$$
defining the domain of a refracting oval for $\kappa < -1$. -/
def ovalCapThreshold {n : ℕ} (κ : ℝ) (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  (b + Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))) / (κ ^ 2 * ‖P‖)

theorem ovalCapThreshold_def {n : ℕ} (κ : ℝ) (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ovalCapThreshold κ P b =
      (b + Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))) / (κ ^ 2 * ‖P‖) := by
  rw [ovalCapThreshold]

/-- The radial profile
$$h_\kappa(x, P, b) = \frac{(\kappa^2 \langle x, P \rangle - b) -
  \sqrt{(\kappa^2 \langle x, P \rangle - b)^2 - (\kappa^2 - 1)(\kappa^2 \|P\|^2 - b^2)}}
  {\kappa^2 - 1}$$
of a refracting oval $\Gamma(P, b)$ for $\kappa < -1$, defined on ambient vectors $x \in
\mathbb{R}^n$. -/
def ovalProfileLtNegOne {n : ℕ} (κ : ℝ) (x P : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  ((κ ^ 2 * ⟪x, P⟫_ℝ - b) -
    Real.sqrt ((κ ^ 2 * ⟪x, P⟫_ℝ - b) ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))) /
    (κ ^ 2 - 1)

theorem ovalProfileLtNegOne_def {n : ℕ} (κ : ℝ) (x P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ovalProfileLtNegOne κ x P b =
      ((κ ^ 2 * ⟪x, P⟫_ℝ - b) -
        Real.sqrt ((κ ^ 2 * ⟪x, P⟫_ℝ - b) ^ 2 - (κ ^ 2 - 1) * (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2))) /
        (κ ^ 2 - 1) := by
  rw [ovalProfileLtNegOne]

/-- The refracting oval $\Gamma(P, b) = \{h_\kappa(x, P, b) x : x \in S^{n-1},\;
\langle x, P \rangle \ge I_\kappa(P, b) \|P\|\}$ for $\kappa < -1$. -/
def refractingOvalLtNegOne {n : ℕ} (κ : ℝ) (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ovalCapThreshold κ P b * ‖P‖ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∧
    z = ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b •
      (x : EuclideanSpace ℝ (Fin n))}

theorem refractingOvalLtNegOne_def {n : ℕ} (κ : ℝ) (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    refractingOvalLtNegOne κ P b =
      {z | ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ovalCapThreshold κ P b * ‖P‖ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∧
        z = ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b •
          (x : EuclideanSpace ℝ (Fin n))} := by
  rw [refractingOvalLtNegOne]

@[simp]
theorem mem_refractingOvalLtNegOne_iff {n : ℕ} {κ : ℝ}
    {P z : EuclideanSpace ℝ (Fin n)} {b : ℝ} :
    z ∈ refractingOvalLtNegOne κ P b ↔
      ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ovalCapThreshold κ P b * ‖P‖ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∧
        z = ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b •
          (x : EuclideanSpace ℝ (Fin n)) := by
  rw [refractingOvalLtNegOne]
  rfl

/-- Supporting-oval relation for $\kappa < -1$: $\Gamma(P, b)$ with $\kappa \|P\| < b < \|P\|$
supports $\mathcal{R} = \{\rho(x)x : x \in \overline{\Omega}\}$ from below at $\rho(x_0) x_0$ when
$\overline{\Omega}$ lies in the oval cap $\{x \in S^{n-1} : \langle x, P / \|P\| \rangle \ge
I_\kappa(P, b)\}$, $\rho(x) \ge h_\kappa(x, P, b)$ on $\overline{\Omega}$, and
$\rho(x_0) = h_\kappa(x_0, P, b)$. -/
def IsSupportingOvalLtNegOne {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) : Prop :=
  κ * ‖P‖ < b ∧ b < ‖P‖ ∧
    (∀ x ∈ closure Ω,
      ovalCapThreshold κ P b ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖P‖⁻¹ • P⟫_ℝ) ∧
    (∀ x ∈ closure Ω, ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b ≤ ρ x) ∧
    ρ x₀ = ovalProfileLtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P b

theorem isSupportingOvalLtNegOne_def {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    IsSupportingOvalLtNegOne κ Ω ρ x₀ P b ↔
      κ * ‖P‖ < b ∧ b < ‖P‖ ∧
        (∀ x ∈ closure Ω,
          ovalCapThreshold κ P b ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖P‖⁻¹ • P⟫_ℝ) ∧
        (∀ x ∈ closure Ω, ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b ≤ ρ x) ∧
        ρ x₀ = ovalProfileLtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P b := by
  rw [IsSupportingOvalLtNegOne]

theorem isSupportingOvalLtNegOne_iff {n : ℕ} {κ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ} :
    IsSupportingOvalLtNegOne κ Ω ρ x₀ P b ↔
      κ * ‖P‖ < b ∧ b < ‖P‖ ∧
        (∀ x ∈ closure Ω,
          ovalCapThreshold κ P b ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), ‖P‖⁻¹ • P⟫_ℝ) ∧
        (∀ x ∈ closure Ω, ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b ≤ ρ x) ∧
        ρ x₀ = ovalProfileLtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P b :=
  isSupportingOvalLtNegOne_def κ Ω ρ x₀ P b

/-- Near-field refractor predicate for $\kappa < -1$: $\mathcal{R} = \{\rho(x)x : x \in
\overline{\Omega}\} \subseteq \mathcal{C}_{r_0}$ (`0 < ρ x ≤ r₀` on `closure Ω`) and at every
$x_0 \in \overline{\Omega}$ there exist $P \in \overline{D}$ and $\kappa \|P\| < b < \|P\|$ such
that $\Gamma(P, b)$ supports $\mathcal{R}$ at $\rho(x_0) x_0$. -/
def IsNearFieldRefractorLtNegOne {n : ℕ} (κ r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : Prop :=
  (∀ x ∈ closure Ω, 0 < ρ x ∧ ρ x ≤ r₀) ∧
    ∀ x₀ ∈ closure Ω, ∃ P ∈ closure D, ∃ b : ℝ, IsSupportingOvalLtNegOne κ Ω ρ x₀ P b

theorem isNearFieldRefractorLtNegOne_def {n : ℕ} (κ r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ ↔
      (∀ x ∈ closure Ω, 0 < ρ x ∧ ρ x ≤ r₀) ∧
        ∀ x₀ ∈ closure Ω, ∃ P ∈ closure D, ∃ b : ℝ, IsSupportingOvalLtNegOne κ Ω ρ x₀ P b := by
  rw [IsNearFieldRefractorLtNegOne]

theorem isNearFieldRefractorLtNegOne_iff {n : ℕ} {κ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} :
    IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ ↔
      (∀ x ∈ closure Ω, 0 < ρ x ∧ ρ x ≤ r₀) ∧
        ∀ x₀ ∈ closure Ω, ∃ P ∈ closure D, ∃ b : ℝ, IsSupportingOvalLtNegOne κ Ω ρ x₀ P b :=
  isNearFieldRefractorLtNegOne_def κ r₀ Ω D ρ

/-- Multi-valued refractor mapping $\mathcal{N}_{\mathcal{R}}(x) = \{P \in \overline{D} : \exists
b,\; \Gamma(P, b) \text{ supports } \mathcal{R} \text{ at } \rho(x)x\}$ for $\kappa < -1$. -/
def refractorMapLtNegOne {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {P ∈ closure D | ∃ b : ℝ, IsSupportingOvalLtNegOne κ Ω ρ x P b}

theorem refractorMapLtNegOne_def {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    refractorMapLtNegOne κ Ω D ρ x =
      {P ∈ closure D | ∃ b : ℝ, IsSupportingOvalLtNegOne κ Ω ρ x P b} := by
  rw [refractorMapLtNegOne]

@[simp]
theorem mem_refractorMapLtNegOne_iff {n : ℕ} {κ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} :
    P ∈ refractorMapLtNegOne κ Ω D ρ x ↔
      P ∈ closure D ∧ ∃ b : ℝ, IsSupportingOvalLtNegOne κ Ω ρ x P b := by
  rw [refractorMapLtNegOne]
  rfl

/-- Trace mapping $\mathcal{T}_{\mathcal{R}}(F) = \{x \in \overline{\Omega} :
\mathcal{N}_{\mathcal{R}}(x) \cap F \ne \emptyset\}$ of a set $F \subseteq \mathbb{R}^n$ for
$\kappa < -1$. For a singleton $\{P\}$, $\mathcal{T}_{\mathcal{R}}(\{P\}) = \{x \in
\overline{\Omega} : P \in \mathcal{N}_{\mathcal{R}}(x)\}$. -/
def traceMapLtNegOne {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  {x ∈ closure Ω | ∃ P ∈ F, P ∈ refractorMapLtNegOne κ Ω D ρ x}

theorem traceMapLtNegOne_def {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    traceMapLtNegOne κ Ω D ρ F =
      {x ∈ closure Ω | ∃ P ∈ F, P ∈ refractorMapLtNegOne κ Ω D ρ x} := by
  rw [traceMapLtNegOne]

@[simp]
theorem mem_traceMapLtNegOne_iff {n : ℕ} {κ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    x ∈ traceMapLtNegOne κ Ω D ρ F ↔
      x ∈ closure Ω ∧ ∃ P ∈ F, P ∈ refractorMapLtNegOne κ Ω D ρ x := by
  rw [traceMapLtNegOne]
  rfl

/-! ### Refracting ovals and near-field refractors for $-1 < \kappa < 0$ -/

/-- The radial profile
$$h_\kappa(x, P, b) = \frac{(b - \kappa^2 \langle x, P \rangle) +
  \sqrt{(b - \kappa^2 \langle x, P \rangle)^2 - (1 - \kappa^2)(b^2 - \kappa^2 \|P\|^2)}}
  {1 - \kappa^2}$$
of a refracting oval $\mathcal{O}(P, b)$ for $-1 < \kappa < 0$, defined on ambient vectors
$x \in \mathbb{R}^n$. -/
def ovalProfileGtNegOne {n : ℕ} (κ : ℝ) (x P : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  ((b - κ ^ 2 * ⟪x, P⟫_ℝ) +
    Real.sqrt ((b - κ ^ 2 * ⟪x, P⟫_ℝ) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2))) /
    (1 - κ ^ 2)

theorem ovalProfileGtNegOne_def {n : ℕ} (κ : ℝ) (x P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ovalProfileGtNegOne κ x P b =
      ((b - κ ^ 2 * ⟪x, P⟫_ℝ) +
        Real.sqrt ((b - κ ^ 2 * ⟪x, P⟫_ℝ) ^ 2 - (1 - κ ^ 2) * (b ^ 2 - κ ^ 2 * ‖P‖ ^ 2))) /
        (1 - κ ^ 2) := by
  rw [ovalProfileGtNegOne]

/-- The refracting oval $\mathcal{O}(P, b) = \{h_\kappa(x, P, b) x : x \in S^{n-1},\;
\langle x, P \rangle \ge b\}$ for $-1 < \kappa < 0$. -/
def refractingOvalGtNegOne {n : ℕ} (κ : ℝ) (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    b ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∧
    z = ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b •
      (x : EuclideanSpace ℝ (Fin n))}

theorem refractingOvalGtNegOne_def {n : ℕ} (κ : ℝ) (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    refractingOvalGtNegOne κ P b =
      {z | ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        b ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∧
        z = ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b •
          (x : EuclideanSpace ℝ (Fin n))} := by
  rw [refractingOvalGtNegOne]

@[simp]
theorem mem_refractingOvalGtNegOne_iff {n : ℕ} {κ : ℝ}
    {P z : EuclideanSpace ℝ (Fin n)} {b : ℝ} :
    z ∈ refractingOvalGtNegOne κ P b ↔
      ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        b ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∧
        z = ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b •
          (x : EuclideanSpace ℝ (Fin n)) := by
  rw [refractingOvalGtNegOne]
  rfl

/-- Supporting-oval relation for $-1 < \kappa < 0$: $\mathcal{O}(P, b)$ with $\kappa \|P\| < b <
\|P\|$ supports $\mathcal{R} = \{\rho(x)x : x \in \overline{\Omega}\}$ from above at $\rho(x_0) x_0$
when $\rho(x) \le h_\kappa(x, P, b)$ on $\overline{\Omega}$ and $\rho(x_0) = h_\kappa(x_0, P, b)$.
-/
def IsSupportingOvalGtNegOne {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) : Prop :=
  κ * ‖P‖ < b ∧ b < ‖P‖ ∧
    (∀ x ∈ closure Ω, ρ x ≤ ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b) ∧
    ρ x₀ = ovalProfileGtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P b

theorem isSupportingOvalGtNegOne_def {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    IsSupportingOvalGtNegOne κ Ω ρ x₀ P b ↔
      κ * ‖P‖ < b ∧ b < ‖P‖ ∧
        (∀ x ∈ closure Ω, ρ x ≤ ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b) ∧
        ρ x₀ = ovalProfileGtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P b := by
  rw [IsSupportingOvalGtNegOne]

theorem isSupportingOvalGtNegOne_iff {n : ℕ} {κ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ} :
    IsSupportingOvalGtNegOne κ Ω ρ x₀ P b ↔
      κ * ‖P‖ < b ∧ b < ‖P‖ ∧
        (∀ x ∈ closure Ω, ρ x ≤ ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) P b) ∧
        ρ x₀ = ovalProfileGtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P b :=
  isSupportingOvalGtNegOne_def κ Ω ρ x₀ P b

/-- Near-field refractor predicate for $-1 < \kappa < 0$: $\mathcal{R} = \{\rho(x)x : x \in
\overline{\Omega}\} \subseteq \mathcal{C}_{r_0}$ (`0 < ρ x ≤ r₀` on `closure Ω`) and at every
$x_0 \in \overline{\Omega}$ there exist $P \in \overline{D}$ and $\kappa \|P\| < b < \|P\|$ such
that $\mathcal{O}(P, b)$ supports $\mathcal{R}$ at $\rho(x_0) x_0$. -/
def IsNearFieldRefractorGtNegOne {n : ℕ} (κ r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : Prop :=
  (∀ x ∈ closure Ω, 0 < ρ x ∧ ρ x ≤ r₀) ∧
    ∀ x₀ ∈ closure Ω, ∃ P ∈ closure D, ∃ b : ℝ, IsSupportingOvalGtNegOne κ Ω ρ x₀ P b

theorem isNearFieldRefractorGtNegOne_def {n : ℕ} (κ r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ ↔
      (∀ x ∈ closure Ω, 0 < ρ x ∧ ρ x ≤ r₀) ∧
        ∀ x₀ ∈ closure Ω, ∃ P ∈ closure D, ∃ b : ℝ, IsSupportingOvalGtNegOne κ Ω ρ x₀ P b := by
  rw [IsNearFieldRefractorGtNegOne]

theorem isNearFieldRefractorGtNegOne_iff {n : ℕ} {κ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} :
    IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ ↔
      (∀ x ∈ closure Ω, 0 < ρ x ∧ ρ x ≤ r₀) ∧
        ∀ x₀ ∈ closure Ω, ∃ P ∈ closure D, ∃ b : ℝ, IsSupportingOvalGtNegOne κ Ω ρ x₀ P b :=
  isNearFieldRefractorGtNegOne_def κ r₀ Ω D ρ

/-- Multi-valued refractor mapping $\mathcal{N}_{\mathcal{R}}(x) = \{P \in \overline{D} : \exists
b,\; \mathcal{O}(P, b) \text{ supports } \mathcal{R} \text{ at } \rho(x)x\}$ for $-1 < \kappa < 0$.
-/
def refractorMapGtNegOne {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {P ∈ closure D | ∃ b : ℝ, IsSupportingOvalGtNegOne κ Ω ρ x P b}

theorem refractorMapGtNegOne_def {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    refractorMapGtNegOne κ Ω D ρ x =
      {P ∈ closure D | ∃ b : ℝ, IsSupportingOvalGtNegOne κ Ω ρ x P b} := by
  rw [refractorMapGtNegOne]

@[simp]
theorem mem_refractorMapGtNegOne_iff {n : ℕ} {κ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} :
    P ∈ refractorMapGtNegOne κ Ω D ρ x ↔
      P ∈ closure D ∧ ∃ b : ℝ, IsSupportingOvalGtNegOne κ Ω ρ x P b := by
  rw [refractorMapGtNegOne]
  rfl

/-- Trace mapping $\mathcal{T}_{\mathcal{R}}(F) = \{x \in \overline{\Omega} :
\mathcal{N}_{\mathcal{R}}(x) \cap F \ne \emptyset\}$ of a set $F \subseteq \mathbb{R}^n$ for
$-1 < \kappa < 0$. -/
def traceMapGtNegOne {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  {x ∈ closure Ω | ∃ P ∈ F, P ∈ refractorMapGtNegOne κ Ω D ρ x}

theorem traceMapGtNegOne_def {n : ℕ} (κ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    traceMapGtNegOne κ Ω D ρ F =
      {x ∈ closure Ω | ∃ P ∈ F, P ∈ refractorMapGtNegOne κ Ω D ρ x} := by
  rw [traceMapGtNegOne]

@[simp]
theorem mem_traceMapGtNegOne_iff {n : ℕ} {κ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    x ∈ traceMapGtNegOne κ Ω D ρ F ↔
      x ∈ closure Ω ∧ ∃ P ∈ F, P ∈ refractorMapGtNegOne κ Ω D ρ x := by
  rw [traceMapGtNegOne]
  rfl

end

end Papers.arxiv_2603_10483
